#!/usr/bin/env python3
"""The axiom ledger: what each formal result of P1–P3 depends on, extracted from the build.

    python3 scripts/ledger.py           # regenerate the ledger and every file it writes
    python3 scripts/ledger.py --check   # regenerate in memory; fail if any committed file differs

Nothing in the ledger is written by hand. For every row of docs/PaperMap.md and every formal name
it lists:

* Lean. `scripts/Ledger.lean` (generated) runs `#print axioms` on every Lean name, resolved to
  its full name inside the module of the file the PaperMap gives. The output is parsed and
  propext, Quot.sound and Classical.choice are recorded separately.
* Agda. A scope file importing every listed module is loaded in Agda's interaction mode, and
  `show_module_contents` returns the full type of every name, with the parameters of the
  enclosing modules as Π-binders. In `--safe` Agda without postulates a result can use an axiom
  only through such a binder, so the axiom types occurring in the type are its dependencies.
  Each file's OPTIONS pragma, its pragmas, and its reachability from the two entry points
  (SRFormal/All.agda, SRFormal/AllCohesion.agda) are read from the source.

Groups, assigned from the extracted dependencies (see AXIOM_TYPES for the vocabulary):
  (a) Lean, at most the three standard axioms;
  (b) Agda, at most the cohesion layer: the ♭ modality of --cohesion, the crisp induction
      principles of spatial type theory, and ʃ, which is nullification at a crisp ring R with
      real cohesion (R♭); no property of R beyond R♭ is used;
  (c) (b) plus an axiom about the line: characteristic 0 and Kock–Lawvere, R a ℚ-algebra,
      ♭𝔻 ≃ 1;
  (d) (b) or (c) plus a cited hypothesis from SRFormal/Cohesion/Cited.agda.

Constructivity: the rows whose paper statement claims constructivity (CONSTRUCTIVE_CLAIMS, kept by
hand) get a column "constructive (Agda)": yes when the row has Agda results and no binder of their
types names a choice principle.

Written files: docs/Ledger.md (the full table), site/ledger.html (the same, in the blueprint),
scripts/Ledger.lean, the summary table between the LEDGER markers of README.md, and a
"**Ledger:**" line in every card that a PaperMap row cites.
"""
import html
import json
import os
import re
import subprocess
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import blueprint as bp  # noqa: E402

ROOT = bp.ROOT
AGDA = os.path.join(ROOT, "agda")
LEAN_OUT = os.path.join(ROOT, "scripts", "Ledger.lean")
MD_OUT = os.path.join(ROOT, "docs", "Ledger.md")
HTML_OUT = os.path.join(ROOT, "site", "ledger.html")
README = os.path.join(ROOT, "README.md")
SCOPE_MOD = "SRFormal.LedgerScope"
SCOPE_FILE = os.path.join(AGDA, "SRFormal", "LedgerScope.agda")

STD = ("propext", "Quot.sound", "Classical.choice")

# The axiom vocabulary of the Agda layer: a fully qualified type name, a short label, its group.
# A result's Agda dependencies are the entries whose name occurs in its full type.
AX = "SRFormal.Cohesion.Axioms."
CI = "SRFormal.Cohesion.Cited."
AXIOM_TYPES = [
    (AX + "♭Crisp", "crisp ♭-induction", "b2"),
    (AX + "J♭Crisp", "crisp Id-induction", "b2"),
    (AX + "∥∥Crisp", "crisp truncation-induction", "b2"),
    (AX + "S¹Crisp", "crisp S¹-induction", "b2"),
    (AX + "R♭→", "real cohesion R♭ (→)", "b2"),
    (AX + "R♭←", "real cohesion R♭ (←)", "b2"),
    (AX + "LineAxioms", "char 0 and Kock–Lawvere", "c"),
    (AX + "♭𝔻≃1", "♭𝔻 ≃ 1", "c"),
    (AX + "ℚAlgebra", "R a ℚ-algebra", "c"),
    (CI + "DeRhamSetting", "de Rham setting (Myers §3.3)", "d"),
    (CI + "DeRhamSetting.DeRham", "de Rham's theorem", "d"),
    (CI + "DeRhamSetting.Conj-3-3-8", "Myers Conj 3.3.8", "d"),
    (CI + "GaugeFixingLink", "gauge-fixing link (Myers §3.3)", "d"),
    (CI + "ClosedManifoldShape", "shape of closed manifolds", "d"),
    (CI + "FormClassifiers.FormData", "Myers' form classifiers (the data Λᵏ, d)", "d"),
    (CI + "FormClassifiers.FormResolution", "Myers' form classifiers", "d"),
    (CI + "FormClassifiers.♭R-linear", "Myers' form classifiers", "d"),
    (CI + "FormClassifiers.LongExact", "Myers' form classifiers", "d"),
    (CI + "FormClassifiers.Infinitesimal", "Myers' form classifiers", "d"),
]
# Rows whose paper statement (the statement, its proof, or a remark about it) claims
# constructivity, keyed by PaperMap location, with the claim. Kept by hand: the claims are prose,
# not markup. The column "constructive (Agda)" is "yes" when the row has Agda results (every
# library file is --safe, which the script checks) and no binder of their types names a choice
# principle (CHOICE); otherwise it says why not.
CONSTRUCTIVE_CLAIMS = {
    'P1 Thm "Analysis retracts Synthesis"':
        'P1 Thm 3.3 (i): additive Synthesis maps exist, "which holds constructively when '
        '$\\pi_0\\Becoming_\\omega(X)$ is free" (finitely generated, decision of 3 December)',
    'P3 Thm 3.5 (thm:bidirectional) at U(1)':
        'P3 Thm 4.9, proof: "the proof of Theorem~\\ref{thm:bidirectional} is constructive, not classical"',
    'P3 Thm 4.1 (thm:charge-witness) at U(1)':
        'P3 Thm 4.1, proof: "Construction of $\\Phi$"; Rem bhk-interpretation: Φ constructs the '
        'identity proof term from the computed integer',
    'P3 Cor "The computed return path" (thm:caps-as-types) at U(1)':
        'P3 Cor caps-as-types: the return 2-cell is "computed rather than posited"',
    'P3 Cor "Constructive Sufficiency", at U(1); every level specified (card 126)':
        'P3 Cor DCCT-suffices ("Constructive Sufficiency"): Spectral Realization "constructs the term '
        'whose class cancels" the obstruction',
    'P3 Thm 4.9, proof at U(1)':
        'P3 Thm 4.9: "The pass is a computation, not an existence claim"; the charge is the winding '
        'w(θ) = (θ_N − θ_0)/2π, "computable" (Rem bhk-interpretation); "the inhabitant is exhibited '
        'rather than merely shown to exist"',
}
# What a row's Agda results leave open, beyond the column's test, keyed by PaperMap location
# (audit of 82a1779, §5). Shown after the constructive cell.
CONSTRUCTIVE_CAVEATS = {
    'P3 Thm 4.9, proof at U(1)':
        'the lift τ : ℤ → ℚ of θ is an input (card 196); P3 Rem 6.4\'s passage from the circle-valued '
        'θ to its lift is not constructed',
    'P3 Thm 3.5 (thm:bidirectional) at U(1)':
        'stated under the crisp ring R and the axioms of group (c) as module parameters; no model of '
        'them is built, so the terms are explicit relative to those parameters',
    'P3 Thm 4.1 (thm:charge-witness) at U(1)':
        'stated under the crisp ring R and the axioms of group (c) as module parameters; no model of '
        'them is built, so the terms are explicit relative to those parameters',
}

# a choice principle passed as a binder (none occurs in the library; the check guards the column)
CHOICE = re.compile(r"(?<![\w-])(AxiomOfChoice|Choice|QInjective|Baer|ExcludedMiddle|LEM|WLPO|LPO)(?![\w-])")

# characteristic 0 passed on its own, as the binder `(n : ℤ) → fromℤ R n ≡ 0r → n ≡ pos 0`
CHAR0 = re.compile(r"Axioms\.fromℤ \S+ \S+ \S*≡ \S*0r [^→]*→ \S+ \S*≡ \S*pos 0")


def lean_module(path):
    return os.path.relpath(path, ROOT)[:-5].replace(os.sep, ".")


def agda_module(path):
    return os.path.relpath(path, AGDA)[:-5].replace(os.sep, ".")


# ---------------------------------------------------------------- the rows and their names

def collect_rows():
    rows = bp.parse_papermap()
    for k, r in enumerate(rows):
        r["id"] = "r%03d" % (k + 1)
        r["lean"], r["agda"] = [], []
        for name, fnames in r["names"]:
            for fname in fnames:
                hits = bp.resolve_file(fname)
                if len(hits) == 1 and bp.find_decl(hits[0], name) is not None:
                    (r["lean"] if fname.endswith(".lean") else r["agda"]).append((name, hits[0]))
                    break
    return rows


# ---------------------------------------------------------------- Lean

def lean_file(rows):
    queries = sorted({(lean_module(p), n) for r in rows for n, p in r["lean"]})
    lines = [
        "/- Generated by scripts/ledger.py; do not edit. `#print axioms` for every Lean name of",
        "   docs/PaperMap.md, resolved inside the module of the file the PaperMap gives. -/",
        "import SRFormal",
        "import Lean",
        "open Lean Elab Command",
        "",
        "/-- `#ledger [(module, name), …]`: for each pair, every non-internal constant of `module`",
        "whose name ends with the components of `name`; prints `LEDGER module name full` and then",
        "runs `#print axioms full`. Prints `LEDGER-MISSING module name` when there is none. -/",
        "elab \"#ledger \" t:term : command => do",
        "  let qs ← liftTermElabM do",
        "    let e ← Term.elabTerm t (some (mkApp (mkConst ``List [0]) (mkApp2 (mkConst ``Prod [0, 0])",
        "      (mkConst ``String) (mkConst ``String))))",
        "    unsafe Meta.evalExpr (List (String × String)) (← Meta.inferType e) e",
        "  let env ← getEnv",
        "  let suffix (s : String) : List Name := (s.splitOn \".\").map Name.mkSimple",
        "  let mut hits : Std.HashMap (String × String) (Array Name) := {}",
        "  let mods : Std.HashSet String := qs.foldl (fun s q => s.insert q.1) {}",
        "  for (n, _) in env.constants.map₁.toList do",
        "    if n.isInternalDetail then continue",
        "    let some idx := env.getModuleIdxFor? n | continue",
        "    let m := (env.header.moduleNames[idx.toNat]!).toString",
        "    if !mods.contains m then continue",
        "    let cs := n.components",
        "    for q in qs do",
        "      if q.1 == m then",
        "        let s := suffix q.2",
        "        if s.length ≤ cs.length && cs.drop (cs.length - s.length) == s then",
        "          hits := hits.insert q ((hits.getD q #[]).push n)",
        "  for q in qs do",
        "    let ns := (hits.getD q #[]).qsort (fun a b => a.toString < b.toString)",
        "    if ns.isEmpty then logInfo m!\"LEDGER-MISSING {q.1} {q.2}\"",
        "    for n in ns do",
        "      logInfo m!\"LEDGER {q.1} {q.2} {n}\"",
        "      elabCommand (← `(#print axioms $(mkIdent n)))",
        "",
        "#ledger [",
    ]
    for k, (m, n) in enumerate(queries):
        lines.append("  (\"%s\", \"%s\")%s" % (m, n, "," if k + 1 < len(queries) else ""))
    lines += ["]", ""]
    return "\n".join(lines)


def run_lean(text):
    tmp = os.path.join(ROOT, "scripts", ".Ledger.run.lean")
    with open(tmp, "w", encoding="utf-8") as fh:
        fh.write(text)
    try:
        p = subprocess.run(["lake", "env", "lean", tmp], capture_output=True, text=True, cwd=ROOT)
    finally:
        os.remove(tmp)
    if p.returncode != 0:
        sys.exit("Lean failed:\n" + p.stdout[-4000:] + p.stderr[-4000:])
    res, missing, cur = {}, [], None
    for l in p.stdout.split("\n"):
        m = re.search(r"LEDGER-MISSING (\S+) (\S+)$", l)
        if m:
            missing.append((m.group(1), m.group(2)))
            continue
        m = re.search(r"LEDGER (\S+) (\S+) (\S+)$", l)
        if m:
            cur = (m.group(1), m.group(2), m.group(3))
            res.setdefault((cur[0], cur[1]), {})[cur[2]] = None
            continue
        m = re.search(r"'(.+)' depends on axioms: \[(.*)\]", l)
        if m and cur:
            res[(cur[0], cur[1])][cur[2]] = [a.strip() for a in m.group(2).split(",") if a.strip()]
            continue
        if "does not depend on any axioms" in l and cur:
            res[(cur[0], cur[1])][cur[2]] = []
    for q, d in res.items():
        for full, ax in d.items():
            if ax is None:
                sys.exit("no #print axioms output for %s" % full)
    return res, missing


# ---------------------------------------------------------------- Agda

def agda_files():
    out = []
    for d, _, fs in os.walk(AGDA):
        if "_build" in d or ".deps" in d:
            continue
        out += [os.path.join(d, f) for f in fs if f.endswith(".agda")]
    return sorted(out)


def file_facts(path):
    text = open(path, encoding="utf-8").read()
    first = re.search(r"\{-#\s*OPTIONS\s+(.*?)#-\}", text)
    opts = first.group(1).split() if first else []
    pragmas = sorted(set(re.findall(r"\{-#\s*(TERMINATING|NON_TERMINATING|NO_POSITIVITY_CHECK|"
                                     r"NO_UNIVERSE_CHECK|INJECTIVE_FOR_INFERENCE|REWRITE)\b", text)))
    code = re.sub(r"\{-.*?-\}", "", text, flags=re.S)
    code = "\n".join(l.split("--")[0] if not l.lstrip().startswith("{-#") else l
                     for l in code.split("\n"))
    postulates = len(re.findall(r"^\s*postulate\b", code, flags=re.M))
    imports = re.findall(r"^\s*(?:open\s+)?import\s+(SRFormal\.[^\s;()]+)", code, flags=re.M)
    return {"options": opts, "pragmas": pragmas, "postulates": postulates, "imports": imports,
            "rewriting": "--rewriting" in opts}


def library_flags():
    for l in open(os.path.join(AGDA, "srformal.agda-lib"), encoding="utf-8"):
        if l.startswith("flags:"):
            return l.split(":", 1)[1].split()
    return []


def reachable(facts):
    by_mod = {agda_module(p): p for p in facts if p.startswith(os.path.join(AGDA, "SRFormal"))}
    seen, todo = set(), ["SRFormal.All", "SRFormal.AllCohesion"]
    while todo:
        m = todo.pop()
        if m in seen or m not in by_mod:
            continue
        seen.add(m)
        todo += facts[by_mod[m]]["imports"]
    return seen


def run_agda(mods):
    """{module: {name: full type}} for `mods` and, recursively, their submodules (records too)."""
    with open(SCOPE_FILE, "w", encoding="utf-8") as fh:
        fh.write("{-# OPTIONS --cubical --safe --guardedness --cohesion #-}\n"
                 "-- temporary; written and removed by scripts/ledger.py\n"
                 "module %s where\n%s\n" % (SCOPE_MOD, "\n".join("import " + m for m in mods)))
    f = "SRFormal/LedgerScope.agda"
    env = dict(os.environ, LC_ALL="C.UTF-8")
    proc = subprocess.Popen(["agda", "+RTS", "-M5G", "-RTS", "--library-file=.deps/libraries",
                             "--interaction-json"], stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                            text=True, cwd=AGDA, env=env)

    def ask(cmd, kinds):
        proc.stdin.write(cmd + "\n")
        proc.stdin.flush()
        while True:
            l = proc.stdout.readline()
            if not l:
                sys.exit("Agda exited during: " + cmd)
            l = l.strip()
            if l.startswith("JSON>"):
                l = l[5:].strip()
            try:
                d = json.loads(l)
            except ValueError:
                continue
            i = d.get("info", {}) if isinstance(d, dict) else {}
            if i.get("kind") in kinds:
                return i

    out = {}
    try:
        i = ask('IOTCM "%s" None Indirect (Cmd_load "%s" [])' % (f, f), ("AllGoalsWarnings", "Error"))
        if i["kind"] == "Error":
            sys.exit("Agda failed to load the scope file: " + json.dumps(i)[:2000])
        todo = list(mods)
        while todo:
            m = todo.pop(0)
            if m in out:
                continue
            i = ask('IOTCM "%s" None Indirect (Cmd_show_module_contents_toplevel AsIs "%s")' % (f, m),
                    ("ModuleContents", "Error"))
            if i["kind"] == "Error":
                sys.exit("Agda: module %s: %s" % (m, json.dumps(i)[:1000]))
            out[m] = {c["name"]: c["term"] for c in i["contents"]}
            todo += [m + "." + n for n in i["names"]]
    finally:
        proc.stdin.close()
        proc.wait()
        os.remove(SCOPE_FILE)
        for d, _, fs in os.walk(os.path.join(AGDA, "_build")):
            for x in fs:
                if x.startswith("LedgerScope."):
                    os.remove(os.path.join(d, x))
    return out


def agda_deps(term):
    deps = set()
    for name, label, grp in AXIOM_TYPES:
        if re.search(re.escape(name) + r"(?![^\s()])", term):
            deps.add((label, grp))
    if CHAR0.search(" ".join(term.split())):
        deps.add(("characteristic 0", "c"))
    return deps


def conclusion_kind(term):
    """"mere existence" if the conclusion of `term` (after its last top-level arrow) is a
    propositional truncation or ∃, else "explicit term"."""
    t, depth, cut = " ".join(term.split()), 0, 0
    i = 0
    while i < len(t):
        c = t[i]
        if c in "({":
            depth += 1
        elif c in ")}":
            depth -= 1
        elif depth == 0 and t.startswith("→", i):
            cut = i + 1
        i += 1
    concl = t[cut:].strip()
    # Agda prints qualified mixfix names: `Cubical.HITs.PropositionalTruncation.Base.∥ X ∥₁`
    concl = re.sub(r"^(?:[\w-]+\.)+(?=[∥∃])", "", concl)
    return "mere existence" if re.match(r"(∥.*∥₁$|∥_∥₁|∃)", concl) else "explicit term"


assert conclusion_kind("A → Cubical.HITs.PropositionalTruncation.Base.∥ Σ X (λ S → (p : P) → Q) ∥₁") \
    == "mere existence"
assert conclusion_kind("(f : A → ∥ B ∥₁) → C") == "explicit term"


def agda_lookup(contents, mod, name):
    """The full type of `name` (or `Sub.name`) in module `mod` or one of its submodules."""
    if "." in name:
        sub, last = name.rsplit(".", 1)
        t = contents.get(mod + "." + sub, {}).get(last)
        if t is not None:
            return t
    if name in contents.get(mod, {}):
        return contents[mod][name]
    for m in sorted(contents):
        if m.startswith(mod + ".") and name in contents[m]:
            return contents[m][name]
    # a submodule (or record module): what its contents need
    sub = [t for m, c in contents.items() if m == mod + "." + name or m.startswith(mod + "." + name + ".")
           for t in c.values()]
    return "\n".join(sub) if sub else None


# ---------------------------------------------------------------- the ledger

def x_supporting(r, n, main):
    """Whether Agda name `n` of row `r` is a supporting result kept out of the row's group."""
    return n in r["supporting"] and all(m != n for m, *_ in main)


def agda_group(deps, coh):
    """(b1) for a plain cubical file, (b2) for a --cohesion file; higher if an axiom type occurs."""
    return max([g for _, g in deps] + ["b2" if coh else "b1"])


def group_of(lean_axioms, agda_dep_sets):
    """'a' for Lean names; for Agda names the highest group among them. Both: 'a+X'."""
    parts = []
    if lean_axioms is not None:
        parts.append("a")
    if agda_dep_sets:
        parts.append(max(agda_group(d, c) for d, c in agda_dep_sets))
    return "+".join(parts)


def build(rows):
    lean_text = lean_file(rows)
    lean_res, lean_missing = run_lean(lean_text)

    files = agda_files()
    facts = {p: file_facts(p) for p in files}
    reach = reachable(facts)
    mods = sorted({agda_module(p) for r in rows for _, p in r["agda"]})
    contents = run_agda(mods)

    problems = ["Lean name not found: %s in %s" % (n, m) for m, n in lean_missing]
    local = []
    for r in rows:
        lean_ax, ledger_lean = None, []
        for n, p in r["lean"]:
            d = lean_res.get((lean_module(p), n), {})
            for full in sorted(d):
                ax = d[full]
                bad = [a for a in ax if a not in STD]
                if bad:
                    problems.append("non-standard axioms %s in %s" % (bad, full))
                ledger_lean.append((n, full, ax))
                lean_ax = set(ax) | (lean_ax or set())
        r["lean_ax"] = lean_ax
        r["lean_detail"] = ledger_lean
        agda_detail = []
        for n, p in r["agda"]:
            mod = agda_module(p)
            term = agda_lookup(contents, mod, n)
            if term is None:
                local.append((n, mod, r["location"]))
                continue
            facts_p = facts[p]
            agda_detail.append((n, mod, sorted(agda_deps(term)), "--cohesion" in facts_p["options"]))
            r.setdefault("agda_kind", {})[n] = conclusion_kind(term)
            if CHOICE.search(term):
                r.setdefault("agda_choice", []).append(n)
        r["agda_detail"] = agda_detail
        if r["agda"] and not agda_detail:
            problems.append("no Agda name of row %s is exported" % r["location"])
        main = [x for x in agda_detail if x[0] not in r["supporting"]] or agda_detail
        r["group"] = group_of(lean_ax, [(set(d), c) for _, _, d, c in main])
        r["agda_spread"], r["supporting_spread"] = {}, {}
        for n, _, d, c in agda_detail:
            g = agda_group(d, c)
            if x_supporting(r, n, main):
                r["supporting_spread"][g] = r["supporting_spread"].get(g, 0) + 1
                continue
            r["agda_spread"][g] = r["agda_spread"].get(g, 0) + 1
        if not r["lean"] and not r["agda"]:
            r["group"] = ""

    locs = {r["location"] for r in rows}
    problems += ["constructivity claim for a location the PaperMap does not have: %s" % l
                 for l in list(CONSTRUCTIVE_CLAIMS) + list(CONSTRUCTIVE_CAVEATS) if l not in locs]

    libflags = library_flags()
    file_rows = []
    for p in files:
        f = facts[p]
        rel = os.path.relpath(p, ROOT)
        in_lib = p.startswith(os.path.join(AGDA, "SRFormal"))
        eff = set(f["options"]) | (set(libflags) if in_lib else set())
        mod = agda_module(p) if in_lib else None
        file_rows.append({
            "file": rel, "options": " ".join(f["options"]) or "(none)",
            "safe": "--safe" in eff, "pragmas": f["pragmas"], "postulates": f["postulates"],
            "rewriting": f["rewriting"], "checked": in_lib and mod in reach,
            "cohesion": "--cohesion" in f["options"],
        })
    return lean_text, file_rows, libflags, problems, local


# ---------------------------------------------------------------- output
# The ledger is a list of blocks rendered twice, as Markdown (docs/Ledger.md) and as HTML
# (site/ledger.html): ("h", level, text), ("p", text), ("table", header, rows).

GROUP_TEXT = {
    "a": "Lean, with at most propext, Quot.sound and Classical.choice",
    "b1": "Agda, plain cubical: a file without `--cohesion`, so no modality and no axiom (Cubical "
          "Agda with `--safe` alone)",
    "b2": "Agda with `--cohesion`, with at most the cohesion layer: ♭, the crisp induction "
          "principles, and ʃ as nullification at a crisp ring R with real cohesion R♭",
    "c": "Agda, (b2) plus an axiom about the line R: characteristic 0 or Kock–Lawvere "
         "(`LineAxioms`), R a ℚ-algebra, ♭𝔻 ≃ 1",
    "d": "Agda, (b2) or (c) plus a cited hypothesis of `Cohesion/Cited.agda`: the shape of closed "
         "manifolds, de Rham / Myers Conj 3.3.8, Myers' form classifiers (the record `FormData` or "
         "any of its axioms)",
}


def lean_cells(r):
    if r["lean_ax"] is None:
        return ["—"] * 3
    return [("✓" if a in r["lean_ax"] else "·") for a in STD]


def agda_cell(r):
    if not r["agda_detail"]:
        return "—"
    coh = any(c for *_, c in r["agda_detail"])
    spread = " ".join("%s:%d" % (g, n) for g, n in sorted(r["agda_spread"].items()))
    if r.get("supporting_spread"):
        spread += " (supporting, not in the row's group: %s)" % " ".join(
            "%s:%d" % (g, n) for g, n in sorted(r["supporting_spread"].items()))
    deps = sorted({lab for _, _, d, _ in r["agda_detail"] for lab, _ in d})
    return "%s; names by group %s%s" % ("--cohesion" if coh else "plain cubical", spread,
                                         "; " + ", ".join(deps) if deps else "")


def constructive_cell(r):
    if r["location"] not in CONSTRUCTIVE_CLAIMS:
        return "—"
    if r.get("agda_choice"):
        return "**no**: choice in %s" % ", ".join("`%s`" % n for n in r["agda_choice"])
    if not r["agda_detail"]:
        return "**no**: Lean only"
    kinds = r.get("agda_kind", {})
    mere = [n for n, *_ in r["agda_detail"] if kinds.get(n) == "mere existence"]
    out = "yes, explicit term" if not mere else (
        "yes, explicit term; mere existence (∥ … ∥₁) for %s" % ", ".join("`%s`" % n for n in mere)
        if len(mere) < len(r["agda_detail"]) else "yes, mere existence only (∥ … ∥₁)")
    if r["location"] in CONSTRUCTIVE_CAVEATS:
        out += "; but " + CONSTRUCTIVE_CAVEATS[r["location"]]
    return out


def gtag(r):
    return "(%s)" % r["group"] if r["group"] else "—"


def summary(rows):
    counted = [r for r in rows if r["category"] == "counted"]
    S = {"counted": counted, "by_group": {}, "letters": {}, "names": {}}
    for r in counted:
        S["by_group"][r["group"] or "-"] = S["by_group"].get(r["group"] or "-", 0) + 1
        for g in (r["group"] or "").split("+"):
            if g:
                S["letters"][g] = S["letters"].get(g, 0) + 1
        for g, n in r["agda_spread"].items():
            S["names"][g] = S["names"].get(g, 0) + n
    S["lean"] = [r for r in counted if r["lean_ax"] is not None]
    S["by_ax"] = {a: sum(1 for r in S["lean"] if a in r["lean_ax"]) for a in STD}
    S["no_ax"] = sum(1 for r in S["lean"] if not r["lean_ax"])
    S["agda"] = [r for r in counted if r["agda_detail"]]
    S["plain"] = sum(1 for r in S["agda"] if not any(c for *_, c in r["agda_detail"]))
    S["mixed"] = [r for r in S["agda"] if len(r["agda_spread"]) > 1]
    S["lean_names"] = sum(len(r["lean_detail"]) for r in S["lean"])
    S["agda_names"] = sum(len(r["agda_detail"]) for r in S["agda"])
    S["claims"] = [r for r in rows if r["location"] in CONSTRUCTIVE_CLAIMS]
    S["claims_yes"] = sum(1 for r in S["claims"] if constructive_cell(r).startswith("yes"))
    S["claims_explicit"] = sum(1 for r in S["claims"] if constructive_cell(r).startswith("yes, explicit")
                              and "mere existence" not in constructive_cell(r))
    return S


def blocks(rows, file_rows, libflags, local):
    S = summary(rows)
    B = [("h", 1, "Axiom ledger"),
         ("p", "Generated by `scripts/ledger.py` from the build; do not edit. `scripts/check.sh` "
               "fails if this file, `site/ledger.html`, `scripts/Ledger.lean`, the README summary or "
               "a card's **Ledger:** line differs from what the script generates. One row per row "
               "of `docs/PaperMap.md`, with the same categories."),
         ("h", 2, "How the dependencies are extracted"),
         ("p", "**Lean.** `scripts/Ledger.lean` runs `#print axioms` on every Lean name the "
               "PaperMap lists, resolved to its full name in the module of the file the PaperMap "
               "gives. propext, Quot.sound and Classical.choice are recorded separately. Mathlib is "
               "classical by design, so most Lean results show Classical.choice even where the "
               "mathematics is constructive."),
         ("p", "**Agda.** A temporary file importing every listed module is loaded in Agda's "
               "interaction mode, and Agda's `show_module_contents` gives the full type of every "
               "name, with the parameters of its enclosing modules as Π-binders. With `--safe` and "
               "no postulates a result can use an axiom only through such a binder, so the axiom "
               "types occurring in its type are its dependencies. This is what the result is "
               "*stated under*: Agda abstracts every parameter of the enclosing module, used or not, "
               "so a dependency can be an over-approximation of what the proof uses."),
         ("p", "**Groups.** A row's group is (a) if it lists Lean names and the highest group among "
               "its Agda names otherwise; a row with both is `a+X`. Names the PaperMap marks "
               "*(supporting)* (results the row cites without resting on them, such as card 199's "
               "necessity theorems) are ledgered but do not raise the row's group; the column "
               "*Agda* shows their groups separately. Rows whose Agda names fall in "
               "different groups are listed below, with the spread."),
         ("table", ["Group", "Meaning"], [["(%s)" % g, t] for g, t in GROUP_TEXT.items()]),
         ("p", "**The (b1) / (b2) split.** (b1) is a file without `--cohesion`: no modality occurs, "
               "and the result is plain Cubical Agda. (b2) is a file with `--cohesion` whose result "
               "names no axiom of (c) or (d). A `--cohesion` file is (b2) even when the result uses "
               "no modality: Agda's `--cohesion` is infective, so a file that imports a `--cohesion` "
               "file (e.g. for a definition in `Cited.agda`) must carry the flag."),
         ("p", "**The (b) / (c)–(d) boundary.** (b2) uses no property of R beyond R♭, which is what "
               "makes ʃ the shape; it is the cohesion of the modalities alone. (c) adds a property "
               "of the line itself; every (c) dependency found is listed by name. (d) adds a "
               "statement about the model cited from the literature. The vocabulary, matched "
               "against the fully qualified names in Agda's output:"),
         ("table", ["Agda type", "Label", "Group"],
          [["`%s`" % n, lab, "(%s)" % g] for n, lab, g in AXIOM_TYPES] +
          [["`(n : ℤ) → fromℤ R n ≡ 0r → n ≡ pos 0` (a binder)", "characteristic 0", "(c)"]]),
         ("h", 2, "Counted rows by group"),
         ("table", ["Group", "Counted rows"],
          [["(%s)" % g, str(n)] for g, n in sorted(S["by_group"].items())]),
         ("p", "By letter (a row with Lean and Agda names counts under both): %s. Counted rows "
               "with Lean names: %d (%d Lean results); propext %d, Quot.sound %d, Classical.choice "
               "%d, no axiom %d. Counted rows with Agda names: %d (%d Agda results), %d of them "
               "without `--cohesion`; their Agda results by group: %s."
          % (", ".join("(%s) %d" % kv for kv in sorted(S["letters"].items())), len(S["lean"]),
             S["lean_names"], S["by_ax"]["propext"], S["by_ax"]["Quot.sound"],
             S["by_ax"]["Classical.choice"], S["no_ax"], len(S["agda"]), S["agda_names"],
             S["plain"], ", ".join("(%s) %d" % kv for kv in sorted(S["names"].items())))),
         ("h", 2, "Counted rows whose Agda names fall in different groups"),
         ("table", ["Row", "Location", "Group", "Names by group", "Names above the row's lowest group"],
          [[r["id"], r["location"], gtag(r),
            " ".join("%s:%d" % kv for kv in sorted(r["agda_spread"].items())),
            ", ".join("`%s` (%s)" % (n, agda_group(d, c)) for n, _, d, c in r["agda_detail"]
                      if agda_group(d, c) > min(r["agda_spread"]) and n not in r["supporting"])]
           for r in S["mixed"]])]
    B.append(("h", 2, "Rows whose paper statement claims constructivity"))
    B.append(("p", "Cubical Agda with `--safe` and no postulates is constructive: a result can use "
                   "a choice principle only as a parameter, which would show in its type. The column "
                   "*constructive (Agda)* is \"yes\" when the row has Agda results and none of their "
                   "types has a choice principle among its binders; Lean results do not count, since "
                   "Mathlib's `Classical.choice` appears in `#print axioms` whatever the proof does. "
                   "The rows are those whose statement, proof or a remark about it claims "
                   "constructivity (kept by hand in `CONSTRUCTIVE_CLAIMS`); the abstracts' and "
                   "conclusions' general description of Spectral Realization as \"constructive\" is "
                   "carried by these rows. The cell also says what kind of inhabitant the Agda "
                   "results give: an *explicit term*, or *mere existence* when the conclusion of a "
                   "result's type is a propositional truncation ∥ … ∥₁ (or ∃), which BHK reads as "
                   "a proof that a term exists, not as the term. Every Agda result is stated under "
                   "the parameters of its enclosing modules (the axioms of its group, and the crisp "
                   "ring R); the library builds no model of them, so an explicit term is explicit "
                   "relative to those parameters. Where a row's results leave a further input "
                   "open, the cell says so after \"but\". %d rows, %d of them certified in Agda, "
                   "%d of these with explicit terms for every result."
              % (len(S["claims"]), S["claims_yes"], S["claims_explicit"])))
    B.append(("table", ["Row", "Location", "Claim", "Group", "Constructive (Agda)", "Agda results"],
              [[r["id"], r["location"], CONSTRUCTIVE_CLAIMS[r["location"]], gtag(r),
                constructive_cell(r), ", ".join("`%s`" % n for n, *_ in r["agda_detail"]) or "—"]
               for r in S["claims"]]))
    hdr = ["Row", "Paper and location", "Category", "Cards", "Group", "propext", "Quot.sound",
           "Classical.choice", "Agda", "Constructive (Agda)"]
    for title, pred in (("Counted rows", lambda r: r["category"] == "counted"),
                        ("Other rows (not counted)", lambda r: r["category"] != "counted")):
        B.append(("h", 2, title))
        B.append(("table", hdr, [[("@" + r["id"]), r["location"], r["category"],
                                  ("cards", r["cards"]), gtag(r)] + lean_cells(r) + [agda_cell(r),
                                                                                    constructive_cell(r)]
                                 for r in rows if pred(r)]))
    B.append(("h", 2, "Agda results of counted rows, with the axiom types in their statements"))
    B.append(("table", ["Row", "Name", "Module", "Group", "Axiom types in the type"],
              [[r["id"], "`%s`" % n, "`%s`" % m, "(%s)" % agda_group(d, c),
                ", ".join(lab for lab, _ in d) or "none"]
               for r in S["agda"] for n, m, d, c in r["agda_detail"]]))
    B.append(("p", "Names the PaperMap lists that Agda does not export (local `where` definitions "
                   "or private names); their rows are ledgered through their other names: %s."
              % ("; ".join("`%s` (%s)" % (n, m) for n, m, _ in local) or "none")))
    B.append(("h", 2, "Lean results of counted rows"))
    B.append(("table", ["Row", "Name", "Full name", "Axioms"],
              [[r["id"], "`%s`" % n, "`%s`" % full, ", ".join(ax) or "none"]
               for r in S["lean"] for n, full, ax in r["lean_detail"]]))
    B.append(("h", 2, "Agda files"))
    B.append(("p", "Library flags (`agda/srformal.agda-lib`, applied to every file under "
                   "`agda/SRFormal`): `%s`. A file is *checked* if `agda/build.sh` reaches it from "
                   "`SRFormal/All.agda` or `SRFormal/AllCohesion.agda`. The files under "
                   "`agda/cohesion-test` are Stage 12's survey of which flags accept ♭ (some runs use the unsafe "
                   "--flat-split on purpose); they are outside the library "
                   "and not part of any result." % " ".join(libflags)))
    B.append(("table", ["File", "OPTIONS", "--safe", "pragmas", "postulates", "--rewriting", "checked"],
              [["`%s`" % f["file"], "`%s`" % f["options"], "yes" if f["safe"] else "**no**",
                ", ".join(f["pragmas"]) or "none", str(f["postulates"]),
                "yes" if f["rewriting"] else "no", "yes" if f["checked"] else "**no**"]
               for f in file_rows]))
    return B


def card_link(num, link, html_mode):
    if html_mode:
        path = os.path.relpath(os.path.normpath(os.path.join(ROOT, "docs", link)), ROOT)
        return '<a href="../%s">%s</a>' % (html.escape(path), num)
    return "[%s](%s)" % (num, link)


def render_md(B):
    o = []
    for b in B:
        if b[0] == "h":
            o += ["#" * b[1] + " " + b[2], ""]
        elif b[0] == "p":
            o += [b[1], ""]
        else:
            _, hdr, rows = b
            o.append("| " + " | ".join(hdr) + " |")
            o.append("|" + "---|" * len(hdr))
            for row in rows:
                cells = []
                for c in row:
                    if isinstance(c, tuple):
                        c = ", ".join(card_link(n, l, False) for n, l in c[1])
                    elif c.startswith("@"):
                        c = '<a id="%s"></a>%s' % (c[1:], c[1:])
                    cells.append(c.replace("|", "\\|").replace("\n", " "))
                o.append("| " + " | ".join(cells) + " |")
            o.append("")
    return "\n".join(o)


def render_html(B):
    o = ["<!doctype html>\n<html lang=\"en\"><head><meta charset=\"utf-8\">\n"
         "<meta name=\"viewport\" content=\"width=device-width, initial-scale=1\">\n"
         "<title>SRFormal Axiom Ledger</title>\n", bp.STYLE, "</head><body>\n",
         '<p class="muted"><a href="index.html">Blueprint</a> · <a href="p3.html">P3</a> · Axiom ledger</p>\n']
    for b in B:
        if b[0] == "h":
            o.append("<h%d>%s</h%d>\n" % (b[1], bp.md_inline(b[2]), b[1]))
        elif b[0] == "p":
            o.append("<p>%s</p>\n" % bp.md_inline(b[1]))
        else:
            _, hdr, rows = b
            o.append('<div class="wrap"><table><tr>%s</tr>\n'
                     % "".join("<th>%s</th>" % html.escape(h) for h in hdr))
            for row in rows:
                cells, rid = [], ""
                for c in row:
                    if isinstance(c, tuple):
                        cells.append(", ".join(card_link(n, l, True) for n, l in c[1]))
                    elif c.startswith("@"):
                        rid = ' id="%s"' % c[1:]
                        cells.append(c[1:])
                    else:
                        cells.append(bp.md_inline(c))
                o.append("<tr%s>%s</tr>\n" % (rid, "".join("<td>%s</td>" % c for c in cells)))
            o.append("</table></div>\n")
    o.append("</body></html>\n")
    return "".join(o)


def readme_table(rows):
    S = summary(rows)
    o = ["<!-- LEDGER:BEGIN (generated by scripts/ledger.py) -->",
         "| Group | What a result in it may depend on | Counted rows |", "|---|---|---|"]
    for g in GROUP_TEXT:
        o.append("| (%s) | %s | %d |" % (g, GROUP_TEXT[g], S["letters"].get(g, 0)))
    o += ["", "A row with Lean and Agda names counts under both letters. Lean: %d counted rows "
          "(propext %d, Quot.sound %d, Classical.choice %d, none %d). Agda: %d counted rows, %d of "
          "them without `--cohesion`; %d have Agda names in more than one group and are counted "
          "under the highest. Constructivity: %d rows claim it in the paper, and %d of them are "
          "certified by Agda results with no choice principle, %d of these with an explicit term "
          "for every result (column *constructive (Agda)*, which also lists the inputs a row "
          "leaves open). "
          "Full table: [`docs/Ledger.md`](docs/Ledger.md), and `site/ledger.html` in the blueprint."
          % (len(S["lean"]), S["by_ax"]["propext"], S["by_ax"]["Quot.sound"],
             S["by_ax"]["Classical.choice"], S["no_ax"], len(S["agda"]), S["plain"],
             len(S["mixed"]), len(S["claims"]), S["claims_yes"], S["claims_explicit"]),
          "<!-- LEDGER:END -->"]
    return "\n".join(o)


def all_cards():
    out = []
    for d in (os.path.join(ROOT, "cards"), os.path.join(AGDA, "cards")):
        out += [os.path.join(d, f) for f in sorted(os.listdir(d))
                if f.endswith(".md") and re.match(r"\d", f)]
    return out


def card_ledger_lines(rows):
    """{card path: the **Ledger:** line it carries}: the rows citing the card in any column."""
    # A link in the row's Card column cites the card for the row's names (the group tag is shown);
    # a link elsewhere in the row (a Difference or location cell) only mentions it.
    per = {}
    for r in rows:
        in_card = {os.path.normpath(os.path.join(ROOT, "docs", l)) for _, l in r.get("cards", [])}
        for link in re.findall(r"\]\((\.\./[^)]*cards/[^)]+\.md)\)", r["raw"]):
            path = os.path.normpath(os.path.join(ROOT, "docs", link))
            if all(r is not q for q, _ in per.setdefault(path, [])):
                per[path].append((r, path in in_card))
    out = {}
    for path in all_cards():
        site = os.path.relpath(HTML_OUT, os.path.dirname(path)).replace(os.sep, "/")
        rs = per.get(path, [])
        if rs:
            body = ", ".join("[%s %s](%s#%s)" % (r["id"], gtag(r) if cited else "(mentioned)", site, r["id"])
                             for r, cited in rs)
        else:
            body = "no PaperMap row cites this card (a supporting card); [ledger](%s)" % site
        out[path] = "**Ledger:** " + body + " (generated by `scripts/ledger.py`)."
    return out


def with_card_line(text, line):
    lines = [l for l in text.split("\n") if not l.startswith("**Ledger:**")]
    for i, l in enumerate(lines):
        if l.startswith("**Status:**"):
            j = i + 1
            while j < len(lines) and lines[j].strip() and not lines[j].startswith("**"):
                j += 1
            lines.insert(j, line)
            break
    else:
        lines.insert(1, line)
    return "\n".join(lines)


def axioms_cell(r):
    """The PaperMap's "Axioms used" cell, generated: the axiom types in the statements of the
    row's Agda names (supporting names apart)."""
    main = [d for n, _, d, _ in r["agda_detail"] if n not in r["supporting"]] or \
           [d for _, _, d, _ in r["agda_detail"]]
    labs = sorted({lab for d in main for lab, _ in d})
    return "generated (`scripts/ledger.py`): %s" % (", ".join(labs) or "none beyond Cubical Agda")


def with_axioms_column(text, rows):
    """docs/PaperMap.md with every "Axioms used" cell regenerated from the ledger."""
    by_raw = {r["raw"]: r for r in rows}
    out, col = [], None
    for line in text.split("\n"):
        if line.startswith("| Paper and location"):
            c = bp.cells(line)
            col = c.index("Axioms used") if "Axioms used" in c else None
        elif not line.startswith("|"):
            col = None
        elif col is not None and line in by_raw:
            c = line.split(" | ")
            c[col] = axioms_cell(by_raw[line])
            line = " | ".join(c)
        out.append(line)
    return "\n".join(out)


def with_readme(text, table):
    if "<!-- LEDGER:BEGIN" not in text:
        sys.exit("README.md has no LEDGER markers")
    return re.sub(r"<!-- LEDGER:BEGIN.*?<!-- LEDGER:END -->", lambda _: table, text, flags=re.S)


def main():
    check = "--check" in sys.argv
    rows = collect_rows()
    lean_text, file_rows, libflags, problems, local = build(rows)
    B = blocks(rows, file_rows, libflags, local)
    outputs = {LEAN_OUT: lean_text, MD_OUT: render_md(B), HTML_OUT: render_html(B)}
    outputs[README] = with_readme(open(README, encoding="utf-8").read(), readme_table(rows))
    outputs[bp.PAPERMAP] = with_axioms_column(open(bp.PAPERMAP, encoding="utf-8").read(), rows)
    for path, line in card_ledger_lines(rows).items():
        outputs[path] = with_card_line(open(path, encoding="utf-8").read(), line)
    for f in file_rows:
        if f["file"].startswith("agda/SRFormal") and not f["safe"]:
            problems.append("not --safe: %s" % f["file"])
        if f["file"].startswith("agda/SRFormal") and (f["pragmas"] or f["postulates"] or f["rewriting"]):
            problems.append("unsafe feature in %s" % f["file"])
    stale = [p for p, t in outputs.items()
             if not os.path.exists(p) or open(p, encoding="utf-8").read() != t]
    S = summary(rows)
    print("counted rows by group:", dict(sorted(S["by_group"].items())),
          "by letter:", dict(sorted(S["letters"].items())))
    for p in problems:
        print("PROBLEM:", p)
    if check:
        for p in stale:
            print("PROBLEM: stale %s; run python3 scripts/ledger.py" % os.path.relpath(p, ROOT))
        sys.exit(1 if problems or stale else 0)
    for p in stale:
        with open(p, "w", encoding="utf-8") as fh:
            fh.write(outputs[p])
    print("wrote %d files" % len(stale))
    sys.exit(1 if problems else 0)


if __name__ == "__main__":
    main()
