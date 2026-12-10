#!/usr/bin/env python3
"""Generate the blueprint site (phase F) from docs/PaperMap.md and the statement cards.

    python3 scripts/blueprint.py           # write site/index.html
    python3 scripts/blueprint.py --check   # also fail on unresolved names or a stale site

One row per P1–P3 statement (every PaperMap row, including "specified" and "out of reach"), with
its class, its category (counted / specified / out of reach / cited hypothesis), its cards (status
and sign-off read from the card), and its formal names, each linked to the line of the Lean or Agda
source that declares it. The check fails if:
  * a formal name is not declared in the file the PaperMap names for it;
  * a card link points to no card;
  * a row has no class;
  * site/index.html differs from what this script generates.
No network access; the output is a single self-contained HTML file.
"""
import html
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
PAPERMAP = os.path.join(ROOT, "docs", "PaperMap.md")
OUT = os.path.join(ROOT, "site", "index.html")

LEAN_DECL = (r"^\s*(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable|nonrec|partial)\s+)*"
             r"(?:def|theorem|lemma|abbrev|structure|class|instance|inductive|opaque|example)\s+"
             r"(?:\S*\.)?{name}(?=[\s:({{\[]|$)")


def source_files(ext, base):
    out = []
    for d, _, fs in os.walk(base):
        if ".lake" in d or "_build" in d or ".deps" in d:
            continue
        out += [os.path.join(d, f) for f in fs if f.endswith(ext)]
    return out


LEAN_FILES = source_files(".lean", os.path.join(ROOT, "SRFormal"))
AGDA_FILES = source_files(".agda", os.path.join(ROOT, "agda", "SRFormal"))
_cache = {}


def read(path):
    if path not in _cache:
        with open(path, encoding="utf-8") as fh:
            _cache[path] = fh.read().split("\n")
    return _cache[path]


def resolve_file(fname):
    fname = fname.strip()
    pool = LEAN_FILES if fname.endswith(".lean") else AGDA_FILES if fname.endswith(".agda") else []
    hits = [p for p in pool if p.replace(os.sep, "/").endswith("/" + fname)]
    return hits


def find_decl(path, name):
    """Line number (1-based) declaring `name` in `path`, or None."""
    last = name.split(".")[-1] if path.endswith(".lean") else name
    lines = read(path)
    if path.endswith(".lean"):
        rx = re.compile(LEAN_DECL.format(name=re.escape(last)))
        for i, l in enumerate(lines):
            if rx.search(l):
                return i + 1
        # structure fields / where-clauses / instance names
        rx2 = re.compile(r"^\s+" + re.escape(last) + r"\s*:")
        for i, l in enumerate(lines):
            if rx2.search(l):
                return i + 1
        # an anonymous instance `instance : Cls …`, named instCls… by Lean
        if last.startswith("inst"):
            cls = last[4:]
            for i, l in enumerate(lines):
                if re.match(r"^\s*(noncomputable\s+)?instance\s*(\(priority[^)]*\)\s*)?:\s*" + re.escape(cls), l):
                    return i + 1
        return None
    # Agda: a type signature `n₁ n₂ … : …`, data/record/module declarations, or a re-export
    # through `using (…)` / `renaming (… to n)` of a public open
    cands = [name, name.split(".")[-1]]
    for i, l in enumerate(lines):
        for n in cands:
            if re.search(r"\bto\s+" + re.escape(n) + r"(\s|;|\)|$)", l):
                return i + 1
            if re.search(r"\busing\s*\((?:[^)]*[\s;(])?" + re.escape(n) + r"\s*(;|\))", l):
                return i + 1
    for i, l in enumerate(lines):
        s = l.strip()
        for n in cands:
            if re.match(r"^(data|record|module|opaque)\s+" + re.escape(n) + r"(\s|$)", s):
                return i + 1
            if re.match(r"^(field\s+)?" + r"(\S+\s+)*" + re.escape(n) + r"(\s+\S+)*\s+:(\s|$)", s):
                before = s.split(" : ")[0] if " : " in s else s.rstrip(":").strip()
                if n in before.replace("field ", "").split():
                    return i + 1
    return None


def cells(line):
    parts = line.strip().split(" | ")
    parts[0] = parts[0].lstrip("|").strip()
    parts[-1] = parts[-1].rstrip("|").strip()
    return [p.strip() for p in parts]


def parse_names(cell, orphans=None, supporting=None):
    """[(name, file)] from a cell like "`a`, `b` — `F.lean`; `c` — `G.agda`". A group of
    backticked names with no "— `file`" is appended to `orphans` (blueprint.py --check fails).
    A group whose file is followed by "(supporting" lists results the row cites without resting
    on them (e.g. a necessity theorem); their names are appended to `supporting`, and the ledger
    lists them without letting them raise the row's group."""
    out = []
    for group in cell.split(";"):
        files = re.findall(r"`([^`]+\.(?:lean|agda))`", group.rsplit("—", 1)[1]) if "—" in group else []
        if not files:
            if orphans is not None and re.search(r"`[^`]+`", group):
                orphans.append(group.strip())
            continue
        left = group.rsplit("—", 1)[0]
        names = re.findall(r"`([^`]+)`", left)
        for n in names:
            n = n.strip()
            if not n or n.startswith("#") or " " in n and not re.match(r"^module \S+$", n):
                continue
            n = re.sub(r"^module ", "", n)
            out.append((n, tuple(files)))
            if supporting is not None and "(supporting" in group.rsplit("—", 1)[1]:
                supporting.append(n)
    return out


def card_info(link):
    path = os.path.normpath(os.path.join(ROOT, "docs", link))
    if not os.path.exists(path):
        return None
    text = open(path, encoding="utf-8").read()
    m = re.search(r"\*\*Status:\*\*\s*(.*?)(?:\n\n|\n\*\*)", text, re.S)
    status = " ".join(m.group(1).split()) if m else ""
    status = status.split(". ")[0][:160]
    signed = "☒" in "".join(re.findall(r"\*\*Sign-off[^*]*\*\*:?\s*(.*)", text)[:1])
    return {"path": os.path.relpath(path, ROOT), "status": status, "signed": signed}


def parse_papermap():
    rows, section, header = [], "", None
    for line in open(PAPERMAP, encoding="utf-8").read().split("\n"):
        if line.startswith("#"):
            section, header = line.lstrip("#").strip(), None
            continue
        if not line.startswith("|"):
            header = None
            continue
        if line.startswith("|---"):
            continue
        c = cells(line)
        if c[0].startswith("Paper and location"):
            header = c
            continue
        if header is None:
            continue
        if not re.match(r"^P[123]\b", c[0]):
            continue  # P4 rows and the like
        row = dict(zip(header, c + [""] * (len(header) - len(c))))
        names_col = next((h for h in header if "name" in h.lower()), None)
        if "Not targets" in section:
            category = "not a target"
        elif "Pending" in section:
            category = "pending"
        elif "Specified" in section:
            category = "specified"
        elif "Out of reach" in section:
            category = "out of reach"
        elif "cited hypothesis" in section.lower():
            category = "cited hypothesis (not counted)"
        else:
            category = None
        cls = row.get("Class", row.get("Classes", "")).strip()
        if category is None:
            category = ("counted once (second row)" if cls.startswith("(a′)") else
                        "counted" if cls.startswith("(a)") else "specified (class %s)" % cls)
        cards = re.findall(r"\[(\d+)\]\(([^)]+)\)", row.get("Card", ""))
        orphans, supporting = [], []
        rows.append({
            "paper": c[0][:2], "location": c[0], "section": section, "raw": line,
            "statement": row.get("Statement (plain)", row.get("Sentence", row.get("Statement", ""))),
            "difference": row.get("Difference from the paper", row.get("Missing theory", "")),
            "class": cls if "Specified" not in section else "(b)/(c)",
            "category": category,
            "missing": row.get("Missing theory", ""),
            "cards": cards,
            "names": parse_names(row.get(names_col, ""), orphans, supporting) if names_col else [],
            "supporting": supporting,
            "form": ("as stated" if "as stated" in cls else "restricted" if "restricted" in cls else None),
            "system": ("Agda" if names_col and names_col.startswith("Agda") else "Lean"),
            "orphans": orphans,
        })
    return rows


STYLE = """<style>
:root { --bg:#fff; --fg:#1b1b1b; --muted:#666; --line:#ddd; --a:#0b5fff; --ok:#e7f6ec; --spec:#fff6df; --oor:#f3f3f3; --bad:#b00020; }
@media (prefers-color-scheme: dark) { :root:not([data-theme="light"]) { --bg:#121212; --fg:#e8e8e8; --muted:#a0a0a0; --line:#333; --a:#7fb0ff; --ok:#16301f; --spec:#33290f; --oor:#222; --bad:#ff7a8a; } }
body { background:var(--bg); color:var(--fg); font:15px/1.45 system-ui, sans-serif; margin:0 16px 40px; }
h1 { margin-top:24px } table { border-collapse:collapse; width:100%; margin:12px 0 28px; }
th, td { border-top:1px solid var(--line); padding:6px 8px; vertical-align:top; text-align:left; }
th { font-weight:600 } a { color:var(--a) } small, .muted { color:var(--muted) }
tr.counted td.cat { background:var(--ok) } tr.specified td.cat { background:var(--spec) }
tr.oor td.cat { background:var(--oor) } code.bad { color:var(--bad) }
.wrap { overflow-x:auto }
</style>"""


def md_inline(s):
    s = html.escape(s)
    s = re.sub(r"`([^`]+)`", r"<code>\1</code>", s)
    s = re.sub(r"\*\*([^*]+)\*\*", r"<b>\1</b>", s)
    return s


def build():
    rows = parse_papermap()
    problems, out_rows = [], []
    for k, r in enumerate(rows):
        r["id"] = "r%03d" % (k + 1)  # the row ids of scripts/ledger.py
        if not r["class"] and r["category"] != "out of reach":
            problems.append("no class: %s" % r["location"])
        for g in r["orphans"]:
            problems.append("names without '— `file`' in row %s: %s" % (r["location"], g[:120]))
        cards_html = []
        for num, link in r["cards"]:
            info = card_info(link)
            if info is None:
                problems.append("missing card %s (%s) in row %s" % (num, link, r["location"]))
                continue
            mark = "☒" if info["signed"] else "☐"
            cards_html.append('<a href="../%s">%s</a> %s<br><small>%s</small>'
                              % (info["path"], num, mark, html.escape(info["status"])))
        names_html = []
        for name, fnames in r["names"]:
            found = None
            for fname in fnames:
                hits = resolve_file(fname)
                if len(hits) != 1:
                    problems.append("file %s (%d matches) for %s in row %s"
                                    % (fname, len(hits), name, r["location"]))
                    continue
                ln = find_decl(hits[0], name)
                if ln is not None:
                    found = (hits[0], ln)
                    break
            if found is None:
                problems.append("name %s not declared in %s (row %s)"
                                % (name, ", ".join(fnames), r["location"]))
                names_html.append('<code class="bad">%s</code>' % html.escape(name))
            else:
                names_html.append('<a href="../%s#L%d"><code>%s</code></a>'
                                  % (os.path.relpath(found[0], ROOT), found[1], html.escape(name)))
        out_rows.append((r, cards_html, names_html))

    counts = {}
    for r, _, _ in out_rows:
        k = (r["paper"], "counted" if r["category"] == "counted" else
             "out of reach" if r["category"] == "out of reach" else
             "pending" if r["category"] == "pending" else
             "not a target" if r["category"] == "not a target" else
             "second row" if r["category"].startswith("counted once") else
             "cited" if r["category"].startswith("cited") else "specified")
        counts[k] = counts.get(k, 0) + 1
        if r["category"] == "counted":
            if r["form"] is None:
                problems.append("counted row %s has no \"as stated\" / \"restricted\" in its Class"
                                % r["location"])
            else:
                counts[(r["paper"], r["form"])] = counts.get((r["paper"], r["form"]), 0) + 1
            counts[(r["paper"], r["system"])] = counts.get((r["paper"], r["system"]), 0) + 1
    problems += check_summary(counts)

    parts = ["""<!doctype html>
<html lang="en"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>SRFormal Blueprint</title>
""" + STYLE + """</head><body>
<h1>SRFormal Blueprint</h1>
<p class="muted">Generated by <code>scripts/blueprint.py</code> from <code>docs/PaperMap.md</code> and the
statement cards. Classes: (a) content, (b) specification, (c) restatement. Only (a) is counted,
once per paper statement: a second row for the same statement is (a′) and is not counted again. A
counted row is <i>as stated</i> when the formal statement is the paper's, up to encoding, and
<i>restricted</i> otherwise (a special case, an added hypothesis, a 1-categorical or U(1) form).
For readers outside the project: <a href="p3.html">the P3 page</a>, every statement of P3 in
plain language. What each row depends on: the <a href="ledger.html">axiom ledger</a> (generated by
<code>scripts/ledger.py</code>; the Ledger column links each row to it).</p>
<p class="muted">The papers, as published on Zenodo: P1 <a href="https://doi.org/10.5281/zenodo.25066823">10.5281/zenodo.25066823</a>,
P2 <a href="https://doi.org/10.5281/zenodo.25066950">10.5281/zenodo.25066950</a>,
P3 <a href="https://doi.org/10.5281/zenodo.25067027">10.5281/zenodo.25067027</a>.
Locations and quotes refer to these versions.</p>
"""]
    parts.append("<table><tr><th>Paper</th><th>counted (a)</th><th>as stated</th><th>restricted</th>"
                 "<th>second row (counted once)</th><th>specified</th>"
                 "<th>out of reach</th><th>pending</th><th>cited hypothesis</th><th>not a target</th></tr>")
    for p in ("P1", "P2", "P3"):
        parts.append("<tr><td>%s</td>%s</tr>" % (p, "".join(
            "<td>%d</td>" % counts.get((p, k), 0)
            for k in ("counted", "as stated", "restricted", "second row", "specified", "out of reach",
                      "pending", "cited", "not a target"))))
    parts.append("</table>")
    if problems:
        parts.append('<p class="bad">%d check problems; run with --check.</p>' % len(problems))
    for p in ("P1", "P2", "P3"):
        parts.append("<h2>%s</h2><div class=\"wrap\"><table><tr><th>Location</th><th>Statement</th>"
                     "<th>Class</th><th>Category</th><th>Cards</th><th>Formal names</th><th>Ledger</th></tr>" % p)
        for r, cards_html, names_html in out_rows:
            if r["paper"] != p:
                continue
            cat = r["category"]
            trc = ("counted" if cat == "counted" else "oor" if cat in ("out of reach", "pending", "not a target")
                   else "specified")
            extra = ("<br><small>missing: %s</small>" % md_inline(r["missing"])) if r["missing"] else ""
            parts.append("<tr class=\"%s\"><td>%s</td><td>%s</td><td>%s</td><td class=\"cat\">%s%s</td>"
                         "<td>%s</td><td>%s</td><td><a href=\"ledger.html#%s\">%s</a></td></tr>" % (
                             trc, md_inline(r["location"]), md_inline(r["statement"])[:600],
                             html.escape(r["class"]), html.escape(cat), extra,
                             "<br>".join(cards_html), ", ".join(names_html), r["id"], r["id"]))
        parts.append("</table></div>")
    parts.append("</body></html>\n")
    return "".join(parts), problems, counts


# ---------------------------------------------------------------- the P3 page

P3_TEX = os.path.join(ROOT, "papers", "CausalTopologicalQuantumFieldTheory.tex")
P3_DATA = os.path.join(ROOT, "docs", "P3Statements.md")
LEDGER_MD = os.path.join(ROOT, "docs", "Ledger.md")
P3_OUT = os.path.join(ROOT, "site", "p3.html")
ENVS = ("theorem", "lemma", "proposition", "corollary", "definition", "remark", "example", "conjecture")
KIND = {"theorem": "Thm", "lemma": "Lem", "proposition": "Prop", "corollary": "Cor",
        "definition": "Def", "remark": "Rem", "example": "Ex", "conjecture": "Conj"}


def p3_statements():
    """[{key, label, kind, number, title, text}] in paper order; one counter per section."""
    tex = open(P3_TEX, encoding="utf-8").read()
    tex = re.sub(r"(?m)(?<!\\)%.*$", "", tex)
    tok = re.compile(r"\\section\{|\\begin\{(%s)\}(\[[^\]]*\])?" % "|".join(ENVS))
    out, sec, n = [], 0, 0
    for m in tok.finditer(tex):
        if m.group(0).startswith("\\section{"):
            sec, n = sec + 1, 0
            continue
        env = m.group(1)
        end = tex.index("\\end{%s}" % env, m.end())
        body = tex[m.end():end]
        n += 1
        lab = re.search(r"\\label\{([^}]*)\}", body)
        label = lab.group(1) if lab and not re.search(r"\\begin\{equation", body[:lab.start()]) else None
        title = (m.group(2) or "")[1:-1]
        out.append({"key": label or "title:" + title, "label": label, "kind": KIND[env],
                    "number": "%d.%d" % (sec, n), "title": title, "text": body.strip()})
    return out


def p3_data():
    blocks, cur = [], None
    for line in open(P3_DATA, encoding="utf-8").read().split("\n"):
        if line.startswith("## "):
            cur = {"head": line[3:].strip(), "rows": [], "cards": [], "status": "", "plain": ""}
            blocks.append(cur)
        elif cur is not None and re.match(r"^(key|rows|cards|status|plain): ", line):
            k, v = line.split(": ", 1)
            if k == "rows":
                cur["rows"] = [x.strip() for x in v.split(" ;; ") if x.strip()]
            elif k == "cards":
                cur["cards"] = [x.strip() for x in v.split(",") if x.strip()]
            else:
                cur[k] = v.strip()
    return blocks


def ledger_groups():
    """{PaperMap location: (row id, group)} from the committed docs/Ledger.md."""
    out = {}
    if not os.path.exists(LEDGER_MD):
        return out
    for line in open(LEDGER_MD, encoding="utf-8"):
        m = re.match(r'^\| <a id="(r\d+)"></a>r\d+ \| (.*?) \| [^|]* \| .*? \| (\([a-d12+]+\)|—) \|', line)
        if m:
            out[m.group(2).replace("\\|", "|")] = (m.group(1), m.group(3))
    return out


def check_summary(counts):
    """The PaperMap's Summary table must agree with the rows: counted (Lean, Agda), as stated,
    restricted, out of reach, specified."""
    out, seen = [], set()
    for line in open(PAPERMAP, encoding="utf-8").read().split("\n"):
        m = re.match(r"^\| (P[123]) — [^|]*\| (\d+) \((\d+) Lean, (\d+) Agda\) \| (\d+) \| (\d+) \| (\d+) \| (\d+) \|", line)
        if not m:
            continue
        p = m.group(1)
        seen.add(p)
        want = [counts.get((p, k), 0) for k in ("counted", "Lean", "Agda", "as stated", "restricted",
                                                "out of reach", "specified")]
        got = [int(m.group(i)) for i in range(2, 9)]
        if want != got:
            out.append("PaperMap Summary row %s says %s; the rows give %s (counted, Lean, Agda, as "
                       "stated, restricted, out of reach, specified)" % (p, got, want))
    out += ["PaperMap Summary has no row for %s" % p for p in ("P1", "P2", "P3") if p not in seen]
    return out


# Each expansion is a braced group, so that a following sub- or superscript attaches to the whole
# symbol (\etacov_X -> {η^{cov}}_X) and a preceding control word ends (\Gamma\etacov -> \Gamma{η^{cov}}).
TEX_MACROS = {"\\Gau": "{Gau}", "\\etacov": "{η^{cov}}", "\\etarel": "{η^{rel}}",
              "\\regintra": "{reg^{intra}}", "\\reginter": "{reg^{inter}}",
              "\\Being": "{Being}", "\\Becoming": "{Becoming}",
              "\\Ebom": "{Ê_ω}", "\\flatEb": "{♭Ê_ω}"}


def tex_plain(t, numbers):
    for k, v in TEX_MACROS.items():
        t = re.sub(re.escape(k) + r"(?![A-Za-z])", v, t)
    t = re.sub(r"\\label\{[^}]*\}", "", t)
    t = re.sub(r"\\(?:eq)?ref\{([^}]*)\}", lambda m: numbers.get(m.group(1), "(" + m.group(1) + ")"), t)
    t = re.sub(r"\\cite(\[[^\]]*\])?\{([^}]*)\}", lambda m: "[%s%s]" % (m.group(2), (", " + m.group(1)[1:-1]) if m.group(1) else ""), t)
    t = re.sub(r"\\(emph|textbf|textit)\{([^}]*)\}", r"\2", t)
    t = re.sub(r"\\begin\{enumerate\}(\[[^\]]*\])?|\\end\{enumerate\}", "", t)
    t = t.replace("\\item", "\n•").replace("~", " ")
    return "\n".join(" ".join(l.split()) for l in t.split("\n")).strip()


def card_links_raw(raw):
    return sorted({(n, l) for n, l in re.findall(r"\[(\d+)\]\((\.\./[^)]*cards/[^)]+\.md)\)", raw)},
                  key=lambda x: int(x[0]))


def short_cat(cat):
    return ("specified" if cat.startswith("specified") else
            "second row (counted once)" if cat.startswith("counted once") else
            "cited-dependent (not counted)" if cat.startswith("cited") else cat)


# a statement with several rows takes the first of these that occurs among its rows
P3_RANK = ["counted", "second row (counted once)", "out of reach", "pending", "specified",
           "cited-dependent (not counted)", "not a target"]


def build_p3(rows):
    stmts = p3_statements()
    numbers = {st["label"]: st["number"] for st in stmts if st["label"]}
    for st in stmts:
        st["title"] = (tex_plain(st["title"], numbers).replace("--", "–").replace("$\\Phi$", "Φ")
                       .replace("$2$", "2"))
    data = p3_data()
    by_loc = {r["location"]: r for r in rows}
    groups = ledger_groups()
    problems = []
    keys = {d.get("key") or d["head"] for d in data}
    for st in stmts:
        if st["key"] not in keys:
            problems.append("P3 page: no entry for %s %s (%s)" % (st["kind"], st["number"], st["key"]))
    for d in data:
        k = d.get("key") or d["head"]
        if k not in {st["key"] for st in stmts}:
            problems.append("P3 page: %s is not a P3 statement" % k)
        for loc in d["rows"]:
            if loc not in by_loc:
                problems.append("P3 page: no PaperMap row %r" % loc)
        if not d["rows"] and not d["status"]:
            problems.append("P3 page: %s has neither rows nor status" % k)
        if not d["plain"]:
            problems.append("P3 page: %s has no plain line" % k)
    used = {loc for d in data for loc in d["rows"]}
    for r in rows:
        if "P3" in r["location"] and r["location"] not in used:
            problems.append("P3 page: PaperMap row %r is assigned to no statement" % r["location"])

    def rows_table(locs):
        o = ['<div class="wrap"><table><tr><th>PaperMap row</th><th>Status</th><th>Ledger group</th>'
             "<th>Cards</th><th>Difference from the paper</th></tr>"]
        for loc in locs:
            r = by_loc.get(loc)
            if r is None:
                continue
            rid, g = groups.get(loc, (None, "—"))
            cards = ", ".join('<a href="../%s">%s</a>' % (
                html.escape(os.path.relpath(os.path.normpath(os.path.join(ROOT, "docs", l)), ROOT)), n)
                for n, l in card_links_raw(r["raw"]))
            o.append("<tr><td>%s</td><td>%s</td><td>%s</td><td>%s</td><td>%s</td></tr>" % (
                md_inline(loc), html.escape(short_cat(r["category"])),
                ('<a href="ledger.html#%s">%s</a>' % (rid, html.escape(g))) if rid else "—", cards,
                md_inline(r["difference"]) or "—"))
        o.append("</table></div>")
        return "".join(o)

    def extra(d):
        cards = ", ".join(d["cards"])
        return "<p><b>Status:</b> %s%s</p>" % (html.escape(d["status"]),
                                              (" — cards " + html.escape(cards)) if cards else "")

    st_by_key = {st["key"]: st for st in stmts}
    tally = {}
    for d in data:
        if d["head"].startswith("lead:"):
            continue
        cats = {short_cat(by_loc[l]["category"]) for l in d["rows"] if l in by_loc}
        k = (min(cats, key=lambda c: P3_RANK.index(c) if c in P3_RANK else len(P3_RANK)) if cats else
             "remark covered by a card" if "covered" in d["status"] else
             "no PaperMap row" if d["status"].startswith("no PaperMap") else
             "cited, not a target" if d["status"].startswith("cited") else "not a target")
        tally[k] = tally.get(k, 0) + 1
    p = ["<!doctype html>\n<html lang=\"en\"><head><meta charset=\"utf-8\">\n"
         "<meta name=\"viewport\" content=\"width=device-width, initial-scale=1\">\n"
         "<title>CTQFT Statements</title>\n", STYLE,
         "<style>details{margin:4px 0 14px} pre{white-space:pre-wrap;font:13px/1.45 ui-monospace,monospace}"
         " .plain{font-size:16px} h3{margin-bottom:4px}</style></head><body>\n",
         '<p class="muted"><a href="index.html">Blueprint</a> · P3 · <a href="ledger.html">Axiom ledger</a></p>',
         "<h1>P3: Causal Topological Quantum Field Theory</h1>",
         '<p class="plain">Every numbered statement of P3 (the published text, '
         '<a href="https://doi.org/10.5281/zenodo.25067027">doi:10.5281/zenodo.25067027</a>), with what the SRFormal '
         "repository proves about it. <b>Counted</b>: proved in Lean or Cubical Agda, possibly in a "
         "restricted form (at U(1), say), which the row's last column says. <b>Second row</b>: a "
         "further formal form of a counted statement, not counted again. <b>Specified</b>: a "
         "definition, or a restatement of Mathlib or of a counted row; not counted. "
         "<b>Pending</b>: a definition not yet stated, or an author's claim in a remark. "
         "<b>Cited-dependent</b>: proved from a hypothesis "
         "cited from the literature, not counted. <b>Not a target</b>: interpretive or metatheoretic. "
         "The <b>ledger group</b> says what a result rests on, at most: (a) Lean with its standard "
         "axioms; (b1) plain Cubical Agda; (b2) Cubical Agda with the cohesion modalities; (c) plus "
         "an axiom about the line R; (d) plus a cited hypothesis. Each statement has one line in plain language, its rows, and the "
         "paper's own text (LaTeX source, lightly cleaned).</p>",
         "<p>Statements by status: %s.</p>" % html.escape(", ".join(
             "%s %d" % kv for kv in sorted(tally.items()))),
         "<h2>Directed cobordism and the witness: the main results</h2>"]
    for d in data:
        if not d["head"].startswith("lead:"):
            continue
        st = st_by_key.get(d.get("key"))
        p.append("<h3>%s</h3>" % html.escape(d["head"][5:].strip()))
        if st:
            p.append('<p class="muted"><a href="#%s">%s %s</a></p>' % (
                html.escape(st["key"]), st["kind"], st["number"]))
        p.append('<p class="plain">%s</p>' % html.escape(d["plain"]))
        p.append(rows_table(d["rows"]))
    p.append("<h2>All statements, in the order of the paper</h2>")
    data_by_key = {(d.get("key") or d["head"]): d for d in data if not d["head"].startswith("lead:")}
    for st in stmts:
        d = data_by_key.get(st["key"], {"rows": [], "status": "", "plain": "", "cards": []})
        p.append('<h3 id="%s">%s %s%s</h3>' % (html.escape(st["key"]), st["kind"], st["number"],
                                               (" — " + html.escape(st["title"])) if st["title"] else ""))
        if st["label"]:
            p.append('<p class="muted"><code>%s</code></p>' % html.escape(st["label"]))
        p.append('<p class="plain">%s</p>' % html.escape(d["plain"]))
        p.append(rows_table(d["rows"]) if d["rows"] else extra(d))
        p.append("<details><summary>Published text (LaTeX source, lightly cleaned: references to numbered statements resolved to their numbers, to sections and equations shown as (label), macros expanded, citations as [key])</summary><pre>%s</pre></details>"
                 % html.escape(tex_plain(st["text"], numbers)))
    p.append("</body></html>\n")
    return "".join(p), problems


def main():
    page, problems, counts = build()
    p3, p3_problems = build_p3(parse_papermap())
    problems += p3_problems
    pages = {OUT: page, P3_OUT: p3}
    check = "--check" in sys.argv
    if check:
        stale = [o for o, t in pages.items()
                 if not os.path.exists(o) or open(o, encoding="utf-8").read() != t]
        for p in problems:
            print("PROBLEM:", p)
        for o in stale:
            print("PROBLEM: %s is stale; run python3 scripts/blueprint.py" % os.path.relpath(o, ROOT))
        print("rows by paper/category:", dict(sorted(counts.items())))
        sys.exit(1 if problems or stale else 0)
    os.makedirs(os.path.dirname(OUT), exist_ok=True)
    for o, t in pages.items():
        with open(o, "w", encoding="utf-8") as fh:
            fh.write(t)
        print("wrote", os.path.relpath(o, ROOT))
    print(len(problems), "check problems")
    for p in problems[:80]:
        print("  ", p)


if __name__ == "__main__":
    main()
