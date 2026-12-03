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


def parse_names(cell):
    """[(name, file)] from a cell like "`a`, `b` — `F.lean`; `c` — `G.agda`"."""
    out = []
    for group in cell.split(";"):
        if "—" not in group:
            continue
        left, right = group.rsplit("—", 1)
        files = re.findall(r"`([^`]+\.(?:lean|agda))`", right)
        names = re.findall(r"`([^`]+)`", left)
        if not files:
            continue
        for n in names:
            n = n.strip()
            if not n or n.startswith("#") or " " in n and not re.match(r"^module \S+$", n):
                continue
            n = re.sub(r"^module ", "", n)
            out.append((n, tuple(files)))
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
            category = "counted" if cls.startswith("(a)") else "specified (class %s)" % cls
        cards = re.findall(r"\[(\d+)\]\(([^)]+)\)", row.get("Card", ""))
        rows.append({
            "paper": c[0][:2], "location": c[0], "section": section, "raw": line,
            "statement": row.get("Statement (plain)", row.get("Sentence", row.get("Statement", ""))),
            "class": cls if "Specified" not in section else "(b)/(c)",
            "category": category,
            "missing": row.get("Missing theory", ""),
            "cards": cards,
            "names": parse_names(row.get(names_col, "")) if names_col else [],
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
             "cited" if r["category"].startswith("cited") else "specified")
        counts[k] = counts.get(k, 0) + 1

    parts = ["""<!doctype html>
<html lang="en"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>SRFormal Blueprint</title>
""" + STYLE + """</head><body>
<h1>SRFormal Blueprint</h1>
<p class="muted">Generated by <code>scripts/blueprint.py</code> from <code>docs/PaperMap.md</code> and the
statement cards. Classes: (a) content, (b) specification, (c) restatement. Only (a) is counted.
What each row depends on: the <a href="ledger.html">axiom ledger</a> (generated by
<code>scripts/ledger.py</code>; the Ledger column links each row to it).</p>
"""]
    parts.append("<table><tr><th>Paper</th><th>counted (a)</th><th>specified</th>"
                 "<th>out of reach</th><th>pending</th><th>cited hypothesis</th><th>not a target</th></tr>")
    for p in ("P1", "P2", "P3"):
        parts.append("<tr><td>%s</td>%s</tr>" % (p, "".join(
            "<td>%d</td>" % counts.get((p, k), 0)
            for k in ("counted", "specified", "out of reach", "pending", "cited", "not a target"))))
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


def main():
    page, problems, counts = build()
    check = "--check" in sys.argv
    if check:
        stale = not os.path.exists(OUT) or open(OUT, encoding="utf-8").read() != page
        for p in problems:
            print("PROBLEM:", p)
        if stale:
            print("PROBLEM: site/index.html is stale; run python3 scripts/blueprint.py")
        print("rows by paper/category:", dict(sorted(counts.items())))
        sys.exit(1 if problems or stale else 0)
    os.makedirs(os.path.dirname(OUT), exist_ok=True)
    with open(OUT, "w", encoding="utf-8") as fh:
        fh.write(page)
    print("wrote", os.path.relpath(OUT, ROOT), "-", len(problems), "check problems")
    for p in problems[:80]:
        print("  ", p)


if __name__ == "__main__":
    main()
