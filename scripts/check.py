"""Check source references, import boundaries and draft counts from the repository root."""
import csv
from graphlib import CycleError, TopologicalSorter
import gzip
from pathlib import Path
import re

import check_abc
import check_local_lifts
import edition
import routes


def check(condition, message):
    if not condition:
        raise SystemExit(message)


def check_count(text, label, expected, path):
    numbers = re.findall(r"([0-9][0-9,]*) " + re.escape(label), text)
    check(numbers == [f"{expected:,}"], f"{path}: expected {expected:,} {label}")


def rows(name):
    path = Path("data") / name
    with (gzip.open(path, "rt") if path.suffix == ".gz" else path.open()) as stream:
        yield from csv.DictReader(stream, delimiter="\t")


def check_evidence(sources):
    drafts = {}
    for row in rows("name-evidence.tsv"):
        project, module = row["project"], row["module"]
        check(1 <= int(row["line"]) <= sources.get((project, module), 0),
              f"Invalid source in name evidence: {project} {module}")
        target = row["comparison"]
        n = int(row["comparisonLine"])
        if row["basis"] == "block":
            check(1 <= n <= sources.get((project, target), 0), f"Invalid block: {target}:{n}")
        else:
            if target not in drafts:
                drafts[target] = Path(target).read_text().splitlines()
            check(1 <= n <= len(drafts[target]) and row["suggestion"] in drafts[target][n - 1],
                  f"Update name evidence for {row['original']} at {target}:{n}")


def check_entries(sources):
    targets = set()
    for row in rows("targets.tsv"):
        key = row["project"], "Statements." + row["wrapper"].removesuffix(".lean")
        check(key not in targets, f"Duplicate target {key}")
        targets.add(key)
    wrappers = {key for key in sources if key[1].startswith("Statements.") and "Proved" in key[1]}
    check(targets == wrappers, f"Target inventory mismatch: {sorted(targets ^ wrappers)}")

    entries = set()
    for path in Path("EntryPoints").glob("*/*.lean"):
        matches = re.findall(r"^Source · (\S+) · (\S+) · lines 1–(\d+)$", path.read_text(), re.M)
        check(len(matches) == 1, f"{path}: expected one source marker")
        project, module, end = matches[0]
        key = project, module
        check(project == path.parent.name and key in targets, f"{path}: unknown target {key}")
        check(module.replace("Proved", "") == "Statements." + path.stem, f"{path}: wrong target {module}")
        check(key not in entries, f"{path}: duplicate draft for {key}")
        check(int(end) == sources[key], f"{path}: source ends on line {sources[key]}")
        entries.add(key)
    check(entries == targets, f"Missing entry drafts: {sorted(targets - entries)}")
    return len(entries)


def check_imports(sources):
    graph = {}
    for row in rows("rational-abc-imports.tsv"):
        module = row["module"]
        check(module not in graph, f"Duplicate module {module}")
        check(sources.get(("project-11", module)) == int(row["newlines"]), f"Check {module} in inventory")
        graph[module] = set(row["projectImports"].split()) - {"-"}
    upstream = set(graph)
    files = [Path("RationalAbc.lean"), *Path("RationalAbc").rglob("*.lean"), *Path("Integration").rglob("*.lean")]
    for path in files:
        module = ".".join(path.with_suffix("").parts)
        text = path.read_text()
        for source, a, b in re.findall(r"Project 11 · (\S+) · lines (\d+)–(\d+)", text):
            limit = sources.get(("project-11", source), 0)
            check(1 <= int(a) <= int(b) <= limit, f"{path}: invalid source range {source} {a}–{b}")
        imports = re.findall(r"^\s*(?:(?:public|meta|private)\s+)*import\s+(?:all\s+)?([\w.]+)", text, re.M)
        graph[module] = {m for m in imports if m.split(".")[0] != "Mathlib"}
        if module.startswith("RationalAbc"):
            check(all(m.split(".")[0] == "RationalAbc" for m in graph[module]), f"{path}: non-standalone import")

    for module, deps in graph.items():
        check(deps <= graph.keys(), f"{module}: missing imports {sorted(deps - graph.keys())}")
    try:
        TopologicalSorter(graph).prepare()
    except CycleError as error:
        raise SystemExit("Import cycle: " + " -> ".join(error.args[1])) from None
    reachable = set()
    pending = ["RationalAbc"]
    while pending:
        module = pending.pop()
        if module not in reachable:
            reachable.add(module)
            pending.extend(graph[module])
    orphans = {m for m in graph if m.startswith("RationalAbc.")} - reachable
    check(not orphans, f"Modules omitted from the standalone build: {sorted(orphans)}")
    pending = [m for m in graph if m.startswith("Integration.")]
    seen = set()
    while pending:
        module = pending.pop()
        if module not in seen:
            seen.add(module)
            pending.extend(graph[module])
    forbidden = seen & {"P.M51623", "Statements.AbcInequalityRationalsProved"}
    check(not forbidden, f"Integration reaches original proof: {sorted(forbidden)}")
    return len(seen & upstream)


def main():
    sources = {}
    for row in rows("source-files.tsv.gz"):
        key = row["project"], row["module"]
        check(key not in sources, f"Duplicate source path {key}")
        sources[key] = int(row["lines"])
    check_evidence(sources)
    upstream = check_imports(sources)
    readme = Path("README.md").read_text()
    check_count(readme, "upstream modules", upstream, "README.md")
    library = edition.Library()
    graph, sizes = routes.inputs()
    library.verify(graph)

    def source(module):
        return library.recover(library.lookup("project-11", module)).decode()

    pairs = check_abc.declaration_pairs(source)
    elimination = check_abc.checked_pairs(source, "elimination.tsv")
    projections = check_abc.checked_pairs(
        source, "coefficient-projections.tsv", check_local_lifts.PROJECTION_MODULES
    )
    local_bounds = check_local_lifts.bound_pairs(source)
    print(f"Checked {len(local_bounds)} local bound pairs")
    print(f"Checked {len(projections)} coefficient projection pairs")
    print(f"Checked {len(pairs)} complete-module pairs and {len(elimination)} elimination pairs")
    check_count(readme, f"declarations in {len(check_abc.WEIGHT_MODULES)} project 11 modules",
                len(pairs), "README.md")
    check(routes.status(library, graph, sizes) == routes.STATUS.read_text(),
          "Update proof coverage with python3 scripts/routes.py --update")
    recovered = len(library.by_source)
    check(f"{recovered:,} of {len(sources):,} original paths" in readme, "Update path coverage in README.md")
    check_count(readme, "reading modules", len(library.by_name), "README.md")
    check_count(readme, "proposed names", len(library.inverse), "README.md")
    entries = check_entries(sources)
    progress = Path("PROGRESS.md").read_text()
    modules = re.findall(r"^\| ([PQR]\.M\d+) \| (.+) \|$", progress, re.M)
    check(len({m for m, _ in modules}) == len(modules), "Duplicate source in PROGRESS.md")
    for module, cell in modules:
        links = re.findall(r"\]\(([^)]+\.lean)\)", cell)
        check(("project-11", module) in sources, f"PROGRESS.md: unknown source {module}")
        check(links and all(Path(p).is_file() for p in links), f"PROGRESS.md: missing draft for {module}")
    drafts = entries + len(modules)
    for name, text in [("README.md", readme), ("PROGRESS.md", progress)]:
        check_count(text, "whole-file drafts", drafts, name)
    print(f"{len(sources):,} sources, {entries} entries, {drafts} whole-file drafts, {upstream:,} upstream modules")


if __name__ == "__main__":
    main()
