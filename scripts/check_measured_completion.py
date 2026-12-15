"""Replay the order realization, relative length and metric completion modules."""

import csv
import re

from check_abc import ROOT
from check_geometry_support import ISOLATED, READING, TRANSPORT, index
from check_local_geometry import PRELUDES, original, rename, slice_body, validate_model

TABLE = "abc-measured-completion"
FILE = "RationalAbc/LocalEstimate/MeasuredCompletion.lean"
MODULES = (
    "P.M72098", "P.M11853", "P.M12098", "P.M16174", "P.M93497",
    "P.M71159", "P.M54279", "P.M68011", "P.M76425",
)


def declarations(path, text):
    """Keep the declaration name after the final explicit namespace reset."""
    text = re.sub(r"^scoped instance ", "instance ", text, flags=re.M)
    for line, (kind, name) in index(path, text).items():
        yield line, kind, name.split("_root_.")[-1]


def translate(code, names, module):
    # The internal completion theorem includes density. Its public
    # namesake drops density, while a second public theorem keeps it.
    if module == "P.M68011":
        code = code.replace("w149056", "exists_dense_strict_extension")
    if module == "P.M76425":
        code = code.replace("w289466.w149056", "w289466.exists_dense_strict_extension")
    if module == "P.M11853":
        code = code.replace("e | w713276", "e | hNonempty")
        code = code.replace("v114051.depth w713276", "v114051.depth hNonempty")
    return rename(code, names, module)


def source_rows(archive, names, text):
    targets = {(kind, name): line for line, kind, name in declarations(FILE, text)}
    for module, code in archive.items():
        for line, kind, name in declarations(module, code):
            target = READING + "." + translate(name, names, module)
            yield dict(project="project-11", source_module=module, source_line=line,
                       source_name=name, kind=kind, reading_name=target, reading_file=FILE,
                       reading_line=targets.pop((kind, target)))
    if targets:
        raise ValueError(f"Unmapped completion declarations in {FILE}")


def render(archive, names, namespace):
    blocks = ["noncomputable section\nnamespace " + namespace]
    for module, code in archive.items():
        body = translate(code, names, module)
        # The three root declarations belong under the same outer prefix
        # as the other model definitions, even in the isolated replay.
        body = body.replace("_root_.LinearSystems.", f"_root_.{namespace}.LinearSystems.")
        blocks.append(f"-- Project 11 · {module}\nsection\n{body}\nend")
    blocks.append("end " + namespace + "\n")
    return "\n\n".join(blocks)


def comparisons(directory):
    previous = validate_model(directory)
    archive = {m: original(directory, m) for m in MODULES}
    bodies = {m: slice_body(directory, m, (), "") for m in MODULES}
    with (ROOT / "data/measured-completion-names.tsv").open(encoding="utf-8") as stream:
        extra = list(csv.DictReader(stream, delimiter="\t"))
    names = previous | {item["original"]: item["reading"] for item in extra}
    if len(names.values()) != len(set(names.values())) or any(
        not re.fullmatch(r"[vw][0-9]{6}", item["original"]) or
        not re.fullmatch(r"[a-zA-Z][a-zA-Z_0-9]*", item["reading"]) for item in extra
    ):
        raise ValueError("Invalid completion names")
    used = set(re.findall(r"[vw][0-9]{6}", "\n".join(archive.values())))
    if used - names.keys() or len(extra) != len(set(row["original"] for row in extra) & used):
        raise ValueError("Wrong set of completion names")
    draft = (ROOT / FILE).read_text(encoding="utf-8")
    if not draft.endswith(render(bodies, names, READING)):
        raise ValueError(f"Check the complete source blocks in {FILE}")
    rows = list(source_rows(archive, names, draft))
    with (ROOT / f"data/{TABLE}.tsv").open(encoding="utf-8") as stream:
        if rows != list(csv.DictReader(stream, delimiter="\t")):
            raise ValueError("Wrong declaration map for measured completion")

    # Build the same concrete lattice model in isolation so that field
    # notation resolves against the replay instead of the imported proof.
    prerequisites = {m: slice_body(directory, m, ranges, end)
                     for m, ranges, end in PRELUDES["GeometryLattices"]}
    targets = ",\n    ".join("`" + row["reading_name"] for row in rows)
    values = sum(r["kind"] in {"def", "abbrev", "instance"} for r in rows)
    check = TRANSPORT.replace("NAMES", targets).replace("THEOREM_INSTANCES", "")
    return "\n".join([render(prerequisites, previous, ISOLATED), "end",
                      render(bodies, names, ISOLATED), "end",
                      check.replace("EXPECTED_VALUES", str(values))])


SUITES = {TABLE: comparisons}
