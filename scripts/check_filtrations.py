"""Check the construction and metric of real-indexed lattice filtrations."""

import csv
import re

from check_abc import ROOT
from check_geometry_support import ISOLATED, READING, TRANSPORT, index
from check_local_geometry import original, rename, slice_body, validate_model

LATTICE = ("P.M01175", "P.M54777", "P.M49428")
BASE = ("P.M50206", "P.M81685", "P.M29834", "P.M39137", "P.M92571", "P.M59505")
JOINT = ("P.M96915", "P.M74361", "P.M49636", "P.M81603")
PAIRING = ("P.M64343", "P.M20270", "P.M87619", "P.M02502", "P.M48127", "P.M16947", "P.M16301")
METRIC = ("P.M60512", "P.M11502", "P.M95757", "P.M02727", "P.M80258", "P.M53332")
TABLES = {
    "abc-lattice-filtrations": ("LatticeFiltrations", BASE),
    "abc-joint-measure": ("FiltrationMeasures", JOINT),
    "abc-filtration-pairing": ("FiltrationPairing", PAIRING),
    "abc-filtration-metric": ("FiltrationMetric", METRIC),
}
ANONYMOUS = {
    ("P.M59505", 67): "instLattice",
    ("P.M96915", 47): "instFiniteUnitInterval",
    ("P.M74361", 69): "instFiniteSlice",
    ("P.M81603", 18): "instFiniteJoint",
    ("P.M81603", 19): "instFiniteDistribution",
    ("P.M02502", 96): "instCountableRationalPair",
    ("P.M53332", 21): "instMetricSpace",
}


def named(module, text):
    """Identify each anonymous instance by its archive line before giving it a name."""
    lines = text.splitlines()
    for (m, line), name in ANONYMOUS.items():
        if m == module:
            if not lines[line - 1].startswith("instance "):
                raise ValueError(f"Missing anonymous instance {m}:{line}")
            lines[line - 1] = lines[line - 1].replace("instance ", "instance " + name + " ", 1)
    return "\n".join(lines)


def translate(code, names, module):
    # Distinguish the finite support lemma from the ordered enumeration,
    # and the open sum step from two local inequalities.
    if module in ("P.M87619", "P.M16947"):
        code = code.replace("w481693", "exists_ordered_levels")
    if module == "P.M87619":
        code = code.replace("w573381", "hAnti").replace("w755921", "hSwap")
    if module == "P.M02502":
        code = code.replace("w755921", "openSumStep").replace("w766448", "hUnionAddInter")
        code = code.replace("have w391512", "have hValuation").replace("at w391512", "at hValuation")
    if module == "P.M11502":
        code = code.replace("w305471", "hClipError")
    if module == "P.M02727":
        code = code.replace("w305471", "hTailBound")
    if module == "P.M95757":
        code = code.replace("w098123", "hQuadraticNonneg")
    if module == "P.M53332":
        code = code.replace("v452909", "filtrationMetric_complete")
        code = code.replace("w371586.w575189", "w371586.integral_step_dist_le")
        code = code.replace("w575189", "integrable_step_dist_and_bound")
    return rename(code, names, module)


def render(archive, names, namespace):
    blocks = ["noncomputable section\nnamespace " + namespace]
    for module, text in archive.items():
        body = translate(text, names, module)
        blocks.append(f"-- Project 11 · {module}\nsection\n{body}\nend")
    blocks.append("end " + namespace + "\n")
    return "\n\n".join(blocks)


def source_rows(archive, names, path, text):
    targets = {item: line for line, item in index(path, text).items()}
    for module, code in archive.items():
        for line, (kind, name) in index(module, named(module, code)).items():
            target = READING + "." + translate(name, names, module)
            target_line = targets.pop((kind, target))
            if kind == "instance" and re.search(r": (?:IsFiniteMeasure|Countable) ", code.splitlines()[int(line) - 1]):
                kind = "theorem instance"
            if (module, int(line)) in ANONYMOUS:
                name = name.rsplit(".", 1)[0] + f".<anonymous:{line}>"
            yield dict(project="project-11", source_module=module, source_line=line,
                       source_name=name, kind=kind, reading_name=target,
                       reading_file=path, reading_line=target_line)
    if targets:
        raise ValueError(f"Unmapped declarations in {path}")


def bodies(archive):
    from check_local_geometry import stripped
    texts = {m: stripped(named(m, text)).replace(" \n", "\n") for m, text in archive.items()}
    # Explicitly convert between membership in Iio and strict inequality.
    if "P.M39137" in texts:
        texts["P.M39137"] = texts["P.M39137"].replace(
            "(max_lt b.2 c.2)", "(mem_Iio.mpr (max_lt (mem_Iio.mp b.2) (mem_Iio.mp c.2)))")
    if "P.M96915" in texts:
        texts["P.M96915"] = texts["P.M96915"].replace(
            "fun s hs => neg_le_neg hs }", "fun s hs => mem_Iic.mpr (neg_le_neg (mem_Ici.mp hs)) }")
    if "P.M87619" in texts:
        texts["P.M87619"] = texts["P.M87619"].replace(
            "⟨a + b, lt_sub_iff_add_lt.1 ha⟩", "⟨a + b, mem_Iio.mpr (lt_sub_iff_add_lt.mp (mem_Iio.mp ha))⟩")
    return texts


def comparisons(directory, table):
    previous = validate_model(directory)
    names = previous.copy()
    with (ROOT / "data/filtration-names.tsv").open(encoding="utf-8") as stream:
        extra = list(csv.DictReader(stream, delimiter="\t"))
    for row in extra:
        key, name = row["original"], row["reading"]
        if not re.fullmatch(r"[vw][0-9]{6}", key) or not re.fullmatch(r"[a-zA-Z][a-zA-Z_0-9]*", name):
            raise ValueError("Invalid filtration name")
        names[key] = name
    if len(names) != len(set(names.values())):
        raise ValueError("Conflicting filtration names")
    archives = {m: original(directory, m) for _, modules in TABLES.values() for m in modules}
    used = set(re.findall(r"[vw][0-9]{6}", "\n".join(archives.values())))
    if used - names.keys() or len(extra) != len(set(row["original"] for row in extra) & used):
        raise ValueError("Wrong set of filtration names")

    # The first three lattice prerequisites already have their own replay.
    prerequisites = {m: slice_body(directory, m, (), "") for m in LATTICE}
    blocks = [render(prerequisites, previous, ISOLATED), "end"]
    for key, (file, modules) in TABLES.items():
        path = f"RationalAbc/LocalEstimate/{file}.lean"
        draft = (ROOT / path).read_text(encoding="utf-8")
        archive = {m: archives[m] for m in modules}
        source = bodies(archive)
        if not draft.endswith(render(source, names, READING)):
            raise ValueError(f"Check the archived blocks in {path}")
        blocks.extend([render(source, names, ISOLATED), "end"])
        if key == table:
            break
    rows = list(source_rows(archive, names, path, draft))
    with (ROOT / f"data/{table}.tsv").open(encoding="utf-8") as stream:
        if rows != list(csv.DictReader(stream, delimiter="\t")):
            raise ValueError(f"Wrong declaration map for {table}")
    targets = ",\n    ".join("`" + row["reading_name"] for row in rows)
    values = sum(r["kind"] in {"def", "abbrev", "instance"} for r in rows)
    proofs = ", ".join("`" + row["reading_name"] for row in rows if row["kind"] == "theorem instance")
    check = TRANSPORT.replace("NAMES", targets).replace("THEOREM_INSTANCES", proofs)
    blocks.append(check.replace("EXPECTED_VALUES", str(values)))
    return "\n".join(blocks)


SUITES = {t: (lambda directory, table=t: comparisons(directory, table)) for t in TABLES}
