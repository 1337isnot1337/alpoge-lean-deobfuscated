"""Compare four standalone local estimates without importing Integration.

The larger weighted-count replay separately checks their assembly wrappers.
Here the original theorem headers are checked at the teaching declarations
themselves. Named records are shared only after a field-by-field comparison.
"""

import csv
import re

from check_abc import ROOT, CHECK_PAIRS, checked_pairs, original
from check_uniform import REUSE_READING

# Last line of each theorem header, in source order.
HEADERS = {
    "abc-scale": ("P.M50915", (12, 49)),
    "abc-box-mass": ("P.M38660", (15, 19, 27, 33, 40, 85, 135, 184, 224, 231, 242)),
    "abc-duality": ("P.M30284", (13, 28, 33)),
    "abc-congruence": ("P.M13441", (8,)),
}


def verify_shape(directory, module, start, stop, file, names):
    """Allow whitespace and the specified identifier changes only."""
    snippet = original(directory, module, (start, stop))
    renamed = re.sub(r"\b\w+\b", lambda m: names.get(m[0], m[0]), snippet)
    teaching = (ROOT / f"RationalAbc/LocalEstimate/{file}.lean").read_text(encoding="utf-8")
    if " ".join(renamed.split()) not in " ".join(teaching.split()):
        raise ValueError(f"Check {module}:{start} against {file}")


def box_prelude(directory, mass):
    verify_shape(directory, "P.M31764", 25, 32, "Parameters", {"w478944": "BoxParameters"})
    verify_shape(directory, "P.M31216", 131, 136, "Parameters",
                 {"w991617": "ScaleConditions", "w938749": "tolerance", "w865349": "large"})
    parts = [
        original(directory, "P.M31764", (11, 11)),
        "abbrev w478944 := RationalAbcReading.LocalEstimate.BoxParameters",
    ]
    if mass:
        parts.extend([
            "open MeasureTheory ProbabilityTheory",
            original(directory, "P.M31764", (17, 20), (22, 22), (34, 35), (38, 40), (59, 59)),
        ])
    parts.extend([
        original(directory, "P.M31764", (167, 167)),
        "namespace w439130.w873140",
        "open w357961.w560388.w779380 (w478944)",
        "abbrev w991617 := RationalAbcReading.LocalEstimate.ScaleConditions",
        original(directory, "P.M31216", (125, 126)),
        original(directory, "P.M57609", (39, 41)),
        "end w439130.w873140",
    ])
    if mass:
        parts.extend([
            original(directory, "P.M36453", (7, 24), (106, 106)), "end",
            original(directory, "P.M29448", (12, 12), (15, 17), (84, 84)),
            "namespace w439130.w873140",
            "open w357961.w560388.w779380 (w478944 w733344 w957165)",
            "open w357961.w560388.w846893 (v973332)",
            original(directory, "P.M31216", (127, 129)),
            original(directory, "P.M57609", (44, 50), (104, 104)),
            "end w439130.w873140",
        ])
    return parts


def duality_prelude(directory):
    # Keep the original five laws as an independent structure and prove
    # that the teaching record can be used in either direction.
    statement = original(directory, "P.M57609", (76, 81))
    if statement.count("v411299") != 1:
        raise ValueError("Unexpected duality input in P.M57609")
    return [
        original(directory, "P.M62496", (7, 10), (14, 14), (18, 25), (34, 34), (44, 53)),
        "end w357961.w560388.w846893",
        "namespace w439130.w873140",
        "open w357961 w357961.w560388.w779380 w357961.w560388.w846893",
        statement.replace("w823176", "spanWithSourceDuality"),
        statement.replace("v411299", "RationalAbcReading.LocalEstimate.Duality"),
        """
example : spanWithSourceDuality ↔ w823176 := by
  constructor
  · intro h p _ ι _ _ dep π E hd
    exact h p ι dep π E ⟨hd.surj, hd.ker, hd.point_constant, hd.map_point, hd.map_weight⟩
  · intro h p _ ι _ _ dep π E hd
    exact h p ι dep π E ⟨hd.surj, hd.ker, hd.w265309, hd.w905348, hd.w278090⟩
end w439130.w873140
""",
    ]


def congruence_prelude(directory):
    # The lattice expression constructors and map, including recursive
    # calls to bind, are shared only after checking their actual code.
    verify_shape(directory, "P.M41727", 13, 16, "Constraints", {"w689164": "LatticeExpression"})
    verify_shape(directory, "P.M41727", 26, 30, "Constraints",
                 {"w689164": "LatticeExpression", "v011456": "bind"})
    verify_shape(directory, "P.M56484", 15, 17, "Constraints",
                 {"w667447": "Constraint", "t": "atPoint", "c": "weightCut"})

    def read(module, *ranges):
        text = original(directory, module, *ranges)
        return re.sub(r"\.(t|c)\b", lambda m: ".atPoint" if m[1] == "t" else ".weightCut", text)

    return [
        "open scoped NNReal",
        "abbrev w357961.w560388.w689164 := RationalAbcReading.LocalEstimate.LatticeExpression",
        "abbrev w439130.w667447 := RationalAbcReading.LocalEstimate.Constraint",
        original(directory, "P.M13756", (16, 16), (18, 20)), "end w357961.w080701",
        original(directory, "P.M35199", (5, 6)),
        "open w357961.w560388 (w689164)",
        read("P.M35199", (33, 46)),
        "namespace w439130.G", "variable {ι : Type}",
        read("P.M38138", (48, 50)), "end w439130.G",
        read("P.M67108", (18, 18), (25, 26), (29, 31), (52, 52)),
        "open w357961.w560388 (w689164)",
        "open w357961.w560388.w779380 (w646443)",
        "open w357961.w560388.w846893",
        "variable {ι : Type} [Fintype ι] [DecidableEq ι]",
        read("P.M31216", (114, 122)),
        read("P.M57609", (94, 97), (130, 130)),
    ]


def comparisons(directory, suite):
    module, ends = HEADERS[suite]
    text = original(directory, module)
    table = suite + ".tsv"
    pairs = checked_pairs(lambda _: text, table, (module,))
    with (ROOT / "data" / table).open(encoding="utf-8") as stream:
        rows = list(csv.DictReader(stream, delimiter="\t"))

    chunks = [REUSE_READING, "noncomputable section"]
    if suite in ("abc-scale", "abc-box-mass"):
        chunks.extend(box_prelude(directory, suite == "abc-box-mass"))
    else:
        chunks.extend([
            original(directory, "P.M36453", (7, 49), (51 if suite == "abc-duality" else 55, 89),
                     (93, 95), (106, 106)), "end",
            original(directory, "P.M31764", (11, 11), (14, 14), (167, 167)),
        ])
        chunks.extend(duality_prelude(directory) if suite == "abc-duality" else congruence_prelude(directory))

    # Retain all source variables, section boundaries and theorem statements.
    # Each proof is the corresponding checked teaching theorem, even for
    # private helpers. The second comparison checks the complete types.
    lines = text.splitlines()
    for row, last in reversed(list(zip(rows, ends, strict=True))):
        start = int(row["source_line"])
        if start > last or not lines[last - 1].endswith(" := by"):
            raise ValueError(f"Check {module}:{start}–{last}")
        stop = last
        while stop < len(lines) and (not lines[stop].strip() or lines[stop][0].isspace()):
            stop += 1
        path = row["reading_file"][:-5].replace("/", ".")
        if not path.startswith("RationalAbc.LocalEstimate."):
            raise ValueError(f"Expected a standalone reading for {module}:{start}")
        lines[last - 1:stop] = [lines[last - 1] + f" reuse_reading {path} {row['reading_name']}", ""]
    chunks.extend(line for line in lines if not line.startswith("import "))
    chunks.extend(["end"] * (1 + lines.count("noncomputable section")))
    chunks.append(CHECK_PAIRS.replace("PAIRS", ",\n    ".join(pairs)))
    return "\n".join(chunks)


SUITES = {name: (lambda directory, suite=name: comparisons(directory, suite)) for name in HEADERS}
