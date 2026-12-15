"""Validate the concrete lift model, then compare both lift proofs at their archived types."""

import csv
import re

from check_abc import ROOT, CHECK_PAIRS, checked_pairs, original
from check_local_lifts import LATTICE_MODULES


# Match the dependency slices used in check_local_lifts.py's arithmetic
# replay. No upstream Lean package or Integration imports are needed.
MODELS = (
    ("P.M96269", ((9, 42), (51, 51), (66, 68)), "end w322504\nend w357961"),
    ("P.M25147", ((11, 27), (29, 35), (41, 46), (131, 134)), "end w420018\nend w357961"),
    ("P.M32817", ((9, 28),), "end w420888\nend w357961.w560388.w779380"),
    ("P.M31764", ((8, 40), (59, 59), (63, 82), (85, 85), (89, 90), (93, 95),
                   (101, 101), (165, 167)), ""),
    ("P.M36453", ((7, 95), (106, 106)), ""),
    ("P.M29448", ((12, 19), (84, 84)), ""),
    ("P.M41727", ((11, 19), (22, 25), (31, 34), (104, 104), (172, 172)), ""),
    ("P.M56484", ((7, 9), (15, 17), (121, 121)), ""),
    ("P.M62496", ((7, 10), (14, 14), (18, 25), (34, 34), (44, 53), (69, 69)), ""),
    ("P.M31216", ((10, 15), (19, 29), (42, 53), (60, 113), (123, 154)), ""),
    ("P.M52671", ((11, 17),), "end w357961.w560388.w779380"),
    ("P.M57609", ((3, 8), (33, 41), (51, 62), (107, 107), (130, 130)), ""),
)
PRELUDES = {
    "GeometryLattices": tuple((m, (), "") for m in LATTICE_MODULES),
    "GeometryModel": MODELS,
}
SOURCE_ROOT = ROOT / "RationalAbc/LocalEstimate"
PROOFS = ("P.M45432", "P.M83716")


def stripped(text):
    return re.sub(r"^(?:module|(?:public )?import [\w.]+|@\[expose\] public section|"
                  r"noncomputable section|set_option linter.unusedSectionVars false)\n", "", text, flags=re.M).strip()


def slice_body(directory, module, ranges, close):
    body = stripped(original(directory, module, *ranges))
    if module == "P.M31764":
        body = body.replace("def v129527 (P :", "def boundarySpace (P :")
    # Retain all automatically included finite-index hypotheses, even
    # when the individual proof does not rely on the instance.
    if module == "P.M80787":
        body = body.replace("[Fintype J]", "[finiteJ : Fintype J]", 1)
        body = re.sub(r"(?m)^theorem (\w+) \(s : Finset J\)",
                      r"include finiteJ in\ntheorem \1 (s : Finset J)", body)
    if module == "P.M19394":
        body = body.replace("[Fintype κ]", "[finiteKappa : Fintype κ]", 1)
        body = body.replace("theorem w442151 ", "include finiteKappa in\ntheorem w442151 ")
        body = body.replace("(he : e * e = e) (w681963", "(_he : e * e = e) (w681963")
    if module == "P.M31575":
        body = body.replace("theorem Hom.v636127 ", "set_option maxHeartbeats 600000 in\ntheorem Hom.v636127 ")
    if module == "P.M60539":
        body = body.replace("simpa using mem_top x", "simp")
        body = body.replace("[Finset.inf_insert, v695908, ih]", "[Finset.inf_insert, ih]")
        body = body.replace("empty => simp [w237600]", "empty => simp")
    return body + ("\n" + close if close else "")


def rename(text, names, module):
    # The boundary subspace in the geometric model and the polynomial
    # type in the coordinate algebra have the same source spelling.
    text = text.replace(".v129527 ", ".boundarySpace ")
    if module in ("P.M29448", "P.M31216"):
        text = text.replace("v834982", "coordinatesOverSlots")
    if module in ("P.M31216", "P.M57609", "P.M83716"):
        text = text.replace("v394629", "boxParameters")
    if module == "P.M83716":
        text = text.replace("w278090", "weightBounds")
    # These names occur in unrelated set and directed-family statements.
    if module in ("P.M96151", "P.M96269"):
        text = text.replace("v482028", "subspaces_have_lub").replace("w701853", "subspaces_have_glb")
    if module == "P.M96151":
        text = text.replace("w573381", "hPreservesValue")

    def lookup(match):
        old = match[0]
        if old.startswith("to") and old[2:] in names:
            return "to" + names[old[2:]]
        return names.get(old, old)
    return re.sub(r"[a-zA-Z_][a-zA-Z_0-9]*", lookup, text)


def validate_model(directory):
    """Regenerate the formal content of every support block before sharing its types."""
    with (ROOT / "data/local-geometry-names.tsv").open(encoding="utf-8") as stream:
        rows = list(csv.DictReader(stream, delimiter="\t"))
    names = {r["original"]: r["reading"] for r in rows}
    if len(set(names.values())) != len(rows) or len(names) != len(rows):
        raise ValueError("Ambiguous local geometry names")
    if any(not re.fullmatch("[vw][0-9]{6}", k) or not re.fullmatch("[A-Za-z][A-Za-z_0-9]*", n)
           for k, n in names.items()):
        raise ValueError("Invalid local geometry rename")
    texts = {}
    for part, specs in PRELUDES.items():
        path = SOURCE_ROOT / (part + ".lean")
        draft = path.read_text(encoding="utf-8")
        blocks = ["noncomputable section\nnamespace RationalAbcReading.LocalGeometry"]
        for module, ranges, close in specs:
            if module == "P.M31764":
                blocks.append("open w357961")
            if module == "P.M31216":
                blocks.append("open scoped NNReal BigOperators\nopen w357961.w560388.w779380 w357961.w560388.w846893")
            source = slice_body(directory, module, ranges, close)
            texts[module] = source
            span = ", ".join(str(a) if a == b else f"{a}–{b}" for a, b in ranges)
            label = f"-- Project 11 · {module}" + (f" · lines {span}" if ranges else "")
            blocks.append(f"{label}\nsection\n{rename(source, names, module)}\nend")
        blocks.append("end RationalAbcReading.LocalGeometry\n")
        regenerated = "\n\n".join(rename(block, names, "") for block in blocks)
        if not draft.endswith(regenerated):
            raise ValueError(f"Check the archived support blocks in {path}")
    raw = "\n".join([*texts.values(), *(stripped(original(directory, m)) for m in PROOFS)])
    if set(names) != set(re.findall(r"[vw][0-9]{6}", raw)):
        raise ValueError("Missing or extra geometry names")
    if set(names.values()) & set(re.findall(r"[a-zA-Z_][a-zA-Z_0-9]*", raw)):
        raise ValueError("Geometry substitution captures a literal identifier")
    return names


def lift_comparisons(directory):
    """Recheck both original proofs at exactly the concrete ambient types."""
    def source(module):
        return original(directory, module)

    names = validate_model(directory)
    pairs = checked_pairs(source, "abc-geometry-lifts.tsv", PROOFS)
    # Keep the five comparison names, and their enclosing namespaces,
    # separate from the shared ambient declarations.
    for old in ("w923424", "w725146", "w191230", "w385863", "w203591"):
        del names[old]
    parts = [
        "noncomputable section",
        "open RationalAbcReading.LocalGeometry",
        "open RationalAbcReading.LocalGeometry.PrimeGeometry",
        "open RationalAbcReading.LocalGeometry.PrimeGeometry.Estimates",
    ]
    for module in PROOFS:
        text = rename(stripped(source(module)), names, module)
        text = text.replace("PrimeGeometry.Estimates", "w439130.w873140")
        parts.extend(["section", text, "end"])
    parts.extend(["end", CHECK_PAIRS.replace("PAIRS", ",\n    ".join(pairs))])
    return "\n".join(parts)


SUITES = {"abc-geometry-lifts": lift_comparisons}
