"""Compare the finite weight window and diagonal error estimate."""
import re

from check_abc import CHECK_PAIRS, checked_pairs, original


def window_comparisons(directory):
    """Use the common resolution and compare the Unit-coordinate submodule."""
    module = "P.M39429"
    pairs = checked_pairs(lambda m: original(directory, m), "abc-weight-window.tsv", (module,))
    prefix = "RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation"
    for old, new in (("v602622", "slotSubspace"), ("w690527", "WeightWindow.slot_mem"),
                     ("w319274", "WeightWindow.slot_mono")):
        pairs.append(f"(`w357961.w080701.w072085.{old}, `{prefix}.{new})")
    names = {
        "w322504": "ValuedSpace", "w067741": "IntegerResolution", "v825352": "operatorImage",
        "tov747052": "toSubmoduleModel", "w775052": "endomorphismAlgebra", "v688623": "diagonal",
        "v494659": "atLeast", "v269580": "below", "w388229": "mapEnd_atLeast",
        "w774933": "mapEnd_below", "w775305": "orthogonal", "v538817": "isCompl_atLeast_below",
        "w459284": "mul_diagonal", "w553964": "subspaceLength", "w629957": "dim_bot",
        "w617414": "length_sup_le",
    }
    window = original(directory, module, (11, 13), (15, 98))
    window = re.sub(r"\b\w+\b", lambda m: names.get(m[0], m[0]), window)
    header, body = window.split("theorem w104456", 1)
    return "\n".join([
        "open RationalAbcReading.LocalGeometry.LinearSystems",
        "open SubmoduleModel Coordinates.GaussianGrid ValuedSpace",
        "noncomputable section", header,
        original(directory, "P.M39329", (14, 16)),
        "section", "variable {ι : Type} [Fintype ι]",
        original(directory, "P.M26162", (48, 49)), "end",
        "theorem w104456" + body.replace("v747052.Sub.v041526", "v041526"),
        "end",
        CHECK_PAIRS.replace("PAIRS", ",\n    ".join(pairs)),
    ])


SUITES = {"abc-weight-window": window_comparisons}
