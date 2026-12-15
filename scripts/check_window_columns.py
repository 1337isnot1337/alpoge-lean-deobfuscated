"""Compare Taylor coefficient spaces and the evaluation kernel at one."""
import re

from check_abc import CHECK_PAIRS, checked_pairs, original


def coefficient_comparisons(directory):
    """The product test on Fin e uses the shared coordinate-space model."""
    module = "P.M39329"
    pairs = checked_pairs(lambda m: original(directory, m), "abc-window-columns.tsv", (module,))
    names = {
        "w322504": "ValuedSpace", "v089970": "matrixAction", "w830422": "matrixAction_apply",
        "w264436": "JetSteps.productSpace", "v747052": "SubmoduleModel", "v663963": "comap2",
        "w553964": "subspaceLength", "w361357": "length_eq_map_add_kernel",
        "w629957": "dim_bot", "w168669": "length_mono",
    }
    columns = original(directory, module, (10, 10), (12, 144))
    columns = re.sub(r"\b\w+\b", lambda m: names.get(m[0], m[0]), columns)
    return "\n".join([
        "open RationalAbcReading.LocalGeometry.LinearSystems",
        "open SubmoduleModel Coordinates.GaussianGrid ValuedSpace",
        "open RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation",
        "noncomputable section",
        columns.replace("(w380618 _ _)", "GapFrame.product_test"), "end",
        CHECK_PAIRS.replace("PAIRS", ",\n    ".join(pairs)),
    ])


SUITES = {"abc-window-columns": coefficient_comparisons}
