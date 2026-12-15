"""Compare finite powers and the repetition homomorphism."""
import re

from check_abc import CHECK_PAIRS, checked_pairs, original


def comparisons(directory):
    module = "P.M21928"
    pairs = checked_pairs(lambda m: original(directory, m), "abc-amplification.tsv", (module,))
    names = {
        "v089970": "matrixAction", "w830422": "matrixAction_apply",
        "w520108": "IsSubmoduleSystem", "w570603": "comap_mem",
        "v376620": "ofLaws", "v663963": "comap2", "v361912": "stack",
        "v089462": "mem_pi", "v501117": "mem_map2", "w875400": "pi_sup",
        "w110780": "pi_inf", "w003661": "pi_top", "w843876": "pi_bot",
        "w169061": "mapComm", "w884161": "comapComm", "w433160": "IsMeasuredSystem",
        "w644840": "relative_zero", "w961613": "rel_inf_right_eq",
        "w788805": "IsStrictCompleteFinite", "w924590": "MeasuredSystem",
        "w306537": "rel_ne_top", "w553964": "subspaceLength",
        "tov747052": "toSubmoduleModel",
    }
    text = original(directory, module, (8, 158))
    text = re.sub(r"\b\w+\b", lambda m: names.get(m[0], m[0]), text)
    text = text.replace("v747052.{u}", "SubmoduleModel.{u}")
    text = text.replace("w322504.{u}", "ValuedSpace.{u}")
    text = text.replace("w322504.ofLaws", "ValuedSpace.ofLaws")
    # Keep the original definitions in the comparison list. Use their
    # shared, definitionally equal versions for dot notation downstream.
    text = text.replace(".v440608 ", ".amplification ")
    return "\n".join([
        "open RationalAbcReading.LocalGeometry.LinearSystems",
        "open SubmoduleModel ValuedSpace",
        text, "end",
        CHECK_PAIRS.replace("PAIRS", ",\n    ".join(pairs)),
    ])


SUITES = {"abc-amplification": comparisons}
