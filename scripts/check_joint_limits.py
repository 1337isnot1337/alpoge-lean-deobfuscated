"""Compare the construction of a limiting joint measure."""
import re

from check_abc import CHECK_PAIRS, checked_pairs, original


def comparisons(directory):
    module = "P.M20904"
    pairs = checked_pairs(lambda m: original(directory, m), "abc-joint-limits.tsv", (module,))
    names = {
        "w560912": "LatticeFiltration", "w694147": "CompleteValuedLattice",
        "w663959": "jointMeasure", "w317781": "memLp_fst_jointMeasure",
        "w039952": "memLp_snd_jointMeasure", "w336717": "excessSq", "v311397": "truncate",
        "w645517": "continuous_excessSq", "w935884": "integrable_excessSq",
        "w519821": "integrable_norm_sq", "w891747": "dist_sq_excess",
        "w687610": "map_fst_jointMeasure", "w362420": "map_snd_jointMeasure",
        "v821677": "Ultraproduct", "v908891": "pair", "w076839": "jointMeasure_Ici_prod_Ici",
        "w466224": "tendsto_val", "w714832": "WeakLimit", "w468578": "closed_open_bounds",
        "w630051": "tendsto_val_iInf", "w235693": "iInf_left_sequence",
        "w919496": "ValuedLattice", "w472769": "val_mono", "w604758": "moment_le",
        "w650176": "jointMeasure_univ", "w280389": "exists_weak_limit", "w234376": "integral_le",
        "w023178": "IsFiltration", "w214935": "isFiltration_of_Ici", "w690707": "iInf_left_twice",
        "w702817": "tendsto_totalValue", "w287475": "integrable_quadratic",
        "v376620": "ofLaws", "w562734": "jointMeasure_unique",
        "w977183": "tendsto_integral_quadratic",
    }
    # Keep the original declaration names. Explicitly qualify the
    # archived joint estimate on the shared UniformTails predicate.
    text = original(directory, module, (8, 12), (14, 167))
    text = re.sub(r"\b\w+\b", lambda m: names.get(m[0], m[0]), text)
    text = text.replace("w307669 𝒰", "UniformTails 𝒰")
    text = text.replace("hx.w551955", "w307669.w551955 hx")
    before, after = text.split("theorem w415851", 1)
    after = after.replace("w317132 U", "IsLimit U").replace(".w615437", ".tails")
    after = after.replace("hx.tails.w551955", "w307669.w551955 hx.tails")
    # Switching to the shared predicate leaves two definitionally equal step functions.
    after = after.replace("hx.step, hy.step]]", "hx.step, hy.step]; rfl]")
    return "\n".join([
        "open RationalAbcReading.LocalGeometry.LinearSystems",
        "open FiltrationLimits LatticeFiltration",
        before,
        """example (x : ∀ i, LatticeFiltration (L i)) (z : LatticeFiltration N) :
    w317132 U x z ↔ IsLimit U x z :=
  ⟨fun h => ⟨h.w615437, h.step⟩, fun h => ⟨h.tails, h.step⟩⟩""",
        "theorem w415851" + after, "end",
        CHECK_PAIRS.replace("PAIRS", ",\n    ".join(pairs)),
    ])


SUITES = {"abc-joint-limits": comparisons}
