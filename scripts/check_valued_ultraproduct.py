"""Compare ultraproducts of valued spaces."""
import re

from check_abc import CHECK_PAIRS, checked_pairs, original


def comparisons(directory):
    module = "P.M64110"
    pairs = checked_pairs(lambda m: original(directory, m), "abc-valued-ultraproduct.tsv", (module,))
    # Compare the attributed simp lemma too. The declaration index skips attributes.
    reading = "RationalAbcReading.LocalGeometry.LinearSystems.ValuedSpace.Ultraproduct"
    pairs.append(f"(`w357961.w322504.v821677.w900735, `{reading}.lattice_cls)")
    names = {
        "v747052": "SubmoduleModel", "v361912": "stack", "tov747052": "toSubmoduleModel",
        "w553964": "subspaceLength", "w973788": "realUltralimit", "v296260": "totalValue",
        "w708050": "SystemUltraproduct", "w188710": "exists_strict_quotient",
        "tow924590": "toMeasuredSystem", "w816899": "piSub", "w326077": "piSub_bot",
        "w696044": "app_bot", "w922136": "app_top", "w302303": "piSub_top",
        "w383104": "mem_piSub", "w364654": "realUltralimit_eq", "w306537": "rel_ne_top",
        "w924590": "MeasuredSystem", "w961244": "StrictMeasuredSystem",
        "w789351": "piSub_bijective", "w591502": "piSub_inf", "w102243": "app_inf",
        "w543126": "piSub_sup", "w107827": "app_sup", "w466645": "piSub_map",
        "w169061": "mapComm", "v663963": "comap2", "w797968": "piSub_comap",
        "w884161": "comapComm", "w530411": "blockSum", "w747032": "prod_eq_inf_comap",
        "w817572": "piSub_pow", "w048967": "app_pow", "w414012": "totalValue_subspaces",
        "w165905": "val_cls",
    }
    text = original(directory, module, (10, 102))
    text = text.replace("w322504.{u}", "ValuedSpace.{u}")
    text = text.replace("w357961.v296260", "LinearSystems.totalValue")
    text = text.replace("w694147.v821677", "CompleteValuedLattice.Ultraproduct")
    text = re.sub(r"\b\w+\b", lambda m: names.get(m[0], m[0]), text)
    before, after = text.split("theorem w406600", 1)
    # Use the common record after proving both round trips. Keep calls
    # to archived lemmas explicit, since their receiver has changed.
    after = after.replace("v821677 𝒰", "ValuedSpace.Ultraproduct 𝒰")
    after = after.replace("U.w694423", "U.length_image")
    after = re.sub(r"\bU\.([wv]\d{6})", r"(\1 U)", after)
    # Supply the named implicit before the function becomes a partial application.
    after = after.replace("(v500975 U) (ι := ι)", "v500975 (ι := ι) U")
    after = after.replace(").w987675", ").cls_eq_of_eventuallyEq")
    after = after.replace(").w702817", ").tendsto_totalValue")
    return "\n".join([
        "open RationalAbcReading.LocalGeometry",
        "open LinearSystems", "open ValuedSpace", before,
        """section
variable {I : Type} {𝒰 : Ultrafilter I} {M : I → ValuedSpace.{u} R} {N : ValuedSpace.{u} R}

private def toReading (U : v821677 𝒰 M N) : ValuedSpace.Ultraproduct 𝒰 M N :=
  ⟨U.hom, U.surj, U.w694423, U.bdd⟩

private def toArchive (U : ValuedSpace.Ultraproduct 𝒰 M N) : v821677 𝒰 M N :=
  ⟨U.hom, U.surj, U.length_image, U.bdd⟩

example (U : v821677 𝒰 M N) : toArchive (toReading U) = U := rfl
example (U : ValuedSpace.Ultraproduct 𝒰 M N) : toReading (toArchive U) = U := rfl
end""",
        "theorem w406600" + after, "end",
        CHECK_PAIRS.replace("PAIRS", ",\n    ".join(pairs)),
    ])


SUITES = {"abc-valued-ultraproduct": comparisons}
