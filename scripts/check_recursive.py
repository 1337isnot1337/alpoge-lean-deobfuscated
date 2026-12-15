"""Compare the recursive Witt-grid argument with project 11."""

import re

from check_abc import CHECK_PAIRS, ROOT, checked_pairs, original


BASE = ("Q.M94296", "Q.M32042", "Q.M18194", "Q.M28478")


def shift_data(directory):
    """Compare all record fields before sharing nominal types in subsequent proofs."""
    body = original(directory, "Q.M32042", (6, 114))
    renames = {
        "w560912": "Filtration", "w633124": "ShiftLaws", "w030100": "weight_pos",
        "w165958": "rank_injective", "v052606": "FrameBounds", "w821299": "UpperWeight",
        "w423888": "LowerOrder", "V": "Digit", "w765952": "cost", "w587820": "slotCost",
        "w579066": "firstDigitCost", "w961203": "higherSlotCost", "ev": "evaluateDigits",
        "v089970": "applyFrame", "w317477": "digitVariables", "w667821": "unitSubstitution",
    }
    for start, end, path in ((17, 20, "Weights/Filtration"), (72, 82, "RecursiveGrid/ShiftData"),
                             (91, 97, "RecursiveGrid/ShiftData")):
        record = original(directory, "Q.M32042", (start, end)).strip()
        expected = re.sub(r"\b\w+\b", lambda m: renames.get(m[0], m[0]), record)
        text = (ROOT / "RationalAbc" / (path + ".lean")).read_text(encoding="utf-8")
        if text.count(expected) != 1:
            raise ValueError(f"Q.M32042:{start} record differs in {path}")
    # Filtration is used in definitions that return records. The other
    # records can be replayed independently until ShiftLaws enters a type.
    body = body.replace(original(directory, "Q.M32042", (17, 20)).strip(),
                        "abbrev w560912 (S : Type*) [CommRing S] := RationalAbcReading.WeightedCount.Support.Filtration S")
    return body


def shift_comparisons(directory, suite, modules, imports=()):
    def source(module):
        return original(directory, module)

    pairs = checked_pairs(source, suite + ".tsv", modules)
    parts = []
    for module in (*imports, *modules):
        if module == "Q.M32042":
            body = shift_data(directory)
            if module in imports:
                # Check the field list above before using its readable name.
                record = original(directory, "Q.M32042", (91, 97)).strip()
                body = body.replace(record, "abbrev w633124 (w rk : σ → ℕ) "
                                    "(T : α → MvPolynomial σ k →ₐ[k] (MvPolynomial σ k)[X]) := "
                                    "RationalAbcReading.Preliminary.GridShift.ShiftLaws w rk T")
        else:
            body = re.sub(r"^(?:module|public import [\w.]+|@\[expose\] public section)\n", "", source(module), flags=re.M)
        if module == "Q.M56470":
            body = body.replace("theorem w920414", "set_option maxHeartbeats 800000 in\ntheorem w920414")
        if "Q.M32042" in imports:
            body = body.replace("w030100", "weight_pos").replace("w165958", "rank_injective")
        parts.append(body)
    parts.append(CHECK_PAIRS.replace("PAIRS", ",\n    ".join(pairs)))
    return "\n".join(parts)


RESULTANT = ("Q.M28248", "Q.M11001", "Q.M07981", "Q.M36501", "Q.M54146", "Q.M77866")


WITT_SHIFT = ("Q.M97701", "Q.M19258", "Q.M56470", "Q.M90070", "Q.M63624")


def recursive_grid_comparisons(directory):
    """Compare P.M81580 against the exact recursive cutoff from P.M35199."""
    def source(module):
        return original(directory, module)

    pairs = checked_pairs(source, "abc-recursive-grid.tsv", ("P.M81580",))
    # Reuse the comparison vocabulary of the full-grid predicates. Keep the
    # source namespace and six theorem names, including the three private lemmas.
    vocabulary = {
        "v129527": "WittCoordinatePolynomial", "w300491": "WittFamily",
        "w080701.w702044": "PrimeFieldClosure", "w084218": "translatedWeightAbove",
        "w664217": "integerWittPoint", "w502878": "indicatorWeight", "w271546": "weightAtMost",
        "w230301": "mem_weightAbove_iff", "w946431": "indexWeight_mono",
        "w958461": "translatedWeightAbove_eq", "w049429": "truncate_integerWittPoint_eq",
        "w633124": "ShiftLaws", "w821299": "UpperWeight", "w279396": "Triangular",
        "w469112": "CommutesWithShift", "w423888": "LowerOrder", "v873494": "of_dvd",
        "w023605": "supported_of_dvd", "w613539": "choose_relatively_prime",
        "w030100": "weight_pos", "w165958": "rank_injective", "v058612": "cancel_left",
        "w162881": "mem_translatedWeightAbove_iff_vanish", "D": "wittDerivative",
        "w606670": "mem_weightAtMost_iff", "w780248": "derivative_weightAtMost",
        "w073840": "indexWeight_nonneg", "w080979": "derivative_vanishingAt",
        "v957260": "indexWeight", "w600693.w288347": "grid_substitution_weight (Ξ := Ξ)",
        "w600693.w314584": "grid_substitution_vanishing (Ξ := Ξ)",
        "w600693.w079847": "grid_substitution_eval (Ξ := Ξ)",
    }
    pattern = r"\b(?:" + "|".join(map(re.escape, vocabulary)) + r")\b"
    # The zero criterion is split between the witness and the existing
    # interpolation proof. Apply those two pieces at the archived header,
    # then replay all the remaining proofs, including the final grid extension.
    zero = original(directory, "P.M81580", (84, 88))
    if not zero.rstrip().endswith(" := by"):
        raise ValueError("Unexpected P.M81580 zero criterion")
    body = "\n".join([
        "noncomputable section",
        "open MvPolynomial RationalAbcReading.WeightedCount.Support",
        "open RationalAbcReading.Auxiliary RationalAbcReading.Certificates",
        "open RationalAbcReading.WeightedPoint RationalAbcReading.LocalEstimate",
        "open RationalAbcReading.Membership RationalAbcReading.Elimination",
        "open RationalAbcReading.Preliminary",
        original(directory, "P.M35199", (5, 5), (9, 13), (46, 46)),
        original(directory, "P.M87160", (6, 6), (11, 25), (140, 140)),
        original(directory, "P.M81580", (10, 10), (13, 35)),
        "open RationalAbcReading.Preliminary.GridShift",
        original(directory, "P.M81580", (37, 82)).replace(" := split w ", " := split_large_powers w ")
            .replace("elim hT.", "eliminate_top_rank hT."),
        zero + """  have same (l m : ℕ) : w439130.w949381.w714063 l m = gridRecurrence l m := by
    induction l generalizing m with
    | zero => rfl
    | succ l ih => rw [w439130.w949381.w714063, gridRecurrence, ih]
  have bound : w439130.w949381.w424983 d n M = recursiveGridBound d n M := same (n * d) M
  rw [bound] at hp hω
  exact RecursiveGrid.zero_of_grid RecursiveGrid.elimination_witness d n M p hp K N θ Q hθ hN hQ hω""",
        original(directory, "P.M81580", (111, 126)),
        CHECK_PAIRS.replace("PAIRS", ",\n    ".join(pairs)),
    ])
    return re.sub(pattern, lambda m: vocabulary[m[0]], body)


def grid_rounding_comparisons(directory):
    """Use the original existential degree proof alongside the explicit recursive cutoff."""
    def source(module):
        return original(directory, module)

    pairs = checked_pairs(source, "abc-grid-rounding.tsv", ("Q.M62093", "P.M19792"))
    vocabulary = {
        "V": "GridShift.Digit", "w821299": "GridShift.UpperWeight", "w765952": "GridShift.cost",
        "w548559.V": "GridShift.Digit", "w548559.w765952": "GridShift.cost",
        "w548559.w821299": "GridShift.UpperWeight", "w548559.w423888": "GridShift.LowerOrder",
        "w548559.w184331": "GridShift.rank", "w548559.trans": "GridShift.trans",
        "w548559.w220534": "mapCoefficients", "w548559.w317477": "GridShift.digitVariables",
        "w548559.ev": "GridShift.evaluateDigits", "w548559.w137133": "GridShift.exists_uniform_witness_degree",
        "w548559.w330366": "GridShift.witt_shift_laws", "w548559.w965998": "GridShift.trans_triangular",
        "w548559.w986792": "GridShift.trans_commutes", "w548559.w976085": "GridShift.constantCoeff_trans",
        "v973332": "WittCoordIdx", "w502878": "indicatorWeight", "v174850": "WittMultiIndex",
        "v957260": "indexWeight", "w965482": "scaled_weight_eq", "w544844": "digitWeight",
        "v129527": "WittCoordinatePolynomial", "w271546": "weightAtMost", "w606670": "mem_weightAtMost_iff",
        "w518310": "weightAbove", "w230301": "mem_weightAbove_iff", "w300491.map": "mapFamily",
        "w300491.v984210": "mapFamily_add", "w300491": "WittFamily", "v159054": "translateWitt",
        "ev": "evalWitt", "w968919": "map_evalWitt", "w480998": "evalWitt_congr",
        "w317477": "wittVariables", "w084218": "translatedWeightAbove", "w664217": "integerWittPoint",
        "w657135": "integerWittPoint_coeff_zero", "mem_vars": "mem_vars_iff_mem_support",
    }
    pattern = r"\b(?:" + "|".join(map(re.escape, vocabulary)) + r")\b"
    body = "\n".join([
        "open RationalAbcReading.WeightedCount.Support RationalAbcReading.Auxiliary",
        "open RationalAbcReading.WeightedPoint RationalAbcReading.LocalEstimate",
        "open RationalAbcReading.Membership RationalAbcReading.Preliminary",
        original(directory, "Q.M62093", (10, 41)),
        original(directory, "P.M19792", (7, 133)),
        CHECK_PAIRS.replace("PAIRS", ",\n    ".join(pairs)),
    ])
    return re.sub(pattern, lambda m: vocabulary[m[0]], body)


SUITES = {
    "abc-grid-rounding": grid_rounding_comparisons,
    "abc-recursive-grid": recursive_grid_comparisons,
    "abc-witt-shift": lambda directory: shift_comparisons(
        directory, "abc-witt-shift", WITT_SHIFT, ("Q.M94296", "Q.M32042", "Q.M18194", "Q.M31110")),
    "abc-shift-resultant": lambda directory: shift_comparisons(directory, "abc-shift-resultant", RESULTANT, BASE),
    "abc-shift-data": lambda directory: shift_comparisons(directory, "abc-shift-data", BASE),
}
