/- Reading edition
Combines concentration outside four exceptional points with exclusions of collinear
triples and cospherical quadruples to bound the set size by N + 7.
-/

module

public import P.Consequences.R.RationalDistanceLineOrCircleReduction

@[expose] public section

namespace ArithmeticResults.HyperellipticHeights

open ArithmeticResults.ConjugateSquareBounds

variable {S T : Set (EuclideanSpace ℝ (Fin 2))}

private lemma exists_subset_encard_succ {k : ℕ∞} (hTS : T ⊆ S) (h : k < T.encard) :
    ∃ U ⊆ S, U ⊆ T ∧ U.encard = k + 1 := by
  obtain ⟨U, hUT, hU⟩ := Set.exists_subset_encard_eq (Order.add_one_le_of_lt h)
  exact ⟨U, hUT.trans hTS, hUT, hU⟩

private lemma collinear_encard_le_two (hTS : T ⊆ S)
    (hNoThreeCollinear : ∀ U ⊆ S, U.encard = 3 → ¬ Collinear ℝ U) (hT : Collinear ℝ T) : T.encard ≤ 2 := by
  by_contra! h
  obtain ⟨U, hUS, hUT, hU⟩ := exists_subset_encard_succ hTS h
  exact hNoThreeCollinear U hUS hU (hT.subset hUT)

private lemma cospherical_encard_le_three (hTS : T ⊆ S)
    (hNoFourCospherical : ∀ U ⊆ S, U.encard = 4 → ¬ EuclideanGeometry.Cospherical U)
    (hT : EuclideanGeometry.Cospherical T) : T.encard ≤ 3 := by
  by_contra! h
  obtain ⟨U, hUS, hUT, hU⟩ := exists_subset_encard_succ hTS h
  exact hNoFourCospherical U hUS hU (hT.subset hUT)

theorem general_position_of_concentration : BoundTransferWithSevenExtraPoints := by
  intro N hN S hS hNoThreeCollinear hNoFourCospherical
  rcases le_or_gt S.encard N with h | h
  · exact h.trans (by exact_mod_cast Nat.le_add_right N 7)
  obtain ⟨T, hTS, hdiff, hT⟩ := hN S hS h
  have hTCard : T.encard ≤ 3 := hT.elim
    (fun hc ↦ (collinear_encard_le_two hTS hNoThreeCollinear hc).trans (by norm_num))
    (cospherical_encard_le_three hTS hNoFourCospherical)
  calc S.encard = (S \ T).encard + T.encard := (Set.encard_sdiff_add_encard_of_subset hTS).symm
    _ ≤ 4 + 3 := add_le_add hdiff hTCard
    _ = (7 : ℕ) := by norm_num
    _ ≤ (N + 7 : ℕ) := by exact_mod_cast Nat.le_add_left 7 N

end ArithmeticResults.HyperellipticHeights
