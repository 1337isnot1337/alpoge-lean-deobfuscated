/- Reading edition
Bound the increase in the log norm product when a finite place is inserted. Construct a frame
using the sum form at that place and estimate its proximity sum and product of place norms.
-/

module
public import P.Roth.C.CoordinateFormsLocalHeightIdentity

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2
open NumberField

variable {K : Type} [Field K] [NumberField K]

open Classical in
theorem log_places_term_insert_le (T : Finset (FinitePlace K)) (v : FinitePlace K) :
    Real.log (placesNormProduct (insert v T)) ≤
      Real.log (placesNormProduct T) + Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
  have hN : ∀ v' : FinitePlace K, (1 : ℝ) ≤ (Ideal.absNorm v'.maximalIdeal.asIdeal : ℝ) := fun v' =>
    Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr
      (Ideal.absNorm_eq_zero_iff.not.mpr v'.maximalIdeal.ne_bot))
  have hpos : 0 < placesNormProduct T := Finset.prod_pos fun v' _ => one_pos.trans_le (hN v')
  by_cases hWitness : v ∈ T
  · rw [Finset.insert_eq_of_mem hWitness]
    linarith [Real.log_nonneg (hN v)]
  · unfold placesNormProduct at hpos ⊢
    rw [Finset.prod_insert hWitness, Real.log_mul (one_pos.trans_le (hN v)).ne' hpos.ne']
    linarith

open Classical in
theorem places_term_insert_bound : finitePlaceSumFrameBound := by
  intro K _ _ m hm y hy hu T hT v
  have hm0 : 0 < m := by omega
  haveI : Nonempty (Fin m) := ⟨⟨0, hm0⟩⟩
  obtain ⟨l₀, hl₀⟩ : ∃ l, v (y l) = finiteNorm2 v y := exists_eq_ciSup_of_finite
  have hT' : ∀ v' : FinitePlace K, (∃ l l', v' (y l) ≠ v' (y l')) → v' ∈ insert v T :=
    fun v' h => Finset.mem_insert_of_mem (hT v' h)
  refine ⟨fun _ => (0 : Fin (m + 1)).succAbove,
    fun v' => (if v' = v then l₀.succ else 0 : Fin (m + 1)).succAbove,
    ⟨fun _ => coordinate_forms_omit_one_indep m 0,
      fun _ _ => coordinate_forms_omit_one_indep m _⟩, ?_, log_places_term_insert_le T v⟩
  have hinf : ∀ w : InfinitePlace K, ∑ i : Fin m,
      (w.mult : ℝ) * Real.log (infiniteNorm2 w y / w (sumAndCoordinateForms m ((0 : Fin (m + 1)).succAbove i) ⬝ᵥ y)) =
      ∑ j : Fin m, (w.mult : ℝ) * Real.log (infiniteNorm2 w y / w (y j)) := by
    intro w
    simp only [Fin.succAbove_zero_apply, coordinate_form_succ_dot_eq]
  have hfin : ∀ v' : FinitePlace K, ∑ i : Fin m, Real.log (finiteNorm2 v' y /
      v' (sumAndCoordinateForms m ((if v' = v then l₀.succ else 0 : Fin (m + 1)).succAbove i) ⬝ᵥ y)) =
      ∑ j : Fin m, Real.log (finiteNorm2 v' y / v' (y j)) +
        if v' = v then Real.log (finiteNorm2 v y / v (∑ l, y l)) else 0 := by
    intro v'
    have h := sum_succ_above_eq_sum_succ_add
      (fun r => Real.log (finiteNorm2 v' y / v' (sumAndCoordinateForms m r ⬝ᵥ y))) (if v' = v then l₀.succ else 0)
    rw [h]
    simp only [coordinate_form_succ_dot_eq, sum_form_dot_eq_sum]
    by_cases hWitness : v' = v
    · rw [if_pos hWitness, if_pos hWitness, hWitness, coordinate_form_succ_dot_eq, ← hl₀,
        div_self ((FinitePlace.pos_iff (w := v)).mpr (hy l₀)).ne', Real.log_one, sub_zero]
    · rw [if_neg hWitness, if_neg hWitness, sum_form_dot_eq_sum, sub_self]
  have key := sum_log_place_ratios_eq_log_height y hy (insert v T) hT' hm0
  unfold frameProximitySum absoluteLogProjectiveHeight
  simp only [hinf, hfin]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_insert_self v T), ← add_assoc, key]
  apply le_of_eq
  ring

end ArithmeticCore.Roth2.Subspace2
