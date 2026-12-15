/- Reading edition
Combines place restriction formulas, finite fiber sums and the logarithmic product formula
to establish the base change step for tangent height estimates.
-/

import P.Arithmetic.P.PlaceCostMinorFrameworkPart2

noncomputable section
namespace ArithmeticCore.UniformExplicitBoundsForm
open NumberField Module

namespace TangentBoundBaseChange

theorem sum_over_fibers_eq_finsum {A B : Type} (below : B → A) (t : A → Finset B) (ht : ∀ a W, W ∈ t a ↔ below W = a)
    (g : B → ℝ) (hg : (Function.support g).Finite) :
    ∃ S : Finset A, (∀ a ∉ S, ∑ W ∈ t a, g W = 0) ∧ ∑ a ∈ S, ∑ W ∈ t a, g W = ∑ᶠ W, g W := by
  classical
  refine ⟨hg.toFinset.image below, fun a ha => Finset.sum_eq_zero fun W hW => ?_, ?_⟩
  · by_contra hNonzero
    exact ha (Finset.mem_image.2 ⟨W, hg.mem_toFinset.2 hNonzero, (ht a W).1 hW⟩)
  · rw [finsum_eq_sum_of_support_subset g (s := hg.toFinset) (by simp),
      ← Finset.sum_fiberwise_of_maps_to (fun W hW => Finset.mem_image_of_mem below hW)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_filter_of_ne (p := (· ∈ hg.toFinset)) fun W _ hNonzero => hg.mem_toFinset.2 hNonzero]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext W
    simp [ht, and_comm]

theorem finite_support_log_finitePlace2 {L : Type} [Field L] [NumberField L] {M : L} (hM : M ≠ 0) :
    (Function.support fun W : FinitePlace L => Real.log (W M)).Finite := by
  refine (FinitePlace.hasFiniteMulSupport hM).subset fun W hW => ?_
  intro h
  exact hW (by simp only [h, Real.log_one])

end TangentBoundBaseChange

open TangentBoundBaseChange in
theorem tangent_bound_base_change_holds : TangentBoundBaseChange := by
  intro hMain hLP _ k L σ ι _ _ _ _ _ _ _ x V M β β' G hM hβ hC hG
  classical
  obtain ⟨⟨below, m, hm, hmBound⟩, hinf⟩ := hMain k L (algebraMap k L)
  choose t ht hIndexWeightEq using hmBound
  have hFinrankKPos : (0 : ℝ) < finrank ℚ k := Nat.cast_pos.2 Module.finrank_pos
  have hFinrankLPos : (0 : ℝ) < finrank ℚ L := Nat.cast_pos.2 Module.finrank_pos
  have hMFinite := finite_support_log_finitePlace2 hM
  obtain ⟨S, hS0, hSProp⟩ := sum_over_fibers_eq_finsum below t ht (fun W => β W + Real.log (W M)) ((hβ.union hMFinite).subset
    (Function.support_add _ _))
  refine ⟨S, fun w => finrank ℚ k / finrank ℚ L * ∑ W ∈ t w, (β W + Real.log (W M)),
    fun w => finrank ℚ k / (finrank ℚ L * w.mult) * ∑ W : InfinitePlace L,
      if W.comap (algebraMap k L) = w then (W.mult : ℝ) * (β' W + Real.log (W M)) else 0,
    fun w hw => by simp only [hS0 w hw, mul_zero], ?_, fun C hCMem => ⟨fun w hwMem => ?_, fun w hw => ?_⟩⟩
  · have hMultEq : ∀ w : InfinitePlace k, (w.mult : ℝ) * (finrank ℚ k / (finrank ℚ L * w.mult)) =
        finrank ℚ k / finrank ℚ L := fun w => by
      field_simp [(Nat.cast_pos.2 w.mult_pos : (0 : ℝ) < w.mult).ne']
    have hSumEq : ∑ w : InfinitePlace k, (w.mult : ℝ) * (finrank ℚ k / (finrank ℚ L * w.mult) *
        ∑ W : InfinitePlace L, if W.comap (algebraMap k L) = w then (W.mult : ℝ) * (β' W + Real.log (W M)) else 0) =
        finrank ℚ k / finrank ℚ L * ∑ W : InfinitePlace L, (W.mult : ℝ) * (β' W + Real.log (W M)) := by
      simp_rw [← mul_assoc, hMultEq, ← Finset.mul_sum]
      rw [Finset.sum_comm]
      simp [Finset.sum_ite_eq]
    have hsplit : ∑ W : InfinitePlace L, (W.mult : ℝ) * (β' W + Real.log (W M)) =
        ∑ W : InfinitePlace L, (W.mult : ℝ) * β' W + ∑ W : InfinitePlace L, (W.mult : ℝ) * Real.log (W M) := by
      simp only [mul_add, Finset.sum_add_distrib]
    have h0 := hLP L M hM
    rw [hSumEq, ← Finset.mul_sum, hSProp, finsum_add_distrib hβ hMFinite, hsplit]
    calc (finrank ℚ k : ℝ) * G = finrank ℚ k / finrank ℚ L * (finrank ℚ L * G) := by field_simp
      _ ≤ finrank ℚ k / finrank ℚ L * (∑ᶠ W, β W + ∑ W : InfinitePlace L, (W.mult : ℝ) * β' W) :=
        mul_le_mul_of_nonneg_left hG (by positivity)
      _ = _ := by linear_combination (-((finrank ℚ k : ℝ) / finrank ℚ L)) * h0
  · have hwc : 0 < w C.det := FinitePlace.pos_iff.2 hCMem
    have hloc : ∀ W ∈ t w, β W + Real.log (W M) ≤ -((m W : ℝ) * Real.log (w C.det)) := by
      intro W hW
      have hbw := (ht w W).1 hW
      have hU : NestedPowerBound (algebraMap k L) W w := ⟨m W, (hm W).1, fun z => hbw ▸ (hm W).2 z⟩
      have h1 := (hC C hCMem).1 w W hU hwMem
      rw [map_mul, (hm W).2, hbw, Real.log_mul (pow_pos hwc _).ne' (FinitePlace.pos_iff.2 hM).ne',
        Real.log_pow] at h1
      linarith
    have hsum : ∑ W ∈ t w, (β W + Real.log (W M)) ≤ -((∑ W ∈ t w, (m W : ℝ)) * Real.log (w C.det)) := by
      rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum hloc
    have hd : (finrank ℚ k : ℝ) * ∑ W ∈ t w, (m W : ℝ) = finrank ℚ L := by exact_mod_cast hIndexWeightEq w
    calc _ ≤ (finrank ℚ k : ℝ) / finrank ℚ L * -((∑ W ∈ t w, (m W : ℝ)) * Real.log (w C.det)) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = _ := by
          rw [div_mul_eq_mul_div, mul_neg, ← mul_assoc, hd, neg_div, mul_div_cancel_left₀ _ hFinrankLPos.ne']
  · have hwc : 0 < w C.det := InfinitePlace.pos_iff.2 hCMem
    have hloc : ∀ W : InfinitePlace L, (if W.comap (algebraMap k L) = w then (W.mult : ℝ) * (β' W + Real.log (W M))
        else 0) ≤ -Real.log (w C.det) * (if W.comap (algebraMap k L) = w then (W.mult : ℝ) else 0) := by
      intro W
      split_ifs with hW
      · have hap : ∀ z, W (algebraMap k L z) = w z := fun z => by rw [← InfinitePlace.comap_apply, hW]
        have h1 := (hC C hCMem).2 W fun a l => by rw [hap]; exact hw a l
        rw [map_mul, hap, Real.log_mul hwc.ne' (InfinitePlace.pos_iff.2 hM).ne'] at h1
        have hMultPos : (0 : ℝ) < W.mult := Nat.cast_pos.2 W.mult_pos
        nlinarith
      · simp
    have hd : (finrank ℚ k : ℝ) * ∑ W : InfinitePlace L,
        (if W.comap (algebraMap k L) = w then (W.mult : ℝ) else 0) = finrank ℚ L * w.mult := by
      simpa [Finset.sum_ite_eq'] using hinf fun w' => if w' = w then (1 : ℝ) else 0
    have hw0 : (0 : ℝ) < finrank ℚ L * w.mult := mul_pos hFinrankLPos (Nat.cast_pos.2 w.mult_pos)
    calc _ ≤ (finrank ℚ k : ℝ) / (finrank ℚ L * w.mult) * ∑ W : InfinitePlace L,
          -Real.log (w C.det) * (if W.comap (algebraMap k L) = w then (W.mult : ℝ) else 0) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun W _ => hloc W) (by positivity)
      _ = _ := by
          rw [← Finset.mul_sum, div_mul_eq_mul_div, mul_left_comm, hd, mul_div_cancel_right₀ _ hw0.ne']

end ArithmeticCore.UniformExplicitBoundsForm
