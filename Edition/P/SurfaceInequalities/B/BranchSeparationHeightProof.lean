/- Reading edition
Bounds archimedean positive logarithms by the logarithmic height to show pairwise
distances of distinct branch points admit radii whose weighted log ratios are controlled
by height.
-/

import P.SurfaceInequalities.V.VolumeArgumentStepInterfaces

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.HodgeIndexProperty

open Module ValuedFunctionFields IntermediateField NumberField Coordinates4 TangentFrame Polynomial
open SmoothCurveData (embeddingMass IsBaseChange2 IsBoundedPlanePresentation coefficientHeightSum3)
open scoped Classical

namespace branch_separation_step_holds

lemma sum_infinite_pos_log_le_log_height2 {E : Type} [Field E] [NumberField E] (x : E) :
    ∑ v : InfinitePlace E, (v.mult : ℝ) * Real.posLog (v x) ≤ Height.logHeight₁ x := by
  rw [NumberField.logHeight₁_eq]
  have : 0 ≤ ∑ᶠ v : FinitePlace E, Real.posLog (v x) :=
    finsum_nonneg fun _ => Real.posLog_nonneg
  linarith

lemma prod_le_factor_of_le_one {ι : Type} [Fintype ι] (f : ι → ℝ) (h0 : ∀ i, 0 ≤ f i)
    (h1 : ∀ i, f i ≤ 1) (a : ι) : ∏ i, f i ≤ f a := by
  classical
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a)]
  exact mul_le_of_le_one_right (h0 a) (Finset.prod_le_one₀ (fun i _ => h0 i) fun i _ => h1 i)

lemma neg_log_min_one_eq_pos_log_inv {x : ℝ} (hx : 0 < x) : -Real.log (min 1 x) = Real.posLog x⁻¹ := by
  rw [Real.posLog_apply, Real.log_inv]
  rcases le_total 1 x with h | h
  · have := Real.log_nonneg h
    rw [min_eq_left h, Real.log_one, max_eq_left (by linarith)]
    simp
  · have := Real.log_nonpos hx.le h
    rw [min_eq_right h, max_eq_right (by linarith)]

lemma posLog_sum_le_two_height {E : Type} [Field E] [NumberField E] (c : E) :
    ∑ v : InfinitePlace E, (v.mult : ℝ) * (Real.posLog (v c) + Real.posLog (v c⁻¹)) ≤
      2 * Height.logHeight₁ c := by
  simp only [mul_add, Finset.sum_add_distrib]
  have h1 := sum_infinite_pos_log_le_log_height2 c
  have h2 := sum_infinite_pos_log_le_log_height2 c⁻¹
  rw [Height.logHeight₁_inv] at h2
  linarith

end branch_separation_step_holds

theorem branch_separation_step_holds : BranchSeparationStep := by
  intro hP N₀
  refine ⟨4 * N₀ ^ 2 + 1, ?_⟩
  intro E _ _ _ s hs b hb
  set H := ht fun i => up (b i) with hH
  have H0 : 0 ≤ H :=
    (hP.part.1 (Fin s) (Fin s) _ _ fun j => Or.inr (Or.inr ⟨j, rfl⟩)).1
  have hHeightBound : ∀ i : Fin s, Height.logHeight₁ (b i) ≤ finrank ℚ E * H :=
    fun i => hP.part.2 E (Fin s) b i
  have hc : ∀ p : Fin s × Fin s,
      Height.logHeight₁ (b p.1 - b p.2) ≤ finrank ℚ E * (Real.log 2 + 2 * H) := by
    intro p
    have h1 := Height.logHeight₁_sub_le (b p.1) (b p.2)
    rw [NumberField.totalWeight_eq_finrank] at h1
    have := hHeightBound p.1
    have := hHeightBound p.2
    nlinarith
  let d : InfinitePlace E → Fin s × Fin s → ℝ := fun v p => v (b p.1 - b p.2)
  have d0 : ∀ v p, 0 ≤ d v p := fun v p => show 0 ≤ v.1 _ from v.1.nonneg _
  have hDPos : ∀ v (p : Fin s × Fin s), p.2 ≠ p.1 → 0 < d v p := fun v p h =>
    InfinitePlace.pos_iff.2 (sub_ne_zero.2 fun e => h (hb e).symm)
  let f : InfinitePlace E → Fin s × Fin s → ℝ := fun v p =>
    if p.2 = p.1 then 1 else min 1 (d v p)
  have hFPos : ∀ v p, 0 < f v p := by
    intro v p
    simp only [f]
    split_ifs with h
    · exact one_pos
    · exact lt_min one_pos (hDPos v p h)
  have f1 : ∀ v p, f v p ≤ 1 := by
    intro v p
    simp only [f]
    split_ifs
    · exact le_rfl
    · exact min_le_left _ _
  have hNegLogEq : ∀ v p, -Real.log (f v p) = Real.posLog (v ((b p.1 - b p.2)⁻¹)) := by
    intro v p
    simp only [f]
    split_ifs with h
    · rw [h, sub_self, inv_zero, map_zero]
      simp
    · rw [map_inv₀]
      exact branch_separation_step_holds.neg_log_min_one_eq_pos_log_inv (hDPos v p h)
  let r : InfinitePlace E → ℝ := fun v => ∏ p, f v p
  let R : InfinitePlace E → ℝ := fun v => 1 + ∑ p, d v p
  have hRPos : ∀ v, 0 < r v := fun v => Finset.prod_pos fun p _ => hFPos v p
  have r1 : ∀ v, r v ≤ 1 := fun v =>
    Finset.prod_le_one₀ (fun p _ => (hFPos v p).le) fun p _ => f1 v p
  have hOneLeR : ∀ v, 1 ≤ R v := fun v =>
    le_add_of_nonneg_right (Finset.sum_nonneg fun p _ => d0 v p)
  refine ⟨r, R, fun v => ⟨(r1 v).trans (hOneLeR v), hRPos v, fun i j hij => ⟨?_, ?_⟩⟩, ?_⟩
  · calc r v ≤ f v (i, j) :=
          branch_separation_step_holds.prod_le_factor_of_le_one _ (fun p => (hFPos v p).le) (f1 v) (i, j)
      _ ≤ v (b i - b j) := by
          show (if j = i then (1 : ℝ) else min 1 (v (b i - b j))) ≤ _
          simp only [hij, ↓reduceIte]
          exact min_le_right _ _
  · exact (Finset.single_le_sum (fun p _ => d0 v p) (Finset.mem_univ (i, j))).trans
      (le_add_of_nonneg_left zero_le_one)
  · have key : ∀ v : InfinitePlace E, Real.log (R v / r v) ≤
        Real.log 2 + Real.log ((s : ℝ) * s) +
          ∑ p : Fin s × Fin s,
            (Real.posLog (v (b p.1 - b p.2)) + Real.posLog (v ((b p.1 - b p.2)⁻¹))) := by
      intro v
      have hR : Real.log (R v) ≤
          Real.log 2 + Real.log ((s : ℝ) * s) +
            ∑ p : Fin s × Fin s, Real.posLog (v (b p.1 - b p.2)) := by
        rw [← Real.posLog_eq_log (by rw [abs_of_nonneg (by linarith [hOneLeR v])]; exact hOneLeR v)]
        show Real.posLog (1 + ∑ p, d v p) ≤ _
        have h1 := Real.posLog_add (x := 1) (y := ∑ p, d v p)
        have h2 := Real.posLog_sum Finset.univ (d v)
        simp only [Real.posLog_one, add_zero, Finset.card_univ, Fintype.card_prod,
          Fintype.card_fin] at h1 h2
        push_cast at h2
        linarith
      have hr : Real.log (r v) = -∑ p : Fin s × Fin s, Real.posLog (v ((b p.1 - b p.2)⁻¹)) := by
        rw [Real.log_prod fun p _ => (hFPos v p).ne', ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [← hNegLogEq v p, neg_neg]
      rw [Real.log_div (by linarith [hOneLeR v]) (hRPos v).ne', hr, Finset.sum_add_distrib]
      linarith
    have hMultSum : ∑ v : InfinitePlace E, (v.mult : ℝ) = finrank ℚ E := by
      rw [← Nat.cast_sum, InfinitePlace.sum_mult_eq]
    set g : InfinitePlace E → Fin s × Fin s → ℝ := fun v p =>
      Real.posLog (v (b p.1 - b p.2)) + Real.posLog (v ((b p.1 - b p.2)⁻¹)) with hg
    set a0 : ℝ := Real.log 2 + Real.log ((s : ℝ) * s) with ha0
    have e1 : ∑ v : InfinitePlace E, (v.mult : ℝ) * (a0 + ∑ p, g v p) =
        finrank ℚ E * a0 + ∑ p, ∑ v : InfinitePlace E, (v.mult : ℝ) * g v p := by
      rw [Finset.sum_comm, ← hMultSum, Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v _ => by rw [mul_add, Finset.mul_sum]
    have e2 : ∑ p : Fin s × Fin s, ∑ v : InfinitePlace E, (v.mult : ℝ) * g v p ≤
        ∑ p : Fin s × Fin s, 2 * (finrank ℚ E * (Real.log 2 + 2 * H)) :=
      Finset.sum_le_sum fun p _ =>
        (branch_separation_step_holds.posLog_sum_le_two_height (b p.1 - b p.2)).trans (by linarith [hc p])
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      nsmul_eq_mul] at e2
    push_cast at e2
    have step : ∑ v : InfinitePlace E, (v.mult : ℝ) * Real.log (R v / r v) ≤
        ∑ v : InfinitePlace E, (v.mult : ℝ) * (a0 + ∑ p, g v p) :=
      Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (key v) (Nat.cast_nonneg _)
    have hs' : (s : ℝ) ≤ N₀ := by exact_mod_cast hs
    have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
    have hss : (s : ℝ) * s ≤ (N₀ : ℝ) ^ 2 := by nlinarith
    have hLogLe : Real.log ((s : ℝ) * s) ≤ (s : ℝ) * s := Real.log_le_self (by positivity)
    have hLog2Le : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (x := 2) (by norm_num)
      linarith
    have hLogTwoNonneg : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hRankNonneg : (0 : ℝ) ≤ finrank ℚ E := Nat.cast_nonneg _
    have hTotalBound : a0 + (s : ℝ) * s * (2 * (Real.log 2 + 2 * H)) ≤ (4 * N₀ ^ 2 + 1) * (H + 1) := by
      rw [ha0]
      have : (s : ℝ) * s * H ≤ (N₀ : ℝ) ^ 2 * H := mul_le_mul_of_nonneg_right hss H0
      have : (s : ℝ) * s * Real.log 2 ≤ (N₀ : ℝ) ^ 2 * 1 :=
        mul_le_mul hss hLog2Le hLogTwoNonneg (by positivity)
      nlinarith
    calc ∑ v, (v.mult : ℝ) * Real.log (R v / r v)
        ≤ finrank ℚ E * a0 + (s : ℝ) * s * (2 * (finrank ℚ E * (Real.log 2 + 2 * H))) := by
          linarith
      _ = finrank ℚ E * (a0 + (s : ℝ) * s * (2 * (Real.log 2 + 2 * H))) := by ring
      _ ≤ finrank ℚ E * ((4 * N₀ ^ 2 + 1) * (H + 1)) := mul_le_mul_of_nonneg_left hTotalBound hRankNonneg
      _ = _ := by ring

end ArithmeticCore.BogomolovMiyaokaYauTheory.HodgeIndexProperty
