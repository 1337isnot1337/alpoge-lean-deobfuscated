/- Reading edition
Shows the line grading and pairing are linear under scaling coordinates by a constant.
Transfers small-difference conditions to scaled weights and assembles a spread statement
with nonarchimedean sum bounds.
-/

import P.SurfaceInequalities.F.FrameReductionStatements
import P.SurfaceInequalities.P.PlaceComparisonAndBudgetLemmas

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.TangentFrame

open Module ValuedFunctionFields NumberField Coordinates4 Polynomial Val
open scoped NNReal Classical

namespace GrowthParametersReduction

theorem abs_sum_le_of_forall_le5 (v : AbsoluteValue Qbar ℝ) (hWitness : IsNonarchimedean v) {ι : Type} (s : Finset ι) (f : ι → Qbar)
    {t : ℝ} (ht : 0 ≤ t) (h : ∀ i ∈ s, v (f i) ≤ t) : v (∑ i ∈ s, f i) ≤ t := by
  induction s using Finset.induction_on with
  | empty => simpa using ht
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hWitness _ _).trans (max_le (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem slope_smul {s : ℕ} (b u : Fin s → Qbar) (c : Qbar) (π : Fin s × Fin s) :
    dividedDifference4 b (fun i => c * u i) π = c * dividedDifference4 b u π := by
  unfold dividedDifference4; ring

theorem pair_mul_right {K : Type} [Field K] [Algebra Qbar K] (X : Frame Qbar K) {s : ℕ} (b u : Fin s → Qbar) (c : Qbar)
    (η : K) : pair2 X b (fun i => c * u i) η = c * pair2 X b u η := by
  unfold pair2; rw [Finset.mul_sum]; congr 1; funext i; ring

theorem scaled_slope_sub_lt_one_of_equal_dist {s : ℕ} (v : AbsoluteValue Qbar ℝ) (b : Fin s → Qbar) (hb : Function.Injective b) (w : Fin s → Qbar)
    (p : Qbar) (hr : ∀ i j l, j ≠ i → l ≠ i → v (b i - b j) = v (b i - b l) →
      v (p * (dividedDifference4 b w (i, j) - dividedDifference4 b w (i, l))) < 1) :
    ∀ i j l, v (b i - b j) = v (b i - b l) →
      v (dividedDifference4 b (fun t => p * w t) (i, j) - dividedDifference4 b (fun t => p * w t) (i, l)) < 1 := by
  intro i j l h
  rw [slope_smul, slope_smul, ← mul_sub]
  by_cases hj : j = i
  · have hl : l = i := by
      by_contra hl
      have h0 : v (b i - b l) = 0 := by rw [← h, hj, sub_self, map_zero]
      exact hl (hb (sub_eq_zero.1 (v.eq_zero.1 h0))).symm
    rw [hj, hl, sub_self, mul_zero, map_zero]; exact one_pos
  · by_cases hl : l = i
    · have h0 : v (b i - b j) = 0 := by rw [h, hl, sub_self, map_zero]
      exact absurd (hb (sub_eq_zero.1 (v.eq_zero.1 h0))).symm hj
    · exact hr i j l hj hl h

end GrowthParametersReduction

theorem spread_assembly_holds : GrowthParametersReduction := by
  intro V hPL hAction hCMul hCF F K _ _ _ _ _ _ n C P X s r N g ν n₀ n₁ b u auxMap3 G q v β l hP hM hn₀ hn₁ hA hWitness hq hlq hGBound hG
  have hvEq : ∀ x, v x = (β x : ℝ) := fun x => congrFun hWitness x
  have hna : IsNonarchimedean v := hA.1
  have hUpNeZero : up q ≠ 0 := (_root_.map_ne_zero _).2 hq
  have hBetaLt : β (up q) < 1 := by
    have := (hA.apply_up_lt_one_iff q).2 hlq
    rw [hvEq] at this; exact_mod_cast this
  have hp0 : ((P.p l : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.2 (P.prime l).ne_zero
  have hPiNeZero : P.π l ≠ 0 := fun h => by
    have := P.place_uniformizer_pos l; rw [h, map_zero] at this; exact lt_irrefl _ this
  have hB : 0 < v (up (P.π l / P.p l)) := v.pos ((_root_.map_ne_zero _).2 (div_ne_zero hPiNeZero hp0))
  have hvp : 0 < v (up ((P.p l : ℕ) : F)) := v.pos ((_root_.map_ne_zero _).2 hp0)
  have hMFin := hM.fin v hna (P.p l) (P.prime l) (hA.natCast_lt_one_of_place_lt_one (P.lt l))
  have hPLResult := (hPL v s r b u).2.2 hna (P.p l) (P.prime l).ne_zero hMFin
  have hsub : ∀ φ ∈ quadraticMultiplierSet v X n₀ n₁ G (up q) ν,
      φ ∈ X.R 2 0 ∧ ∀ i, {ρ | 0 < ρ ∧ 1 ≤ auxiliaryImage (valuationReal β) X b 2 φ (b i) ρ}.Finite := by
    intro φ hφ
    exact hCMul K X s b hP.branch β g ν n₀ n₁ G (up q) hn₀ hn₁ hBetaLt hG φ (by rw [← hWitness]; exact hφ)
  refine ⟨hUpNeZero, fun w hw => ?_, fun η' hEta a => ?_⟩
  · rw [hWitness]; exact hG.controlled_approx_of_same_point w hw
  · rw [Real.exp_log hB]
    have hSubMem := (hsub _ hEta).1
    obtain ⟨m, c, q', hq', rfl⟩ := hCF F K n C X g ν n₀ n₁ G q v l hP.rat hA hGBound η' hEta
    obtain ⟨ξ, hξ⟩ := (V.quartic Qbar K X s b hP.branch).1 (u a)
    rw [← hξ _ hSubMem, map_sum]
    refine GrowthParametersReduction.abs_sum_le_of_forall_le5 v hna _ _ hB.le (fun i _ => ?_)
    obtain ⟨hMem, hgs⟩ := hsub _ (hq' i).1.1
    rw [map_smul, smul_eq_mul, map_mul, hξ _ hMem]
    obtain ⟨d, hd⟩ := hAction F K n C X s N b (u a) hP (fun γ i j h => hM.hEquivariant γ i j h a) (q' i) hMem (hq' i).1.2
    have hlt := V.edgeStep Qbar K X s b hP.branch β (q' i) hMem (fun t => ((P.p l : ℕ) : Qbar) * u a t) hgs
      (fun π => by
        rw [GrowthParametersReduction.slope_smul]
        have := hPLResult.2 a π
        rw [hvEq] at this; exact_mod_cast this)
      (fun i' j l' h => by
        have := GrowthParametersReduction.scaled_slope_sub_lt_one_of_equal_dist v b hP.points.inj (u a) _ (hMFin.ratio a) i' j l'
          (by rw [hvEq, hvEq]; exact_mod_cast h)
        rw [hvEq] at this; exact_mod_cast this)
    rw [GrowthParametersReduction.pair_mul_right, ← hd] at hlt
    have hv' : v (((P.p l : ℕ) : Qbar) * up d) < 1 := by rw [hvEq]; exact_mod_cast hlt
    have e1 : ((P.p l : ℕ) : Qbar) * up d = up (((P.p l : ℕ) : F) * d) := by
      unfold up; rw [map_mul, map_natCast]
    have hValLe : v (up d) ≤ v (up (P.π l / P.p l)) := by
      have e2 : v (up (P.π l / P.p l)) = v (up (P.π l)) / v (up ((P.p l : ℕ) : F)) := by
        unfold up; rw [map_div₀, map_div₀]
      rw [e2, le_div_iff₀ hvp, mul_comm]
      calc v (up ((P.p l : ℕ) : F)) * v (up d) = v (up (((P.p l : ℕ) : F) * d)) := by
            unfold up; rw [map_mul, map_mul]
        _ ≤ v (up (P.π l)) := (hA.apply_up_le_iff _ _).2 (P.top l _ ((hA.apply_up_lt_one_iff _).1 (by rw [← e1]; exact hv')))
    rw [← hd]
    calc v (c i) * v (up d) ≤ 1 * v (up (P.π l / P.p l)) := mul_le_mul (hq' i).2 hValLe (v.nonneg _) zero_le_one
      _ = _ := one_mul _

end ArithmeticCore.BogomolovMiyaokaYauTheory.TangentFrame
