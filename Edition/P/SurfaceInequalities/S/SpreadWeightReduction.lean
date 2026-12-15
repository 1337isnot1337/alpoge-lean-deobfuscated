/- Reading edition
Proves a reduction statement from box estimates and weight normalization by unpacking
frame, level and coefficient data and verifying the needed bounds.
-/

import P.SurfaceInequalities.P.PlaceComparisonAndBudgetLemmas

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.TangentFrame

open Module ValuedFunctionFields NumberField Coordinates4 Polynomial Val
open scoped NNReal Classical

theorem spread_weight_reduction : OpenGrowthReduction := by
  intro T hR hF hG hM F K _ _ _ _ _ _ n C X s N g ν b l W e v₀ t κ hP hg h2 hW hCond hl hc he hWitness ht hκ hParam hn
  obtain ⟨G, hGSpec, G2⟩ := hG F K n C X s N g ν b l W hP hg h2 hW hl hc
  have a₀ : IsCompatible6 v₀ l := ⟨hWitness, t, ht, hParam⟩
  obtain ⟨β₀, hβ₀⟩ := T.init3 Qbar v₀ (abs_nat_cast_le_one hWitness)
  have li := fun w hw => ((hF K X).1 g w hg h2 (hW w hw)).2
  have co : ∀ w ∈ W, ∀ (f f' : Fin (dim g w) → K) (δ δ' : ℝ), δ + δ' = t * κ → LocalCondition2 v₀ X b w f δ →
      LocalCondition2 v₀ X b w f' δ' → (∀ j, C.IsDefinedOver F (f j)) → (∀ j, C.IsDefinedOver F (f' j)) →
      ∃ c : Matrix (Fin (dim g w)) (Fin (dim g w)) F, (∀ i j, l (c i j) ≤ Real.exp κ) ∧
        ∀ i, f' i = ∑ j, up (c i j) • f j := by
    intro w hw f f' δ δ' hδ n1 hNorm r1 r2
    have : ∀ i, ∃ c : Fin (dim g w) → F, (∀ j, l (c j) ≤ Real.exp κ) ∧ f' i = ∑ j, up (c j) • f j := fun i => by
      obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun Qbar).1
        (show f' i ∈ Submodule.span Qbar (.range f) by rw [n1.1, ← hNorm.1]; exact Submodule.subset_span ⟨i, rfl⟩)
      choose c hc using (hR F K n C).2.1 _ f a (li w hw f n1.1) r1 (ha ▸ r2 i)
      refine ⟨c, fun j => ?_, by simp only [hc, ha]⟩
      have hLe59 := (le_ciSup (Finite.bddAbove_range fun j => v₀ (a j)) j).trans (n1.2 a).1
      have hEqZero7 := (hNorm.2 (Pi.single i 1)).2
      rw [show ∑ j, (Pi.single i 1 : _ → Qbar) j • f' j = f' i by simp [Pi.single_apply]] at hEqZero7
      rw [ha] at hLe59
      rw [← Real.rpow_le_rpow_iff (apply_nonneg _ _) (Real.exp_pos _).le ht, ← hParam, hc, ← Real.exp_mul, mul_comm, ← hδ,
        Real.exp_add]
      exact hLe59.trans (mul_le_mul_of_nonneg_left (hEqZero7.trans (mul_le_of_le_one_right (Real.exp_pos _).le
        (iSup_single_le_one v₀ i))) (Real.exp_pos _).le)
    choose c h1 h2 using this
    exact ⟨c, h1, h2⟩
  have hBaseVals : ∀ w ∈ W, LocalCondition2 v₀ X b w (G w) 0 := fun w hw => hβ₀ ▸ (G2 v₀ β₀ a₀ hβ₀).controlled_approx_of_same_point w hw
  have : ∀ w, ∃ c : Matrix (Fin (dim g w)) (Fin (dim g w)) F, (∀ i j, l (c i j) ≤ Real.exp κ) ∧
      (w ∈ W → ∀ i, G w i = ∑ j, up (c i j) • e w j) := fun w => by
    by_cases hw : w ∈ W
    · exact (co w hw _ _ _ 0 (add_zero _) (hn w hw) (hBaseVals w hw) (he w hw) (hGSpec w hw)).imp fun c h => ⟨h.1, fun _ => h.2⟩
    · exact ⟨0, fun i j => by simpa using (Real.exp_pos _).le, fun h => absurd h hw⟩
  choose c₀ h₀ h₁ using this
  refine ⟨c₀, h₀, fun c hc => ?_⟩
  have good : ∀ v β, IsCompatible6 v l → ⇑v = valuationReal β → Good β X b W (changeBasisFamily e c) ν := fun v β hWitness hβ => by
    refine hM K X s b hP.branch β W g ν G _ hCond (G2 v β hWitness hβ) fun w hw => ?_
    obtain ⟨c', hLe59, hEqZero7⟩ := co w hw _ _ 0 _ (zero_add _) (hBaseVals w hw) (hn w hw) (hGSpec w hw) (he w hw)
    refine ⟨fun i k => ∑ j, up ((c w i j - c₀ w i j) * c' j k), fun i k => β.map_sum_lt one_ne_zero fun j _ => ?_,
      fun i => ?_⟩
    · rw [← NNReal.coe_lt_one]
      change valuationReal β _ < 1
      rw [← hβ, hWitness.apply_up_lt_one_iff, map_mul]
      refine (mul_le_mul_of_nonneg_left (hLe59 j k) (apply_nonneg _ _)).trans_lt ?_
      rw [← lt_div_iff₀ (Real.exp_pos _), one_div, ← Real.exp_neg]
      exact hc w hw i j
    · simp only [Finset.sum_smul, map_mul, mul_smul]
      rw [Finset.sum_comm]
      simp only [← Finset.smul_sum, ← hEqZero7]
      rw [h₁ w hw i, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [← add_smul, ← map_add, add_sub_cancel]
  refine ⟨fun w hw h => ?_, good⟩
  obtain ⟨a, a0, a1⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h
  refine a0 (funext fun i => (map_eq_zero (algebraMap F Qbar)).1 (Fintype.linearIndependent_iff.1
    (li w hw _ ((good v₀ β₀ a₀ hβ₀).controlled_approx_of_same_point w hw).1) (fun i => up (a i)) ?_ i))
  simp only [Finset.smul_sum, smul_smul, ← map_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [← Finset.sum_smul, ← map_sum, show ∑ i, a i * c w i j = 0 from congrFun a1 j, map_zero, zero_smul]

end ArithmeticCore.BogomolovMiyaokaYauTheory.TangentFrame
