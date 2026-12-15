/- Reading edition
Combines a counting input, valued box estimates, a regularity hypothesis and two auxiliary
properties to obtain a further estimate. The argument works over curve function fields in
characteristic zero with weighted test functions.
-/

import P.SurfaceInequalities.R.ResidueValueAtPlace

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.CyclicGraphData

open Module ValuedFunctionFields IntermediateField HasDefinableGraph HasBoundedFibers Filter Coordinates4 Val
open scoped Classical NNReal

theorem valued_estimate_of_regular : WeightedNormUpperStep := by
  intro cl va hWitnessAux la re k K _ _ _ _ X s b hb β L w hw hf h1 φ hφ t ht hy
  have := IsCurveFunctionField.charZero3 (k := k) K
  have : Nonempty (Fin s) := ⟨⟨0, by have := hb.two; omega⟩⟩
  obtain ⟨-, -, -, fin, -⟩ := va.exists_order_set_card_eq_finrank k K X s b hb
  obtain ⟨-, -, r1, r2⟩ := re k K X s b hb w φ hφ
  refine Real.iSup_le (fun ⟨i, j⟩ => ?_) ht
  by_cases he : b j - b i = 0
  · simpa [auxiliaryImage, valuationReal, sub_eq_zero.mp he, hw.ne'] using ht
  simp only [auxiliaryImage, valuationReal]
  rw [β.map_sub_swap (b i) (b j)]
  generalize hE : b j - b i = e at he
  have hρ : (0 : ℝ) < β e := by exact_mod_cast (Valuation.pos_iff β).mpr he
  set P : ℝ := ∏ l, max (β e : ℝ) (β (b i - b l)) with hP
  have P0 : 0 < P := Finset.prod_pos fun _ _ => lt_max_of_lt_left hρ
  have hPowNonneg : 0 ≤ t * (P / β e) ^ w := by positivity
  rw [← inv_div, inv_pow, mul_inv_le_iff₀ (by positivity)]
  refine Real.iSup_le (fun n => ?_) hPowNonneg
  rw [one_div, Real.rpow_inv_le_iff_of_pos (le_trans (by positivity) ((va.poly k β _ _ hρ).coeff _ 0)) hPowNonneg
    (by positivity), ← Nat.cast_succ, Real.rpow_natCast]
  refine la k β L ((Finset.range (L + 1)).filter fun l => ¬b i + l * e ∈ Set.range b) _ _ e _ h1
    (fun l hl => by have := Finset.mem_range.mp (Finset.mem_filter.mp hl).1; omega) ?_ he fun l hl => ?_
  · have h2 := Finset.card_filter_add_card_filter_not (s := Finset.range (L + 1)) fun l : ℕ => b i + l * e ∈ Set.range b
    have h3 : ((Finset.range (L + 1)).filter fun l : ℕ => b i + l * e ∈ Set.range b).card ≤ (Finset.univ.image b).card :=
      Finset.card_le_card_of_injOn (fun l => b i + l * e) (fun l hl => by simpa using (Finset.mem_filter.mp hl).2)
        fun l _ l' _ h => by simpa [he] using h
    have h4 : (Finset.univ.image b).card ≤ s := Finset.card_image_le.trans (by simp)
    have h5 := (va.isolation k K X s b hb w φ hφ (n + 1)).2
    have hWeightLe : (s - 2) * w * (n + 1) ≤ s * w * indexWeight X := Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) n.2
    rw [Finset.card_range] at h2
    unfold IsEvaluationBound at hf
    omega
  obtain ⟨l1, hFilterSpec⟩ := Finset.mem_filter.mp hl
  rw [hWitnessAux k K X s b hb _ (fun y hy => by simpa using order_pow20 cl (r1 y hy) (n + 1)) _ hFilterSpec]
  refine (congrArg (valuationReal β) (finsum_mem_eq_finite_toFinset_sum _ (fin _))).trans_le ?_
  refine Finset.sum_induction _ (fun a => valuationReal β a ≤ _) (fun a a' h h' => (mollify_isNonarchimedean β a a').trans (max_le h h'))
    (by simpa [valuationReal] using pow_nonneg hPowNonneg _) fun y hy' => ?_
  have hx := HasWitness.eqOfLe cl ((fin _).mem_toFinset.mp hy')
  have h2 := hy y ⟨hx.1, hx.2 ▸ hFilterSpec, i, j, l, by have := Finset.mem_range.mp l1; omega, hE ▸ hx.2⟩
  obtain ⟨l₀, h3⟩ := exists_eq_ciInf_of_finite (f := fun l => valuationReal β (y.val X.x - b l))
  rw [← h3, hx.2] at h2
  rw [((HasWitness.mul cl ⟨(r2 y hx.1 (hx.2 ▸ hFilterSpec)).1, rfl⟩ ((hx.exists_conjugating cl b).pow cl w)).pow cl _).2]
  simp only [valuationReal, map_pow, map_mul, map_prod, NNReal.coe_pow, NNReal.coe_mul, NNReal.coe_prod] at h2 ⊢
  refine pow_le_pow_left₀ (by positivity) (le_trans ?_ (mul_le_mul_of_nonneg_right h2 (by positivity))) _
  rw [mul_assoc, ← mul_pow]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _) (by positivity)
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ l₀)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [le_div_iff₀' hρ, hP, ← Finset.mul_prod_erase _ _ (Finset.mem_univ l₀)]
  refine mul_le_mul (le_max_left _ _) (Finset.prod_le_prod₀ (fun _ _ => by positivity) fun m _ => ?_) (by positivity)
    (by positivity)
  rw [show b i + l * e - b m = l * e + (b i - b m) by ring]
  refine (mollify_isNonarchimedean β _ _).trans (max_le_max ?_ le_rfl)
  rw [map_mul]
  exact mul_le_of_le_one_left hρ.le ((mollify_isNonarchimedean β).apply_natCast_le_one (by simp) (by simp))

end ArithmeticCore.BogomolovMiyaokaYauTheory.CyclicGraphData
