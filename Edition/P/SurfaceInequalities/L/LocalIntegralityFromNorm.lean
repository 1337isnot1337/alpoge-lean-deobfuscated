/- Reading edition
Bounds Gauss norms of trace polynomials of powers when the weighted global norm is at most
1, and combines this with an integrality criterion to obtain local integrality at some
point.
-/

import P.AdditionalResults.D.DualInternalImportBarrel

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.Val

open Module ValuedFunctionFields IntermediateField Polynomial
open scoped NNReal Classical

namespace LocalIntegrality

theorem valuation_eq_one_of_mem_of_inv_mem11 {K : Type} [Field K] (V : ValuationSubring K) {y : K} (hy : y ≠ 0)
    (h1 : y ∈ V) (h2 : y⁻¹ ∈ V) : V.valuation y = 1 := by
  have a := (V.valuation_le_one_iff y).mpr h1
  have c := (V.valuation_le_one_iff y⁻¹).mpr h2
  rw [map_inv₀] at c
  have hValYNeZero : V.valuation y ≠ 0 := by simpa using hy
  exact le_antisymm a ((inv_le_one₀ (zero_lt_iff.mpr hValYNeZero)).mp c)

theorem trace_poly_gauss_bound_of_norm_le_one {k K : Type} [Field k] [Field K] [Algebra k K] (X : Frame k K) {s : ℕ}
    (b : Fin s → k) (hb : Function.Injective b) (β : Valuation k ℝ≥0) (w : ℕ) (φ : K)
    (hBudgetLe3 : maxPairwiseEqualityExponent (valuationReal β) X b w φ ≤ 1) (i j' : Fin s) (hj' : j' ≠ i) (j : Fin (indexWeight X)) :
    taylorGaussNorm (valuationReal β) (translateWitt X ((φ * exists_conjugating X b ^ w) ^ (j.1 + 1))) (b i) (β (b i - b j')) ≤
      ((∏ l ∈ Finset.univ.erase i, max (β (b i - b j')) (β (b i - b l)) : ℝ≥0) ^ (w * (j.1 + 1)) : ℝ≥0) := by
  set ρ : ℝ := (β (b i - b j') : ℝ) with hρ
  have hRhoPos : 0 < ρ := by
    rw [hρ, NNReal.coe_pos, pos_iff_ne_zero, Ne, Valuation.zero_iff, sub_eq_zero]
    exact fun h => hj' (hb h).symm
  set g := taylorGaussNorm (valuationReal β) (translateWitt X ((φ * exists_conjugating X b ^ w) ^ (j.1 + 1))) (b i) ρ with hg
  have hg0 : 0 ≤ g := Real.iSup_nonneg fun _ => mul_nonneg (NNReal.coe_nonneg _) (pow_nonneg hRhoPos.le _)
  set M : ℝ := ∏ l ∈ Finset.univ.erase i, max ρ (β (b i - b l)) with hM
  have hMPos : 0 < M := Finset.prod_pos fun l _ => lt_max_of_lt_left hRhoPos
  have hProdMaxEq : ∏ l, max ρ (valuationReal β (b i - b l)) = ρ * M := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [valuationReal, sub_self, map_zero, NNReal.coe_zero, max_eq_left hRhoPos.le, hM]
  have hgs : auxiliaryImage (valuationReal β) X b w φ (b i) ρ ≤ 1 := by
    refine le_trans ?_ hBudgetLe3
    exact le_ciSup (f := fun π : Fin s × Fin s => auxiliaryImage (valuationReal β) X b w φ (b π.1) (valuationReal β (b π.1 - b π.2)))
      (Set.finite_range _).bddAbove (i, j')
  have hsup : g ^ (1 / ((j.1 : ℝ) + 1)) ≤
      ⨆ i' : Fin (indexWeight X), taylorGaussNorm (valuationReal β) (translateWitt X ((φ * exists_conjugating X b ^ w) ^ (i'.1 + 1))) (b i) ρ ^ (1 / ((i'.1 : ℝ) + 1)) :=
    le_ciSup (f := fun i' : Fin (indexWeight X) =>
      taylorGaussNorm (valuationReal β) (translateWitt X ((φ * exists_conjugating X b ^ w) ^ (i'.1 + 1))) (b i) ρ ^ (1 / ((i'.1 : ℝ) + 1)))
      (Set.finite_range _).bddAbove j
  unfold auxiliaryImage at hgs
  rw [hProdMaxEq, div_mul_cancel_left₀ hRhoPos.ne'] at hgs
  have hgRpowLe : g ^ (1 / ((j.1 : ℝ) + 1)) ≤ M ^ w := by
    have h := le_trans (mul_le_mul_of_nonneg_right hsup (by positivity)) hgs
    rw [inv_pow, ← div_eq_mul_inv, div_le_one (by positivity)] at h
    exact h
  have hInvCastEq : ((j.1 + 1 : ℕ) : ℝ)⁻¹ = 1 / ((j.1 : ℝ) + 1) := by push_cast; rw [one_div]
  have key : g = (g ^ (1 / ((j.1 : ℝ) + 1))) ^ (j.1 + 1) := by
    rw [← hInvCastEq, Real.rpow_inv_natCast_pow hg0 (Nat.succ_ne_zero _)]
  rw [key]
  calc (g ^ (1 / ((j.1 : ℝ) + 1))) ^ (j.1 + 1) ≤ (M ^ w) ^ (j.1 + 1) :=
        pow_le_pow_left₀ (by positivity) hgRpowLe _
    _ = _ := by rw [← pow_mul, hM]; push_cast; rfl

theorem trace_pow_eq_aeval_div_prod_erase {k K : Type} [Field k] [Field K] [Algebra k K] (X : Frame k K) {s : ℕ}
    (b : Fin s → k) (hx : ∀ c, X.x ≠ algebraMap k K c) (w : ℕ) (φ : K) (i : Fin s) (n : ℕ)
    (hTraceable : TracePolyRepresents X ((φ * exists_conjugating X b ^ w) ^ n)) :
    algebraMap k⟮X.x⟯ K (Algebra.trace k⟮X.x⟯ K ((φ * (X.x - algebraMap k K (b i)) ^ w) ^ n)) =
      aeval X.x (translateWitt X ((φ * exists_conjugating X b ^ w) ^ n)) /
        (∏ l ∈ Finset.univ.erase i, (X.x - algebraMap k K (b l))) ^ (w * n) := by
  set Q : k⟮X.x⟯ := ∏ l ∈ Finset.univ.erase i, (AdjoinSimple.gen k X.x - algebraMap k k⟮X.x⟯ (b l))
    with hQ
  have hMapQEqProd : algebraMap k⟮X.x⟯ K Q = ∏ l ∈ Finset.univ.erase i, (X.x - algebraMap k K (b l)) := by
    simp only [hQ, map_prod, map_sub, AdjoinSimple.algebraMap_gen, ← IsScalarTower.algebraMap_apply]
  have hProdNeZero3 : (∏ l ∈ Finset.univ.erase i, (X.x - algebraMap k K (b l))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun l _ => sub_ne_zero.mpr (hx (b l))
  have hψ : (φ * (X.x - algebraMap k K (b i)) ^ w) ^ n = (Q ^ (w * n))⁻¹ • (φ * exists_conjugating X b ^ w) ^ n := by
    rw [Algebra.smul_def, map_inv₀, map_pow, hMapQEqProd, exists_conjugating,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    generalize ∏ l ∈ Finset.univ.erase i, (X.x - algebraMap k K (b l)) = P at hProdNeZero3 ⊢
    generalize X.x - algebraMap k K (b i) = t
    field_simp
    ring
  rw [hψ, LinearMap.map_smul, smul_eq_mul, map_mul, map_inv₀, map_pow, hMapQEqProd, ← hTraceable,
    ← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen, div_eq_inv_mul]

end LocalIntegrality

theorem local_integrality_proof : LocalIntegralityStep := by
  intro _ hPow hTranscLemma hIterLemma hAuxLemma k K _ _ _ _ X s b hB β N w V hN hFactValOne hV φ hφ hBudgetLe3
  have : CharZero k := IsCurveFunctionField.charZero3 (F := K)
  obtain ⟨hNotAlgX, hfin, -⟩ := hTranscLemma k K X s b hB
  have hx : ∀ c, X.x ≠ algebraMap k K c := fun c h => hNotAlgX (by rw [h]; exact isAlgebraic_algebraMap c)
  obtain ⟨i, -, hi⟩ := Finset.exists_min_image Finset.univ
    (fun j => V.valuation (X.x - algebraMap k K (b j)))
    ⟨⟨0, by have := hB.two; omega⟩, Finset.mem_univ _⟩
  refine ⟨i, (V.valuation_le_one_iff _).mp ?_⟩
  have : CharZero k⟮X.x⟯ := charZero_of_injective_algebraMap (algebraMap k k⟮X.x⟯).injective
  have hValFactEqOne : V.valuation (N.factorial : K) = 1 := by
    have hFactNeZero : (N.factorial : k) ≠ 0 := fun h => by rw [h, map_zero] at hFactValOne; exact zero_ne_one hFactValOne
    rw [← map_natCast (algebraMap k K)]
    refine LocalIntegrality.valuation_eq_one_of_mem_of_inv_mem11 V ((_root_.map_ne_zero _).mpr hFactNeZero) ((hV _).mpr hFactValOne.le) ?_
    rw [← map_inv₀, hV, map_inv₀, hFactValOne, inv_one]
  refine hPow k⟮X.x⟯ K V.ValueGroup V.valuation (φ * (X.x - algebraMap k K (b i)) ^ w) 1 N hN hValFactEqOne ?_
  intro j hj
  rw [one_pow, V.valuation_le_one_iff]
  obtain ⟨hTraceable, hIterSpec⟩ := hIterLemma k K X s b hB w φ hφ (j + 1)
  rw [LocalIntegrality.trace_pow_eq_aeval_div_prod_erase X b hx w φ i (j + 1) hTraceable]
  refine hAuxLemma k K β V X.x s (w * (j + 1)) b i _ hV hB.inj hB.two hx ?_
    (fun l => hi l (Finset.mem_univ l)) ?_
  · refine hIterSpec.trans ?_
    rw [mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  · intro j' hj'
    exact LocalIntegrality.trace_poly_gauss_bound_of_norm_le_one X b hB.inj β w φ hBudgetLe3 i j' hj' ⟨j, hj⟩

end ArithmeticCore.BogomolovMiyaokaYauTheory.Val
