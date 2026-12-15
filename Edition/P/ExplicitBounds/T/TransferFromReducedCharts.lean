/- Reading edition
Uses a special evaluation of the root derivative power sum and local absolute value bounds
to transfer the bounded relation property from a reduced chart.
-/

import P.ExplicitBounds.W.WittFiltrationAndChartReductionStatements
import P.ExplicitBounds.R.ReciprocalRootPolynomialCoefficients

section

noncomputable section

namespace ArithBounds.WittChartReduction

open AuxiliaryTheory Polynomial NumberField

theorem root_power_sum_at_special_coeffs {N E : ℕ} (hN : 0 < N) (hE : 0 < E)
    {τ : MvPolynomial (Fin N) ℤ} (hτ : RepresentsRootDerivativePowerSum E τ) (S : Type) [CommRing S] :
    MvPolynomial.aeval (fun j : Fin N => if (j : ℕ) + 1 = N then (-1 : S) else 0) τ = 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  let ε : Fin (m + 1) → S := fun i => if i = 0 then 1 else 0
  have hP : ∏ i, (X - C (ε i)) = (X - C 1) * X ^ m := by
    simp [Fin.prod_univ_succ, ε, Fin.succ_ne_zero]
  have hc : (fun j : Fin (m + 1) => if (j : ℕ) + 1 = m + 1 then (-1 : S) else 0) =
      fun j => (∏ i, (X - C (ε i))).coeff j := by
    funext j
    rw [hP, ArithBounds.RootShiftPolynomials.coeff_X_sub_one_mul_X_pow]
  have h0 : rootDerivativeProduct ε 0 = 1 := by
    rw [rootDerivativeProduct, hP]
    simp [ε, derivative_mul]
  have hs : ∀ i : Fin m, rootDerivativeProduct ε i.succ = 0 := fun i => by
    simp [rootDerivativeProduct, ε, Fin.succ_ne_zero]
  rw [hc, hτ S ε, Fin.sum_univ_succ, h0]
  simp [hs, zero_pow hE.ne']

theorem finitePlace_le_one_of_cases {F ι : Type} [Field F] [NumberField F] (w : FinitePlace F)
    {y : F} {z : ι → F} (hz : ∀ i, w (z i) ≤ 1) (hy : y = 0 ∨ y = 1 ∨ y = -1 ∨ ∃ i, y = z i) :
    w y ≤ 1 := by
  rcases hy with rfl | rfl | rfl | ⟨i, rfl⟩
  · simp
  · simp
  · simp
  · exact hz i

theorem infinitePlace_le_one_of_cases {F ι : Type} [Field F] [NumberField F] (v : InfinitePlace F)
    {y : F} {z : ι → F} (hz : ∀ i, v (z i) ≤ 1) (hy : y = 0 ∨ y = 1 ∨ y = -1 ∨ ∃ i, y = z i) :
    v y ≤ 1 := by
  rcases hy with rfl | rfl | rfl | ⟨i, rfl⟩
  · simp
  · simp
  · rw [← InfinitePlace.norm_embedding_eq]
    simp
  · exact hz i

theorem bounded_relation_of_chart_reduction {γ σ ν ζ φ : Type} {𝒜 : MonicEquationData γ (σ ⊕ ν) ζ φ}
    {I : Ideal (MvPolynomial γ ℤ)} {M E : ℕ} {τ : MvPolynomial (Fin 𝒜.W.natDegree) ℤ}
    {ℬ : MonicEquationData γ (σ ⊕ Option ν) (ReducedChartIndex 𝒜.W.natDegree M ζ) φ} {d e : ℕ} {δ C : ℝ}
    (hE : 0 < E) (het : 𝒜.hasSimpleRootsOffDenominator I) (hτ : RepresentsRootDerivativePowerSum E τ) (hℬ : ChartReduction 𝒜 M τ ℬ)
    (h : ℬ.smallHeightRelationCriterion I d e δ C) : 𝒜.smallHeightRelationCriterion I d e δ C := by
  intro r hr
  obtain ⟨ρ, hρ, hB⟩ := h r hr
  refine ⟨ρ, hρ, fun F _ _ hd J c t ϑ a b hD hc hCoeffBound htJ hComparisonStep hDNe hW hβ hzf hzi hδ => ?_⟩
  let t' : σ ⊕ Option ν → F := Sum.elim (fun l => t (.inl l)) fun o => o.elim ϑ fun l => t (.inr l)
  have ht't : t' ∘ Sum.map id some = t := by
    funext l
    cases l <;> rfl
  have hEvalWZero : (𝒜.W.map (evalParamsAndVars c t)).eval ϑ = 0 := by
    rwa [eval_map]
  have hW' : (derivative (𝒜.W.map (evalParamsAndVars c t))).eval ϑ ≠ 0 := by
    rw [derivative_map, eval_map]
    exact het F c t ϑ hc hDNe hW
  have hN : 0 < 𝒜.W.natDegree := by
    refine Nat.pos_of_ne_zero fun h0 => ?_
    rw [evalAtRoot, (𝒜.monic.natDegree_eq_zero).1 h0, eval₂_one] at hW
    exact one_ne_zero hW
  have hτ1 := root_power_sum_at_special_coeffs hN hE hτ F
  have hBD : evalParamsAndVars c t' ℬ.D ≠ 0 := by
    have h := hℬ.ne_zero F c t'
    dsimp only at h
    rw [ht't] at h
    refine h hDNe hEvalWZero hW' (fun f => ?_) (by rw [hτ1]; exact one_ne_zero)
    rw [eval_map]
    exact hβ f
  have hWitness := hℬ.values F c t' (isUnit_iff_ne_zero.2 hBD)
  dsimp only at hWitness
  rw [ht't] at hWitness
  simp only [show t' (.inr none) = ϑ from rfl] at hWitness
  obtain ⟨u, hu, -, hWitness⟩ := hWitness
  have hη : (𝒜.W.map (evalParamsAndVars c t)).eval ϑ * u = 0 := by rw [hEvalWZero, zero_mul]
  have hAD : evalParamsAndVars c t 𝒜.D ≠ 0 := hDNe
  have hBetaQuotientEq : ∀ f, evalAtRoot c t' 0 (ℬ.β f) / evalParamsAndVars c t' ℬ.D =
      evalAtRoot c t ϑ (𝒜.β f) / evalParamsAndVars c t 𝒜.D := by
    intro f
    obtain ⟨-, hAtRatio, -⟩ := hWitness f
    have h := hAtRatio (evalAtRoot c t' 0 (ℬ.β f) / evalParamsAndVars c t' ℬ.D)
        (mul_div_cancel₀ _ hBD)
    rw [eq_div_iff hAD, mul_comm, h, eval_map]
    rfl
  have key : ∀ f (Z : ReducedChartIndex 𝒜.W.natDegree M ζ → F),
      (∀ w, evalParamsAndVars c t' ℬ.D * Z w = evalAtRoot c t' 0 (ℬ.z f w)) → ∀ w,
        Z w = 0 ∨ Z w = 1 ∨ Z w = -1 ∨ ∃ i, Z w = evalAtRoot c t ϑ (𝒜.z f i) /
            evalParamsAndVars c t 𝒜.D := by
    intro f Z hDataZ
    obtain ⟨hBetaUnit, -, hStrict⟩ := hWitness f
    obtain ⟨h1, h2, h3, h4⟩ := hStrict Z hDataZ
    simp only [hη, neg_zero] at h1 h2 h3
    have hBetaEvalNeZero : ((𝒜.β f).map (evalParamsAndVars c t)).eval ϑ ≠ 0 := hBetaUnit.ne_zero
    have hinl : ∀ j : Fin 𝒜.W.natDegree,
        Z (.inl j) = if (j : ℕ) + 1 = 𝒜.W.natDegree then -1 else 0 := by
      intro j
      have hj := j.isLt
      rw [h1 j]
      split_ifs with h
      · rw [show 𝒜.W.natDegree - (j : ℕ) - 1 = 0 by omega,
          show 𝒜.W.natDegree - (j : ℕ) = 1 by omega, hasseDeriv_one, pow_zero, pow_one, mul_one]
        linear_combination -hu
      · rw [zero_pow (by omega), mul_zero, zero_mul]
    rintro (j | ⟨_ | i, j⟩ | ⟨⟩)
    · rw [hinl]
      split_ifs
      exacts [Or.inr (Or.inr (Or.inl rfl)), Or.inl rfl]
    · have h := h3 j
      by_cases hj : (j : ℕ) = 0
      · rw [hj, hasseDeriv_zero, LinearMap.id_apply, pow_zero, mul_one] at h
        exact Or.inr (Or.inl (mul_left_cancel₀ hBetaEvalNeZero (h.trans (mul_one _).symm)))
      · rw [zero_pow hj, mul_zero] at h
        exact Or.inl ((mul_eq_zero.1 h).resolve_left hBetaEvalNeZero)
    · have h := h2 i j
      by_cases hj : (j : ℕ) = 0
      · rw [hj, hasseDeriv_zero, LinearMap.id_apply, pow_zero, mul_one] at h
        refine Or.inr (Or.inr (Or.inr ⟨i, ?_⟩))
        rw [eq_div_iff hAD, mul_comm, h, eval_map]
        rfl
      · rw [zero_pow hj, mul_zero] at h
        exact Or.inl ((mul_eq_zero.1 h).resolve_left hAD)
    · rw [show (fun j => Z (.inl j)) = _ from funext hinl, hτ1, one_mul] at h4
      exact Or.inr (Or.inl h4)
  have hDataZ : ∀ f w,
      evalParamsAndVars c t' ℬ.D * (evalAtRoot c t' 0 (ℬ.z f w) / evalParamsAndVars c t' ℬ.D) =
        evalAtRoot c t' 0 (ℬ.z f w) := fun f w => mul_div_cancel₀ _ hBD
  have hZeroHeightBound : StatementData.ht (0 : F) ≤ C * J := by
    have h0 : StatementData.ht (0 : F) = 0 := by simp [StatementData.ht, Height.logHeight₁_zero]
    rw [h0]
    exact (div_nonneg (Height.zero_le_logHeight₁ ϑ) (Nat.cast_nonneg _)).trans hComparisonStep
  refine hB F hd J c t' 0 a b hD hc hCoeffBound ?_ hZeroHeightBound hBD ?_ ?_ ?_ ?_ ?_
  · rintro (l | _ | l)
    exacts [htJ _, hComparisonStep, htJ _]
  · rw [evalAtRoot, hℬ.trivial, eval₂_X]
  · intro f h0
    have h := hBetaQuotientEq f
    rw [h0, zero_div] at h
    exact div_ne_zero (hβ f) hAD h.symm
  · exact fun w i => finitePlace_le_one_of_cases w (hzf w) (key (b w) _ (hDataZ (b w)) i)
  · exact fun v i => infinitePlace_le_one_of_cases v (hzi v) (key (a v) _ (hDataZ (a v)) i)
  · rwa [show (fun f => evalAtRoot c t' 0 (ℬ.β f) / evalParamsAndVars c t' ℬ.D) = _ from
      funext hBetaQuotientEq]

end ArithBounds.WittChartReduction
