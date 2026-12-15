/- Reading edition
Bounds the conductor sum by the contribution from nonintegral j-invariants plus twice the
contribution from primes of conductor exponent two, and proves the latter is nonnegative.
-/

module

public import P.Consequences.E.EllipticGaloisImageBoundStatements

@[expose] public section

namespace ArithmeticResults

open StatementData IsDedekindDomain NumberField Real Module WeierstrassCurve

variable {F : Type} [Field F] [NumberField F]

private lemma one_le_of_exp_neg_one_lt {x : WithZero (Multiplicative ℤ)}
    (h : WithZero.exp (-1) < x) : 1 ≤ x := by
  have hx : x ≠ 0 := ne_zero_of_lt h
  rw [← WithZero.exp_zero, ← WithZero.le_log_iff_exp_le hx]
  have := (WithZero.lt_log_iff_exp_lt hx).2 h
  omega

private lemma log_absNorm_nonneg3 (v : HeightOneSpectrum (𝓞 F)) :
    0 ≤ log (Ideal.absNorm v.asIdeal : ℝ) :=
  Real.log_natCast_nonneg _

private lemma condExp_zero_of_integral_unit_disc (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F)
    (hΔ : W.Δ ≠ 0) (h₁ : v.valuation F W.a₁ ≤ 1) (h₂ : v.valuation F W.a₂ ≤ 1)
    (h₃ : v.valuation F W.a₃ ≤ 1) (h₄ : v.valuation F W.a₄ ≤ 1) (h₆ : v.valuation F W.a₆ ≤ 1)
    (hinv : v.valuation F W.Δ⁻¹ ≤ 1) : condExp2 v W = 0 := by
  have hMinDiscOrd : minDiscOrd2 v W = 0 := by
    refine Nat.sInf_eq_zero.2 (Or.inl ⟨W, ⟨⟨1, (one_smul _ _).symm⟩, ?_⟩, ?_⟩)
    · simp only [IntegralAt2, DivAt2, Nat.cast_zero, neg_zero, WithZero.exp_zero]
      exact ⟨h₁, h₂, h₃, h₄, h₆⟩
    · have hpos : 0 < v.valuation F W.Δ := by
        rw [pos_iff_ne_zero, Valuation.ne_zero_iff]
        exact hΔ
      rw [map_inv₀, inv_le_one₀ hpos] at hinv
      simp only [DivAt2, not_le]
      exact lt_of_lt_of_le (by simp) hinv
  simp [condExp2, hMinDiscOrd]

private lemma one_lt_valuation_j_of_condExp_one (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F)
    (hΔ : W.Δ ≠ 0) (h : condExp2 v W = 1) : 1 < v.valuation F (jInv2 W) := by
  have hMinDiscOrd : minDiscOrd2 v W ≠ 0 := by
    intro h0
    simp [condExp2, h0] at h
  obtain ⟨W', ⟨⟨C, rfl⟩, hint⟩, -, hc₄⟩ : ∃ W', IsModelAt2 v W W' ∧
      ¬ DivAt2 v W'.Δ (minDiscOrd2 v W + 1) ∧ ¬ DivAt2 v W'.c₄ 1 := by
    by_contra hNonzero
    simp [condExp2, hMinDiscOrd, hNonzero] at h
  have hDeltaVal : DivAt2 v (C • W).Δ 1 := by
    by_contra hnd
    exact hMinDiscOrd (Nat.sInf_eq_zero.2 (Or.inl ⟨C • W, ⟨⟨C, rfl⟩, hint⟩, by simpa using hnd⟩))
  have hDeltaNeZero : (C • W).Δ ≠ 0 := by
    rw [variableChange_Δ]
    exact mul_ne_zero (by simp) hΔ
  have hj : jInv2 W = (C • W).c₄ ^ 3 / (C • W).Δ := by
    rw [jInv2, variableChange_c₄, variableChange_Δ]
    field_simp
  have hc : 1 ≤ v.valuation F (C • W).c₄ :=
    one_le_of_exp_neg_one_lt (by simpa [DivAt2] using hc₄)
  rw [hj, map_div₀, map_pow, lt_div_iff₀ ((Valuation.pos_iff _).2 hDeltaNeZero), one_mul]
  calc v.valuation F (C • W).Δ ≤ WithZero.exp (-1) := by simpa [DivAt2] using hDeltaVal
    _ < 1 := by simp
    _ ≤ v.valuation F (C • W).c₄ ^ 3 := one_le_pow₀ hc

private lemma condExp_le_j_and_additive_indicators (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0) :
    (condExp2 v W : ℝ) ≤ (if 1 < v.valuation F (jInv2 W) then 1 else 0) +
      2 * (if condExp2 v W = 2 then 1 else 0) := by
  have hle : condExp2 v W ≤ 2 := by
    unfold condExp2
    split_ifs <;> omega
  rcases (by omega : condExp2 v W = 0 ∨ condExp2 v W = 1 ∨ condExp2 v W = 2) with h | h | h
  · rw [h]
    split_ifs <;> norm_num
  · simp only [h, one_lt_valuation_j_of_condExp_one v W hΔ h, ↓reduceIte]
    norm_num
  · simp only [h, ↓reduceIte]
    split_ifs <;> norm_num

theorem conductor_le_j_plus_twice_additive : TameConductorComparison := by
  intro F _ _ W hΔ
  set L : HeightOneSpectrum (𝓞 F) → ℝ := fun v => log (Ideal.absNorm v.asIdeal)
  have hL : ∀ v, 0 ≤ L v := fun v => log_absNorm_nonneg3 v
  have hHeightNonneg : 0 ≤ logConductorTwoSupport W :=
    div_nonneg (finsum_nonneg fun v => finsum_nonneg fun _ => hL v) (Nat.cast_nonneg _)
  refine ⟨?_, hHeightNonneg⟩
  let S : Set (HeightOneSpectrum (𝓞 F)) :=
    HeightOneSpectrum.Support (𝓞 F) W.a₁ ∪ HeightOneSpectrum.Support (𝓞 F) W.a₂ ∪
      HeightOneSpectrum.Support (𝓞 F) W.a₃ ∪ HeightOneSpectrum.Support (𝓞 F) W.a₄ ∪
      HeightOneSpectrum.Support (𝓞 F) W.a₆ ∪ HeightOneSpectrum.Support (𝓞 F) W.Δ⁻¹ ∪
      HeightOneSpectrum.Support (𝓞 F) (jInv2 W)
  have hS : S.Finite := by
    simp only [S]
    repeat' apply Set.Finite.union
    all_goals exact HeightOneSpectrum.Support.finite _ _
  have hLocalZero : ∀ v ∉ S, condExp2 v W = 0 := by
    intro v hWitness
    simp only [S, Set.mem_union, HeightOneSpectrum.Support, Set.mem_ofPred_eq, not_or,
      not_lt] at hWitness
    obtain ⟨⟨⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₆⟩, hinv⟩, -⟩ := hWitness
    exact condExp_zero_of_integral_unit_disc v W hΔ h₁ h₂ h₃ h₄ h₆ hinv
  have hJIntegral : ∀ v ∉ S, ¬ 1 < v.valuation F (jInv2 W) := fun v hWitness h =>
    hWitness (Set.mem_union_right _ h)
  have e₁ : ∑ᶠ v, (condExp2 v W : ℝ) * L v = ∑ v ∈ hS.toFinset, (condExp2 v W : ℝ) * L v := by
    refine finsum_eq_sum_of_support_subset _ fun v hWitness => ?_
    rw [Set.Finite.coe_toFinset]
    by_contra h
    simp [hLocalZero v h] at hWitness
  have e₂ : ∑ᶠ (v) (_ : 1 < v.valuation F (jInv2 W)), L v =
      ∑ v ∈ hS.toFinset, if 1 < v.valuation F (jInv2 W) then L v else 0 := by
    simp only [finsum_eq_if]
    refine finsum_eq_sum_of_support_subset _ fun v hWitness => ?_
    rw [Set.Finite.coe_toFinset]
    by_contra h
    simp [hJIntegral v h] at hWitness
  have e₃ : ∑ᶠ (v) (_ : condExp2 v W = 2), L v =
      ∑ v ∈ hS.toFinset, if condExp2 v W = 2 then L v else 0 := by
    simp only [finsum_eq_if]
    refine finsum_eq_sum_of_support_subset _ fun v hWitness => ?_
    rw [Set.Finite.coe_toFinset]
    by_contra h
    simp [hLocalZero v h] at hWitness
  simp only [logTameCond2, logDenominatorRadical, logConductorTwoSupport]
  rw [e₁, e₂, e₃, mul_div_assoc', ← add_div, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun v _ => ?_) (Nat.cast_nonneg _)
  calc (condExp2 v W : ℝ) * L v ≤ ((if 1 < v.valuation F (jInv2 W) then 1 else 0) +
      2 * (if condExp2 v W = 2 then 1 else 0)) * L v :=
        mul_le_mul_of_nonneg_right (condExp_le_j_and_additive_indicators v W hΔ) (hL v)
    _ = _ := by split_ifs <;> ring

end ArithmeticResults
