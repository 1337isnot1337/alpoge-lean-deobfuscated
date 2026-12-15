/- Reading edition
Shows that equal lattices give equal Eisenstein sums, and that under assumed hypotheses a
curve outside an exceptional condition has j-invariant integral over ℤ.
-/

module
public import P.Consequences.C.ComplexMultiplicationNormalFormPart3
public import P.Consequences.I.ImaginaryQuadraticLatticeMultipliersPart3
public import P.Consequences.P.PeriodLatticeRescalingLawsPart3
public import P.Consequences.M.ModularPolynomialAndOrbitHeightStatementsPart3

@[expose] public section

namespace ArithmeticResults

private lemma G_eq_of_lattice_eq {P Q : PeriodPair} (h : P.lattice = Q.lattice)
    (n : ℕ) : P.G n = Q.G n := by
  rw [PeriodPair.G, PeriodPair.G, ← (LinearEquiv.ofEq _ _ h).toEquiv.tsum_eq]
  rfl

theorem j_integral_of_not_exceptional (hFixedPointIntegral : NonsquareFixedPointJIntegrality) (hIndexJ : latticeJEqJ) {F : Type} [Field F]
    [NumberField F] (W : WeierstrassCurve F) (σ : F →+* ℂ) {L : PeriodPair}
    (hL : IsCompatiblePeriodPair (W.map σ) L) (h : ¬ HasOnlyIntegerLatticeEndomorphisms W σ) : IsIntegral ℤ (jInv2 W) := by
  obtain ⟨γ, hγ, hGammaSpec⟩ := exists_nonintegral_multiplier_of_neg hL h
  obtain ⟨τ₀, c, A, hc, hcSpec, hA, hfix⟩ := exists_nonsquare_det_matrix_of_mult hγ hGammaSpec
  obtain ⟨L', hL', hg₂, hg₃, -⟩ := exists_rescaled_period_pair (periodPairOf τ₀) hc
  have heq : L'.lattice = L.lattice := by
    ext z
    rw [hL', hcSpec]
  have h₂ : L.g₂ = c ^ 4 * (periodPairOf τ₀).g₂ := by
    rw [← hg₂, PeriodPair.g₂, PeriodPair.g₂, G_eq_of_lattice_eq heq]
  have h₃ : L.g₃ = c ^ 6 * (periodPairOf τ₀).g₃ := by
    rw [← hg₃, PeriodPair.g₃, PeriodPair.g₃, G_eq_of_lattice_eq heq]
  obtain ⟨hc₄, hC6⟩ := hL
  rw [WeierstrassCurve.map_c₄] at hc₄
  rw [WeierstrassCurve.map_c₆] at hC6
  have e₄ : σ W.c₄ = c ^ 4 * latticeC4 τ₀ := by
    rw [latticeC4]
    linear_combination (-12) * hc₄ + 12 * h₂
  have e₆ : σ W.c₆ = c ^ 6 * latticeC6 τ₀ := by
    rw [latticeC6]
    linear_combination (-216) * hC6 + 216 * h₃
  have hDiscScale : σ W.Δ = c ^ 12 * latticeDiscriminant τ₀ := by
    have hr := congrArg σ W.c_relation
    simp only [map_mul, map_sub, map_pow, map_ofNat] at hr
    rw [e₄, e₆] at hr
    rw [latticeDiscriminant]
    linear_combination hr / 1728
  have hj : σ.toIntAlgHom (jInv2 W) = modularJ τ₀ := by
    rw [← hIndexJ τ₀, RingHom.toIntAlgHom_apply, jInv2, map_div₀, map_pow, e₄, hDiscScale, latticeJ, mul_pow,
      show (c ^ 4) ^ 3 = c ^ 12 by ring, mul_div_mul_left _ _ (pow_ne_zero 12 hc)]
  exact (isIntegral_algHom_iff σ.toIntAlgHom σ.injective).mp (hj ▸ hFixedPointIntegral A hA τ₀ hfix)

end ArithmeticResults
