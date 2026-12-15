/- Reading edition
Combines injectivity, bound, and torsion hypotheses to show that equivalent period
matrices differ by a symplectic congruence matrix, and that level and congruence
conditions hold for levels divisible by some M0.
-/

module
public import P.AbelianHeights.T.ThetaTransformationHypotheses

@[expose] public section

namespace ArithmeticCore.AbelianHeights2

open Matrix

theorem congruence_of_finite_order (g M : ℕ) (hmul : symplecticActionCompatible)
    (hfin : stabilizerFiniteOrder) (hProdBound9 : congruenceTorsionFree)
    (hcong : levelCongruenceModThree g M) : levelStabilizerTrivial g M := by
  intro γ τ hγ hτ hfix
  rcases hcong γ hγ with h | h
  · left
    obtain ⟨k, hk, hPowBound8⟩ := hfin g γ τ hγ.1 hτ hfix
    exact hProdBound9 _ γ 3 k le_rfl hk hPowBound8 h
  · right
    have hneg : -γ ∈ symplecticGroup (Fin g) ℤ := SymplecticGroup.neg_mem hγ.1
    have hFixed12 : siegelAction (-γ) τ = τ := by
      rw [(hmul g γ γ τ hγ.1 hγ.1 hτ).2]
      exact hfix
    obtain ⟨k, hk, hPowBound8⟩ := hfin g (-γ) τ hneg hτ hFixed12
    have h1 : -γ = 1 := hProdBound9 _ (-γ) 3 k le_rfl hk hPowBound8 h
    rw [← neg_neg γ, h1]

theorem exists_symplectic_congruence2 (hB : ThetaTorsionProjectiveInvariance) (hE : ThetaImageInclusionFromTorsion)
    (hLift2 : ThetaHolomorphicLift) (hCurveAux : ThetaLiftConstantPeriodDifferences) (hCover3 : AffineOfConstantPeriodDifferences)
    (hInj : ThetaProjectiveSeparation) (hIndexJ : SymplecticCongruenceOfAffineLift) (g : ℕ) :
    ∃ K : ℕ, 0 < K ∧ ∀ M : ℕ, 0 < M → 2 * K ∣ M →
      ∀ τ τ' : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ → sourceSiegel τ' → ProjectivelyEqualThetaConstants M τ τ' →
        ∃ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, γ ∈ symplecticGroup (Fin g) ℤ ∧
          IsCongruentToIdentity (M * 2) γ ∧ τ' = siegelAction γ τ := by
  obtain ⟨K, hK, hEPrime⟩ := hE g 2 le_rfl
  refine ⟨K, hK, fun M hM hDivEq2 τ τ' hτ hτ' hProp => ?_⟩
  have h2 : 2 ∣ M := dvd_trans ⟨K, rfl⟩ hDivEq2
  have hKM : K ∣ M := dvd_trans ⟨2, by ring⟩ hDivEq2
  have hBPair := fun p q => hB g 2 M τ τ' p q hM h2 hτ.1 hτ'.1 hProp
  obtain ⟨F, hDiff, hF⟩ := hLift2 g 2 τ τ' le_rfl hτ hτ' (hEPrime M hM hKM τ τ' hτ hτ' hBPair)
  have hper := hCurveAux g 2 τ τ' F le_rfl hτ hτ' hDiff.continuous hF
  obtain ⟨R, b, hRb⟩ := hCover3 g 2 τ F two_pos hτ hDiff hper
  have hF' : ∀ z, ProjectivelyEqualThetaVectors 2 τ τ' z (R *ᵥ z + b) := fun z => by
    rw [← hRb z]
    exact hF z
  have hTranslate : ∀ p q, ∃ p' q' : Fin g → ℤ, R *ᵥ scaledPeriodVector τ M p q + b =
      scaledPeriodVector τ' M p q + ((2 : ℕ) : ℂ) • periodVector2 τ' p' q' := by
    intro p q
    obtain ⟨κ₁, hκ₁, e₁⟩ := hF' (scaledPeriodVector τ M p q)
    obtain ⟨κ₂, hκ₂, e₂⟩ := hBPair p q
    refine hInj g 2 τ' _ _ le_rfl hτ' ⟨κ₁ / κ₂, div_ne_zero hκ₁ hκ₂, ?_⟩
    rw [e₁, e₂, smul_smul, div_mul_cancel₀ _ hκ₂]
  exact hIndexJ g 2 M τ τ' R b le_rfl hM h2 hτ hτ' hF' hTranslate

theorem level_structure_eventually (hB : ThetaTorsionProjectiveInvariance) (hE : ThetaImageInclusionFromTorsion)
    (hLift2 : ThetaHolomorphicLift) (hCurveAux : ThetaLiftConstantPeriodDifferences) (hCover3 : AffineOfConstantPeriodDifferences)
    (hInj : ThetaProjectiveSeparation) (hIndexJ : SymplecticCongruenceOfAffineLift) (hS : levelGroupCongruence)
    (g : ℕ) : ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M → thetaProjectiveDeterminesOrbit g M := by
  obtain ⟨K, hK, hC⟩ := exists_symplectic_congruence2 hB hE hLift2 hCurveAux hCover3 hInj hIndexJ g
  obtain ⟨K₂, hK₂, hS'⟩ := hS g 2 le_rfl
  refine ⟨2 * K * K₂, by positivity, fun M hM hDivEq2 τ τ' hτ hτ' hProp => ?_⟩
  obtain ⟨γ, hγ, hcong, hτ'⟩ :=
    hC M hM (dvd_trans ⟨K₂, rfl⟩ hDivEq2) τ τ' hτ hτ' hProp
  refine ⟨γ, hS' M hM (dvd_trans ⟨2 * K, by ring⟩ hDivEq2)
    (dvd_trans ⟨K * K₂, by ring⟩ hDivEq2) γ τ hγ hcong hτ ?_, hτ'⟩
  rw [← hτ']
  exact hProp

theorem congruence_eventually (hB : ThetaTorsionProjectiveInvariance)
    (hE : ThetaImageInclusionFromTorsion) (hLift2 : ThetaHolomorphicLift) (hCurveAux : ThetaLiftConstantPeriodDifferences)
    (hCover3 : AffineOfConstantPeriodDifferences) (hInj : ThetaProjectiveSeparation) (hIndexJ : SymplecticCongruenceOfAffineLift)
    (hSiegelAux : symplecticActionWellDefined) (hmul : symplecticActionCompatible) (hBase4 : identityActsTrivially)
    (hgen : existsTrivialStabilizerPoint) (g : ℕ) :
    ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M → levelCongruenceModThree g M := by
  obtain ⟨K, hK, hC⟩ := exists_symplectic_congruence2 hB hE hLift2 hCurveAux hCover3 hInj hIndexJ g
  obtain ⟨τ₀, hTauHalf, hVanish⟩ := hgen g
  refine ⟨2 * K * 3, by positivity, fun M hM hDivEq2 γ hγ => ?_⟩
  have h3 : (3 : ℤ) ∣ ((M * 2 : ℕ) : ℤ) :=
    Int.natCast_dvd_natCast.mpr (dvd_trans ⟨2 * K, by ring⟩ (dvd_mul_of_dvd_left hDivEq2 2))
  obtain ⟨γ', hγ', hcong, heq⟩ := hC M hM (dvd_trans ⟨3, rfl⟩ hDivEq2) τ₀ (siegelAction γ τ₀) hTauHalf
    (hSiegelAux g γ τ₀ hγ.1 hTauHalf).2 (hγ.2 τ₀ hTauHalf)
  let G : symplecticGroup (Fin g) ℤ := ⟨γ', hγ'⟩
  have hGInvMul : ((G⁻¹ : symplecticGroup (Fin g) ℤ) : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) *
      γ' = 1 := congrArg Subtype.val (inv_mul_cancel G)
  have hGammaMulInv : γ' * ((G⁻¹ : symplecticGroup (Fin g) ℤ) :
      Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) = 1 := congrArg Subtype.val (mul_inv_cancel G)
  set δ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ := ((G⁻¹ : symplecticGroup (Fin g) ℤ) :
    Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)
  have hδ : δ ∈ symplecticGroup (Fin g) ℤ := (G⁻¹).2
  have hfix : siegelAction (δ * γ) τ₀ = τ₀ := by
    rw [(hmul g δ γ τ₀ hδ hγ.1 hTauHalf).1, heq, ← (hmul g δ γ' τ₀ hδ hγ' hTauHalf).1, hGInvMul, hBase4]
  have hGammaEq3 : γ = γ' * (δ * γ) := by rw [← mul_assoc, hGammaMulInv, one_mul]
  rcases hVanish (δ * γ) (Submonoid.mul_mem _ hδ hγ.1) hfix with h | h
  · left
    rw [hGammaEq3, h, mul_one]
    exact fun i j => dvd_trans h3 (hcong i j)
  · right
    rw [hGammaEq3, h, mul_neg, mul_one, neg_neg]
    exact fun i j => dvd_trans h3 (hcong i j)

end ArithmeticCore.AbelianHeights2
