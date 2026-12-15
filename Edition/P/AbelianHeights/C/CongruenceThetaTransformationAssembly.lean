/- Reading edition
Defines a congruence-level transformation law for theta coordinates under symplectic
matrices and combines it with several hypotheses to derive a downstream result whose
statement depends on undefined predicates.
-/

module
public import P.AbelianHeights.T.ThetaAutomorphismReductionStatements
public import P.AbelianHeights.S.SymplecticLevelCongruenceAssembly

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix

def CongruenceThetaTransformation : Prop :=
  ∀ g N : ℕ, 2 ≤ N → ∃ K : ℕ, 0 < K ∧ ∀ M : ℕ, 0 < M → K ∣ M → N ∣ M →
    ∀ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, γ ∈ symplecticGroup (Fin g) ℤ →
      IsCongruentToIdentity (M * N) γ → ∃ ε : ThetaCharacteristic g M → ℂ,
        (∀ c c', ThetaCharacteristicCongruent M N c c' → ε c = ε c') ∧
        ∀ τ, sourceSiegel τ → ∃ (A : Matrix (Fin g) (Fin g) ℂ) (h : (Fin g → ℂ) → ℂ), (∀ z, h z ≠ 0) ∧
          ∀ z c, thetaSeries M (siegelAction γ τ) (A *ᵥ z) c = h z * ε c * thetaSeries M τ z c

theorem assembly_from_theta_transformation (hB : ThetaTorsionProjectiveInvariance)
    (hE : ThetaImageInclusionFromTorsion) (holoLift : ThetaHolomorphicLift) (thetaConst2 : ThetaLiftConstantPeriodDifferences)
    (affineConst : AffineOfConstantPeriodDifferences) (hInj : ThetaProjectiveSeparation) (hIndexJ : SymplecticCongruenceOfAffineLift)
    (hT : CongruenceThetaTransformation) (hC : ThetaClassNonvanishing) :
    ThetaConstantsDetermineVectorImage := by
  intro g
  obtain ⟨K, hK, hKSpec⟩ := exists_symplectic_congruence2 hB hE holoLift thetaConst2 affineConst hInj hIndexJ g
  obtain ⟨K₂, hK₂, hT'⟩ := hT g 2 le_rfl
  refine ⟨2 * K * K₂, by positivity, fun M hM hDivEq τ₁ τ₂ h₁ h₂ hTauSpec z => ?_⟩
  obtain ⟨γ, hγ, hcong, hτ⟩ := hKSpec M hM (dvd_trans ⟨K₂, rfl⟩ hDivEq) τ₁ τ₂ h₁ h₂ hTauSpec
  have hTwoDvdM : 2 ∣ M := dvd_trans ⟨K * K₂, by ring⟩ hDivEq
  obtain ⟨ε, hEps, hEpsSpec⟩ := hT' M hM (dvd_trans ⟨2 * K, by ring⟩ hDivEq) hTwoDvdM γ hγ hcong
  obtain ⟨A, h, hh, hθ⟩ := hEpsSpec τ₁ h₁
  obtain ⟨κ, hκ, hKappaSpec⟩ := hTauSpec
  subst hτ
  have key : ∀ c, h 0 * ε c = κ := by
    intro c
    obtain ⟨c', hCPrime, hPowNeZero⟩ := hC g 2 M τ₁ c le_rfl hM hTwoDvdM h₁
    have e₁ := congrFun hKappaSpec c'
    have e₂ := hθ 0 c'
    rw [mulVec_zero] at e₂
    simp only [thetaConstant, Pi.smul_apply, smul_eq_mul] at e₁ hPowNeZero
    rw [hEps c c' hCPrime]
    apply mul_right_cancel₀ hPowNeZero
    rw [← e₁, e₂]
  refine ⟨A *ᵥ z, h z * (κ / h 0), mul_ne_zero (hh z) (div_ne_zero hκ (hh 0)), ?_⟩
  funext c
  simp only [thetaVector, Pi.smul_apply, smul_eq_mul]
  rw [hθ z c, ← key c]
  field_simp [hh 0]

end ArithmeticCore.AbelianHeights2
