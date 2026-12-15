/- Reading edition
Defines subgroup containment for torsion Galois actions and reductions yielding either a
bound on the height of j or a cyclotomic auxiliary value.
-/

module
public import P.Consequences.E.ExceptionalSubgroupsAndThetaNonvanishing

@[expose] public section

namespace ArithmeticResults

open StatementData IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups ModularForm Classical

def TorsionImageContainedIn {F : Type} [Field F] (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime]
    (P : Subgroup SL(2, ZMod p) → Prop) : Prop :=
  ∀ e : (Fin 2 → ZMod p) →+ GeometricPoints W, IsTorsionBasis W p e → ∃ H, P H ∧
    ∀ (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (g : SL(2, ZMod p)),
      (∀ a, galoisAction W σ (e a) = e (a ᵥ* g.1)) → g ∈ H

def SubgroupHeightOrAuxiliary : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p n s k : ℕ) [Fact p.Prime]
    (κ : (Fin 3 → ℤ) → ℤ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (P : Subgroup SL(2, ZMod p) → Prop), W.Δ ≠ 0 → 2 ^ 2 ^ 20 ≤ p → admissibleParams p n s k →
    IsTernaryThetaKernel n κ → IsWeilRepresentation ρ → TorsionImageContainedIn W p P →
    (∀ H (M : GL (Fin 2) (ZMod p)), P H → ∃ H', P H' ∧
      ∀ g : SL(2, ZMod p), g ∈ H' ↔ ∃ h ∈ H, g.1 = M.1 * h.1 * M⁻¹.1) →
    (∀ H, P H → ∀ (φ : F →+* ℂ) (τ : ℍ) (w : HeightOneSpectrum (𝓞 F)),
      φ (jInv2 W) * ModularForm.discriminant τ = ModularForm.E₄ τ ^ 3 →
        1 < w.valuation F (jInv2 W) → w.valuation F (p : F) = 1 →
          tensorActionSum ρ H (thetaComponent κ τ) ≠ 0) →
    (∀ H, P H → ∀ (φ : F →+* ℂ) (τ : ℍ),
      φ (jInv2 W) * ModularForm.discriminant τ = ModularForm.E₄ τ ^ 3 → τ ∈ ModularGroup.fd →
        log p ^ 20 ≤ τ.im → tensorActionSum ρ H (thetaComponent κ τ) ≠ 0) →
    (∀ w : HeightOneSpectrum (𝓞 F), w.valuation F (p : F) < 1 →
      -(p ^ 2 - 1) * projectiveVanishingOrder w (jInv2 W) ≤ 12 * projectiveVanishingOrder w (p : F)) →
      ht (jInv2 W) ≤ log p ^ 21 ∨ HasCyclotomicAuxiliaryValue W p k

def SubgroupDichotomyOfModularInputs : Prop :=
  ThetaEtaTransformationAndExpansion → NonarchimedeanModularValueBound → ModularValueGaloisCompatibility → BoundedFundamentalDomainModulus → ThetaTorsionGaloisRealization → SubgroupHeightOrAuxiliary

def ExceptionalDichotomyOfSubgroupCase : Prop :=
  ThetaWeightExists → FiniteWeilRepresentation → ThetaEtaTransformationAndExpansion → SubgroupHeightOrAuxiliary → NonarchimedeanThetaSumNonvanishing → ExceptionalImageJOrderBoundAtP → LargeImThetaSumNonvanishing →
    ExceptionalGroupHeightOrAuxiliary

end ArithmeticResults
