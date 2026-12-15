/- Reading edition
Defines exceptional subgroup conditions, sums of tensor actions, theta nonvanishing
criteria and implications connecting these criteria to local order and height bounds.
-/

module
public import P.Consequences.E.ExceptionalPrimesAndSpecialJEstimates

@[expose] public section

namespace ArithmeticResults

open StatementData IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups ModularForm Classical

variable {p : ℕ} [Fact p.Prime]

def IsExceptionalSLSubgroup (H : Subgroup SL(2, ZMod p)) : Prop :=
  (-1 : SL(2, ZMod p)) ∈ H ∧ Nat.card H ≤ 120 ∧
    ∀ g ∈ H, ∃ n ∈ Finset.Icc 1 5, g ^ n = 1 ∨ g ^ n = -1

noncomputable def tensorActionSum (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (H : Subgroup SL(2, ZMod p)) (φ : (Fin 3 → ZMod p) → ℂ) : (Fin 3 → ZMod p) → ℂ :=
  ∑ g ∈ Finset.univ.filter (· ∈ H), tensorAction ρ g φ

def HasExceptionalTorsionImage {F : Type} [Field F] (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime] : Prop :=
  ∃ (e : (Fin 2 → ZMod p) →+ GeometricPoints W) (G : Subgroup (GL (Fin 2) (ZMod p))),
    IsTorsionBasis W p e ∧ (∀ σ, ∃ g ∈ G, ∀ v, galoisAction W σ (e v) = e (g.1 *ᵥ v)) ∧
    (Subgroup.center (GL (Fin 2) (ZMod p))).relIndex G ∈ ({12, 24, 60} : Finset ℕ) ∧
    ∀ g ∈ G, ∃ n ∈ Finset.Icc 1 5, g ^ n ∈ Subgroup.center (GL (Fin 2) (ZMod p))

def ExceptionalQuadraticSumNonvanishing : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ψ : AddChar (ZMod p) K)
    (H : Subgroup SL(2, ZMod p))
    (s : Finset SL(2, ZMod p)) (V Z : Finset (Fin 3 → ZMod p)) (ν : ZMod p)
    (c : SL(2, ZMod p) → (Fin 3 → ZMod p) → K), ψ ≠ 1 → exceptionalPrimeThreshold ≤ p → IsExceptionalSLSubgroup H →
    (∀ g ∈ s, g ∈ H) → s.Nonempty → (∀ g ∈ s, g 1 0 ≠ 0 ∧ -g ∉ s) →
    V.Nonempty → V.card ≤ 36 → ν ≠ 0 → (∀ v ∈ V, v ⬝ᵥ v = ν) → Z.card ≤ 5000 →
    (∀ g ∈ s, ∀ v ∈ V, c g v ≠ 0) → ∃ x ∉ Z,
      ∑ g ∈ s, ∑ v ∈ V, c g v * ψ ((g 0 0 * (x ⬝ᵥ x) - 2 * (x ⬝ᵥ v)) / g 1 0) ≠ 0

def QuadraticSumOfSparseIndependence : Prop := SparseQuadraticCharacterIndependence → ExceptionalQuadraticSumNonvanishing

def NonarchimedeanThetaSumNonvanishing : Prop :=
  ∀ (p n s k : ℕ) [Fact p.Prime] (κ : (Fin 3 → ℤ) → ℤ)
    (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (H : Subgroup SL(2, ZMod p)) (F : Type) [Field F] [NumberField F] (φ : F →+* ℂ) (j : F)
    (τ : ℍ) (w : HeightOneSpectrum (𝓞 F)), exceptionalPrimeThreshold ≤ p → admissibleParams p n s k →
    IsTernaryThetaKernel n κ → IsWeilRepresentation ρ → IsExceptionalSLSubgroup H →
    φ j * ModularForm.discriminant τ = ModularForm.E₄ τ ^ 3 → 1 < w.valuation F j →
    w.valuation F (p : F) = 1 → tensorActionSum ρ H (thetaComponent κ τ) ≠ 0

def ThetaSumOfQuadraticSumAndBounds : Prop :=
  ExceptionalQuadraticSumNonvanishing → ThetaEtaTransformationAndExpansion → NonarchimedeanModularValueBound → NonarchimedeanThetaSumNonvanishing

def ExceptionalImageJOrderBoundAtP : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime]
    (w : HeightOneSpectrum (𝓞 F)), W.Δ ≠ 0 → 20 ≤ p → 120 * finrank ℚ F + 1 < p →
    HasExceptionalTorsionImage W p → w.valuation F (p : F) < 1 →
      -(p ^ 2 - 1) * projectiveVanishingOrder w (jInv2 W) ≤ 12 * projectiveVanishingOrder w (p : F)

def JOrderBoundOfThetaInputs : Prop :=
  TruncatedXAdditionLaw → VariableChangePointEquivalence → GeometricTorsionProductIdentity → ThetaTorsionGaloisRealization → ThetaWeightExists → FiniteWeilRepresentation →
    BoundedFundamentalDomainModulus → ExceptionalImageJOrderBoundAtP

def LargeImThetaSumNonvanishing : Prop :=
  ∀ (p n : ℕ) [Fact p.Prime] (κ : (Fin 3 → ℤ) → ℤ)
    (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (H : Subgroup SL(2, ZMod p)) (τ : ℍ), exceptionalPrimeThreshold ≤ p →
    n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19 → IsTernaryThetaKernel n κ → IsWeilRepresentation ρ → ρ (-1) * ρ (-1) = 1 →
    tensorAction ρ (-1) (thetaComponent κ τ) = thetaComponent κ τ → IsExceptionalSLSubgroup H →
    τ ∈ ModularGroup.fd → log p ^ 20 ≤ τ.im → tensorActionSum ρ H (thetaComponent κ τ) ≠ 0

def LargeImThetaSumOfConcentration : Prop := UnaryThetaConcentrationBounds → LargeImThetaSumNonvanishing

def ExceptionalHeightOfThetaBounds : Prop :=
  ThetaWeightExists → FiniteWeilRepresentation → ThetaEtaTransformationAndExpansion → NonarchimedeanModularValueBound → ModularValueGaloisCompatibility → BoundedFundamentalDomainModulus →
    ThetaTorsionGaloisRealization → NonarchimedeanThetaSumNonvanishing → ExceptionalImageJOrderBoundAtP → LargeImThetaSumNonvanishing →
      ExceptionalGroupHeightOrAuxiliary

end ArithmeticResults
