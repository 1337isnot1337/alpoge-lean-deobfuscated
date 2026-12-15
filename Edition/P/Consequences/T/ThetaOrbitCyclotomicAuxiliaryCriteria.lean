/- Reading edition
Defines conditions under which a nonzero coordinate of a subgroup sum of theta transforms
yields a cyclotomic auxiliary value and records two related reductions.
-/

module
public import P.Consequences.T.TorsionImageHeightOrAuxiliaryCriteria
public import P.Consequences.S.SplitCartanThetaAndHeightCriteria

@[expose] public section

namespace ArithmeticResults

open StatementData IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups ModularForm Classical

def CyclotomicAuxiliaryOfThetaOrbit : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p n s k : ℕ) [Fact p.Prime]
    (κ : (Fin 3 → ℤ) → ℤ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (ι : AlgebraicClosure F →+* ℂ) (τ : ℍ) (μ : ℂ) (e : (Fin 2 → ZMod p) →+ GeometricPoints W)
    (f : (Fin 3 → ZMod p) → AlgebraicClosure F) (ζ : AlgebraicClosure F)
    (H : Subgroup SL(2, ZMod p)) (x : Fin 3 → ZMod p),
    W.Δ ≠ 0 → hugePrimeThreshold ≤ p → admissibleParams p n s k → IsTernaryThetaKernel n κ → IsWeilRepresentation ρ →
    IsScaledEisensteinPair (ι (algebraMap F _ W.c₄)) (ι (algebraMap F _ W.c₆)) τ μ → IsTorsionBasis W p e →
    (∀ x, ι (f x) = μ ^ k * etaTwist κ s τ x) → ι ζ = ZMod.stdAddChar (1 : ZMod p) →
    (∀ σ, ∃ (t : ZMod p) (g : SL(2, ZMod p)), σ ζ = ζ ^ t.val ∧
      (∀ a, galoisAction W σ (e a) = e (![a 0, t * a 1] ᵥ* g.1)) ∧
      ∀ x, ι (σ (f x)) = tensorAction ρ g (fun y => ι (f y)) x) →
    (∀ (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (g : SL(2, ZMod p)),
      (∀ a, galoisAction W σ (e a) = e (a ᵥ* g.1)) → g ∈ H) →
    tensorActionSum ρ H (thetaComponent κ τ) x ≠ 0 → HasCyclotomicAuxiliaryValue W p k

def ModularInputsToThetaAuxiliary : Prop :=
  ThetaEtaTransformationAndExpansion → NonarchimedeanModularValueBound → ModularValueGaloisCompatibility → BoundedFundamentalDomainModulus → CyclotomicAuxiliaryOfThetaOrbit

def ThetaRealizationAuxiliaryReduction : Prop := ThetaTorsionGaloisCompatibility → CyclotomicAuxiliaryOfThetaOrbit → CyclotomicOrSplitThetaVanishing

end ArithmeticResults
