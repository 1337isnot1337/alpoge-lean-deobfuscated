/- Reading edition
Defines hypotheses about q-expansions of theta-kernel Weil representation sums, modular
forms from slash-compatible families, nonarchimedean places with roots of unity, and
cyclotomic reduction, and an implication combining them.
-/

module
public import P.Consequences.T.ThetaShellNonvanishingReductions

@[expose] public section

namespace ArithmeticResults

open StatementData IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups ModularForm Classical

def ThetaKernelQExpansionData : Prop :=
  ∀ (p n s k : ℕ) [Fact p.Prime] (κ : (Fin 3 → ℤ) → ℤ)
    (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (S : Finset SL(2, ZMod p))
    (γ : SL(2, ZMod p)), ThetaEtaTransformationAndExpansion → 20 ≤ p → admissibleParams p n s k → IsTernaryThetaKernel n κ →
    IsWeilRepresentation ρ → ∃ c : ℕ → (Fin 3 → ZMod p) → ℂ,
      (∀ (τ : ℍ) x, HasSum (fun m => c m x * Function.Periodic.qParam p τ ^ m)
        (∑ h ∈ S, tensorAction ρ (h * γ) (etaTwist κ s τ) x)) ∧
      (∀ m x, (p : ℂ) ^ 6 * c m x ∈ cyclotomicIntegers p) ∧
      (∀ m x, m < (n + p * s) / 24 → c m x = 0) ∧
      ∀ x, c ((n + p * s) / 24) x =
        ∑ h ∈ S, tensorAction ρ (h * γ) (fun y => (thetaShellSum n κ y : ℂ)) x

def ModularFormFromSlashFamily : Prop :=
  ∀ (N : ℕ) (k : ℤ) (f : SL(2, ℤ) → ℍ → ℂ) (c : SL(2, ℤ) → ℕ → ℂ), 1 ≤ N →
    (∀ γ (τ : ℍ), HasSum (fun m => c γ m * Function.Periodic.qParam N τ ^ m) (f γ τ)) →
    (∀ γ δ : SL(2, ℤ), f γ ∣[k] δ = f (γ * δ)) → (∀ γ ∈ CongruenceSubgroup.Gamma N, f γ = f 1) →
    ∃ g : ModularForm (CongruenceSubgroup.Gamma N) k, ⇑g = f 1 ∧ ∀ γ : SL(2, ℤ),
      AnalyticAt ℂ (cuspFunction N ((g : ℍ → ℂ) ∣[k] γ)) 0 ∧
        qExpansion N ((g : ℍ → ℂ) ∣[k] γ) = PowerSeries.mk (c γ)

def ExistsPlaceExtensionWithRoots : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (φ : F →+* ℂ) (w : HeightOneSpectrum (𝓞 F)) (M : ℕ),
    1 ≤ M → ∃ (L : Subfield ℂ) (v : AbsoluteValue L ℝ), IsNonarchimedean v ∧
      (∀ a : F, φ a ∈ L) ∧ (∀ z : ℂ, z ^ M = 1 → z ∈ L) ∧
      (∀ b : L, IsIntegral ℤ (b : ℂ) → v b ≤ 1) ∧
      ∀ (a : F) (b : L), (b : ℂ) = φ a →
        (1 < w.valuation F a → 1 < v b) ∧ (w.valuation F a = 1 → v b = 1)

def NonarchimedeanRootUnityCombination : Prop :=
  ∀ (L : Type) [Field L] (v : AbsoluteValue L ℝ) (ι X : Type) [Fintype ι] [Fintype X]
    (u : ι → X → L) (M : ℕ) (ζ : L), IsNonarchimedean v → IsPrimitiveRoot ζ M → v M = 1 →
    Fintype.card ι * Fintype.card X < M → (∀ i x, v (u i x) ≤ 1) → (∀ i, ∃ x, v (u i x) = 1) →
    ∃ e : X → ℕ, ∀ i, v (∑ x, ζ ^ e x * u i x) = 1

def CyclotomicReductionCharacter : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (L : Subfield ℂ) (v : AbsoluteValue L ℝ), IsNonarchimedean v →
    (∀ b : cyclotomicIntegers p, (b : ℂ) ∈ L) → (∀ b : L, IsIntegral ℤ (b : ℂ) → v b ≤ 1) →
    ∃ (K : Type) (_ : Field K) (χ : cyclotomicIntegers p →+* K), ∀ (b : cyclotomicIntegers p) (c : L),
      (b : ℂ) = c → (χ b = 0 ↔ v c < 1)

def ThetaInputsImplyConclusion : Prop :=
  ThetaKernelQExpansionData → ModularFormFromSlashFamily → ExistsPlaceExtensionWithRoots → NonarchimedeanRootUnityCombination → CyclotomicReductionCharacter →
    ThetaShellCriterionReduction

end ArithmeticResults
