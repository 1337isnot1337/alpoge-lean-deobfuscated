/- Reading edition
States propositions about near invariance relative to a fixed coordinate set, how
independent translates and box sums improve invariance by √2, and implications iterating
this into weight bounds.
-/

import P.NumberFields.L.LiftCalculusForMonomialRowsPart2

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone
open AuxiliaryTheory.PrimeCoordinates (pair2 restrictTo)
open ArithmeticCore.E (IntegerObservable ModApprox)

def CancelsOnSteps (I₀ : Finset CoordSlot) (g : finiteRenamingGroup) : Prop := rename2 g (restrictTo I₀) = restrictTo I₀

namespace IntervalDimensionModel
variable {A : LocalExpansionData} {n : ℕ} (S : IntervalDimensionModel A n) {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜]
def relativeNearInvariant (I₀ I : Finset CoordSlot) (y : A.M.F) (δ e m : ℝ) : Prop :=
  S.ForMostGoodPrimes m fun P => ∃ (Γ : Type) (E : SampleDomain → Γ) (x : (A.upper_companion P).M.F), Indep E (restrictTo I) ∧
    (∀ h : finiteRenamingGroup, CancelsOnSteps I₀ h → rename2 h E = E → h • x = x) ∧
    (∀ g : finiteRenamingGroup, CancelsOnSteps I₀ g → Indep (rename2 g E) (pair2 E (restrictTo I₀)) → dist x (g • x) ≤ δ) ∧ dist (A.reduceFiltration P y) x ≤ e
def relativeTranslateIndependent (I₀ I : Finset CoordSlot) (F : 𝒜 → IntegerObservable) (g : finiteRenamingGroup) (p m : ℝ) : Prop :=
  S.ForMostGoodPrimes m fun P => ∃ E : PrimePowerApproximation A n P 𝒜, ModApprox ((P.1 : ℕ) ^ n) F E p ∧ ∃ (Γ : Type) (V : SampleDomain → Γ), Indep V (restrictTo I) ∧
    ∀ h : finiteRenamingGroup, CancelsOnSteps I₀ h → rename2 h V = V → ∀ α, rename2 h (rename2 g (E α)) = rename2 g (E α)
end IntervalDimensionModel

def splitDoubledWeights {R 𝒮 𝒜 σ : Type} [Zero R] (w : σ → 𝒮 ⊕ 𝒜 → R) : σ ⊕ σ → 𝒮 ⊕ 𝒜 ⊕ 𝒜 → R
  | .inl α => Sum.elim (w α ∘ .inl) (Sum.elim (w α ∘ .inr) 0)
  | .inr α => Sum.elim (w α ∘ .inl) (Sum.elim 0 (w α ∘ .inr))

def translateIndepTransfer : Prop := ∀ {Γ : Type} (E : SampleDomain → Γ) (I K K' : Finset CoordSlot) (g : finiteRenamingGroup), Disjoint I (K ∪ K') → Disjoint K' K →
  DependsOn E ((I ∪ K : Finset CoordSlot) : Set CoordSlot) → PrimeCoordinates.isInvolutiveSwap g K K' → Indep E (restrictTo I) →
  CancelsOnSteps I g ∧ Indep (rename2 g E) (restrictTo (I ∪ K))
def ModApproxDisjointSupport : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q] (V : σ → IntegerObservable) (I I' : Finset CoordSlot)
  (E₀ : σ → SampleDomain → ZMod q) (p : ℝ), (∀ α, DependsOn (V α) (I' : Set CoordSlot)) → Disjoint I I' → ModApprox q V E₀ p →
  ∃ (E : σ → SampleDomain → ZMod q) (J : Finset CoordSlot), ModApprox q V E p ∧ Disjoint I J ∧ ∀ α, DependsOn (E α) (J : Set CoordSlot)
def nearFixedToRelativeInvariant : Prop := ∀ {A : LocalExpansionData} {n : ℕ} (S : IntervalDimensionModel A n) {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (F : 𝒜 → IntegerObservable)
  (I₀ I : Finset CoordSlot) (g : finiteRenamingGroup) (y : A.M.F) (e p m m' : ℝ), S.HasModApproxInvariantApprox F y e p m → S.relativeTranslateIndependent I₀ I F g p m' →
  S.relativeNearInvariant I₀ I (g • y) (2 * (norm2 y.centerByFirstMoment + e)) e (m + m')
def relativeBoxInvariance : Prop := ∀ {K : Type} [Field K] (W : EquivariantModel K) {Γ : Type} (E : SampleDomain → Γ) (I₀ : Finset CoordSlot) (x : W.M.F)
  (δ : ℝ), Indep E (restrictTo I₀) → (∀ h : finiteRenamingGroup, CancelsOnSteps I₀ h → rename2 h E = E → h • x = x) →
  (∀ g : finiteRenamingGroup, CancelsOnSteps I₀ g → Indep (rename2 g E) (pair2 E (restrictTo I₀)) → dist x (g • x) ≤ δ) →
  (∀ h : finiteRenamingGroup, CancelsOnSteps I₀ h → dist x (h • x) ≤ 2 * δ) ∧ ∀ g g' : finiteRenamingGroup, CancelsOnSteps I₀ g → CancelsOnSteps I₀ g' →
    Indep (rename2 g E) (pair2 E (restrictTo I₀)) → Indep (rename2 g' (pair2 (rename2 g E) E)) (pair2 (pair2 (rename2 g E) E) (restrictTo I₀)) →
    dist (x ⊞₂ g • x) (g' • (x ⊞₂ g • x)) ≤ √2 * δ
def relativeInvarianceImprovement : Prop := ∀ {A : LocalExpansionData} {n : ℕ} (S : IntervalDimensionModel A n) (I₀ I : Finset CoordSlot) (y : A.M.F) (δ e m : ℝ), I₀ ⊆ I →
  S.ActiveKeysBounded y → S.relativeNearInvariant I₀ I y δ e m →
  (∃ g : finiteRenamingGroup, E.HasBoundedFibers.IsRenamingAwayFrom I g ∧ S.relativeNearInvariant I₀ I (y ⊞₂ g • y) (√2 * δ) (2 * e + S.translateWitt) (m + S.levelBounds3)) ∧
  (m + S.levelBounds3 < S.card → ∀ h : finiteRenamingGroup, CancelsOnSteps I₀ h → dist y (h • y) ≤ 2 * δ + 2 * e + S.translateWitt)
def IteratedLiftingWithRetainedIndices : Prop := ∀ {A : LocalExpansionData} {n : ℕ} (S : IntervalDimensionModel A n) (I₀ I : Finset CoordSlot) (Φ : A.M.F → ℝ) {j₀ : ℕ}
  (h : Fin j₀ → finiteRenamingGroup) (a₀ a₁ a' μ : ℝ), I₀ ⊆ I → (∀ l, CancelsOnSteps I₀ (h l)) → S.WittWeightAtLeast I Φ h a₀ a₁ a' μ → 0 ≤ a₀ → 0 ≤ a₁ → 0 ≤ a' →
  0 ≤ μ → ∀ (j : ℕ) (y : A.M.F) (ρ : ℕ) (D δ e m : ℝ), A.AdmissibleData ρ D y → 2 ^ j * ρ ≤ S.depth5 → 2 ^ j * (D + S.sizeLogCost) ≤ S.Db →
  S.relativeNearInvariant I₀ I y δ e m → 0 ≤ δ → 0 ≤ e → m + (j + 1) * S.levelBounds3 < S.card →
  Φ y ≤ (a₀ + j * a') * norm2 y.centerByFirstMoment + a₁ * (2 * δ / √2 ^ j + 2 * (e + S.translateWitt)) + μ

def nearFixedRelativeStep : Prop := ForMostGoodPrimesLawsHold → nearFixedToRelativeInvariant
def boxInvarianceStep : Prop := translateIndepTransfer → relativeBoxInvariance
def invarianceImprovementStep : Prop := ForMostGoodPrimesLawsHold → HeightTransfer2 → translateIndepTransfer → relativeBoxInvariance → relativeInvarianceImprovement
def weightBoundIterationStep : Prop := HeightTransfer2 → relativeInvarianceImprovement → IteratedLiftingWithRetainedIndices

end ArithmeticCore.NumberFields.SlopeEstimates
