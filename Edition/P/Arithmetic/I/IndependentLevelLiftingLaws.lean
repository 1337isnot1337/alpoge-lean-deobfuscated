/- Reading edition
Defines laws for independent renamings, displacement, iterated level lifting, and
preservation of near-fixed approximations under algebraic operations and Lipschitz
composition.
-/

import P.Arithmetic.I.IndependentLevelApproximations

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.HasBoundedFibers
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone ArithmeticCore.E.DegreeCompatible

def IndepRename : Prop :=
  ∀ {Γ : Type} (E : SampleDomain → Γ) (I K K' : Finset CoordSlot) (g : finiteRenamingGroup), Disjoint I (K ∪ K') → Disjoint K' K →
    DependsOn E ((I ∪ K : Finset CoordSlot) : Set CoordSlot) → PrimeCoordinates.isInvolutiveSwap g K K' →
        Indep E (PrimeCoordinates.restrictTo I) →
    Indep (rename2 g E) E ∧ Indep (PrimeCoordinates.pair2 (rename2 g E) E) (PrimeCoordinates.restrictTo I)

def IndepDisplacement : Prop :=
  ∀ {X : Type} [MetricSpace X] [MulAction finiteRenamingGroup X] [IsIsometricSMul finiteRenamingGroup X] {Γ : Type} (E : SampleDomain → Γ)
      (w : X) (g g' : finiteRenamingGroup),
    (∀ h : finiteRenamingGroup, rename2 h E = E → h • w = w) → Indep (rename2 g E) E → Indep (rename2 g' E) E → dist w (g • w) =
        dist w (g' • w)

def DisjointMove : Prop :=
  ∀ {A : ArithmeticModel} (y : A.M.F), A.isFiniteBasic y → ∀ N : Finset CoordSlot, ∃ (g : finiteRenamingGroup) (N' : Finset CoordSlot),
      Disjoint N N' ∧
    dist y (g • y) ^ 2 = 2 * norm2 y.centerByFirstMoment ^ 2 ∧
    ∀ {Γ : Type} (E : SampleDomain → Γ), DependsOn E (N : Set CoordSlot) → DependsOn (rename2 g E) (N' : Set CoordSlot)

def LevelStepLifting2 : Prop :=
  ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (S : PrimePowerApproximationData d n) (I : Finset CoordSlot) (y : A.M.F) (e m : ℝ),
    S.ActiveKeysBounded y → HasIndependentInvariantApprox S I y e m → 0 ≤ e → m + 2 * S.levelBounds3 < S.W.card →
    ∃ g : finiteRenamingGroup, IsRenamingAwayFrom I g ∧ norm2 (y ⊞₂ g • y).centerByFirstMoment ≤ Real.sqrt 2 * norm2 y.centerByFirstMoment + (4 * e + S.translateWitt) ∧
      HasIndependentInvariantApprox S I (y ⊞₂ g • y) (2 * e + S.translateWitt) (m + S.levelBounds3)

def IteratedLevelLifting : Prop :=
  ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (S : PrimePowerApproximationData d n) (I : Finset CoordSlot) (Φ : A.M.F → ℝ) (a a' μ : ℝ),
    FunctionalBounds S I Φ a a' μ → 0 ≤ a → 0 ≤ a' → 0 ≤ μ → 0 ≤ S.levelBounds3 →
    ∀ (j : ℕ) (y : A.M.F) (ρ : ℕ) (D e m : ℝ), A.isFiniteBasic y → LocalModels.IsIntegerStep y ρ → d.D y ≤ D →
        2 ^ j * ρ ≤ S.depth5 →
      2 ^ j * (D + 2 * S.c₀ * (S.depth5 : ℝ) ^ 2) ≤ S.Db → HasIndependentInvariantApprox S I y e m → 0 ≤ e →
          m + 2 * j * S.levelBounds3 < S.W.card →
      Φ y ≤ (a / Real.sqrt 2 ^ j + 2 * a') * norm2 y.centerByFirstMoment + 4 * j * (a + 2 * a') * (e + S.translateWitt) + μ

def LevelIndexMono : Prop :=
  ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (S : PrimePowerApproximationData d n) (I : Finset CoordSlot) (y : A.M.F) (e m e' m' : ℝ),
    HasIndependentInvariantApprox S I y e m → e ≤ e' → m ≤ m' → HasIndependentInvariantApprox S I y e' m'

def IndependentApproximation : Prop :=
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q] (V : σ → IntegerObservable) (I I' : Finset CoordSlot)
      (E₀ : σ → SampleDomain → ZMod q)
    (p : ℝ), (∀ α, DependsOn (V α) (I' : Set CoordSlot)) → Disjoint I I' → ModApprox q V E₀ p →
    ∃ E : σ → SampleDomain → ZMod q, ModApprox q V E p ∧ Indep (fun ω α => E α ω) (PrimeCoordinates.restrictTo I)

def InverseActionTransfer : Prop :=
  ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (S : PrimePowerApproximationData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (I : Finset CoordSlot) (F : σ → IntegerObservable)
    (g : finiteRenamingGroup) (y : A.M.F) (e p m m' : ℝ), HasModApproxInvariantApprox S F y e p m → GridBoundary S I F g p m' →
        HasIndependentInvariantApprox S I (g⁻¹ • y) e (m + m')

def NearFixedTransform : Prop :=
  ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (S : PrimePowerApproximationData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      {τ : Type} [Fintype τ] [DecidableEq τ]
    (F : σ → IntegerObservable) (Z : τ → IntegerObservable) (w : PrimewiseCoordinateMap A n τ) (y : A.M.F) (e p m m' : ℝ)
    (Φ : ∀ P : Nat.Primes, (σ → ZMod ((P : ℕ) ^ n)) →+ (τ → ZMod ((P : ℕ) ^ n))),
    ApproximatesOnMostPrimes S Z w y e p m → IsEquivariant S w →
    S.ForMostGoodPrimes m' (fun P => Function.Surjective (Φ P) ∧
      ∀ ω, Φ P (fun α => (F α ω : ZMod ((P : ℕ) ^ n))) = fun β => (Z β ω : ZMod ((P : ℕ) ^ n))) →
    HasModApproxInvariantApprox S F y e p (m + m')

def NearFixedPair : Prop :=
  ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (S : PrimePowerApproximationData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (F : σ → IntegerObservable) (y y' : A.M.F)
    (e e' p m m' : ℝ), HasModApproxInvariantApprox S F y e p m → HasModApproxInvariantApprox S F y' e' p m' → S.ActiveKeysBounded y → S.ActiveKeysBounded y' →
    HasModApproxInvariantApprox S F (y ⊞₂ y') (e + e' + S.translateWitt) p (m + m' + S.levelBounds3)

def NearFixedOfApproxSmul : Prop :=
  ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (S : PrimePowerApproximationData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (F : σ → IntegerObservable) (y : A.M.F)
    (e p m : ℝ) (ξ : ℝ≥0), HasModApproxInvariantApprox S F y e p m → HasModApproxInvariantApprox S F (ξ • y) (ξ * e) p m

def NearFixedOfApproxDist : Prop :=
  ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (S : PrimePowerApproximationData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (F : σ → IntegerObservable) (y y' : A.M.F)
    (e e' p m : ℝ), HasModApproxInvariantApprox S F y e p m → dist y' y ≤ e' → HasModApproxInvariantApprox S F y' (e + e') p m

def NearFixedOfApproxMono : Prop :=
  ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (S : PrimePowerApproximationData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (F : σ → IntegerObservable) (y : A.M.F)
    (e p m e' p' m' : ℝ), HasModApproxInvariantApprox S F y e p m → e ≤ e' → p' ≤ p → m ≤ m' → HasModApproxInvariantApprox S F y e' p' m'

def NearFixedOfApproxLipschitzComp : Prop :=
  ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (S : PrimePowerApproximationData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (F : σ → IntegerObservable) (y : A.M.F)
    (e p m : ℝ) (φ : ℝ → ℝ) (hφ : AuxiliaryTheory.Filtration2.MonotoneWithLinearGrowth φ), LipschitzWith 1 φ →
    HasModApproxInvariantApprox S F y e p m → HasModApproxInvariantApprox S F (AuxiliaryTheory.Filtration2.comp φ hφ y) e p m

def IndependentRenamingLaws : Prop :=
  IndepRename ∧ IndepDisplacement ∧ DisjointMove ∧ LevelStepLifting2 ∧ IteratedLevelLifting ∧ LevelIndexMono ∧
  IndependentApproximation ∧ InverseActionTransfer ∧ NearFixedTransform ∧ NearFixedPair ∧ NearFixedOfApproxSmul ∧ NearFixedOfApproxDist ∧ NearFixedOfApproxMono ∧
      NearFixedOfApproxLipschitzComp

end ArithmeticCore.E.HasBoundedFibers
