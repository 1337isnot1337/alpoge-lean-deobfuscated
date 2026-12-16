/- Reading edition
Defines NearIndepFixed, NearFixedOfApprox and AlmostSuperadditive, and states without
proof the 14-part SymmetrizationLaws covering swap independence, doubling bounds,
pullback and closure under ⊞₂, ℝ≥0-scaling and 1-Lipschitz MonotoneWithLinearGrowth maps.
-/

import P.ExplicitBounds.P.PrimeBlockTowerApproximation

open scoped NNReal BigOperators
noncomputable section
namespace ArithBounds.Symmetrization
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone

variable {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ}

def IsFreshRenaming (I : Finset CoordSlot) (g : finiteRenamingGroup) : Prop := ∃ K : Finset CoordSlot, Disjoint I K ∧ Renaming g.1 K

def NearIndepFixed (S : PrimeFrameData d n) (I : Finset CoordSlot) (y : A.M.F) (e m : ℝ) : Prop :=
  S.HoldsOutsideExceptions m fun P => ∃ (Γ : Type) (E : SampleDomain → Γ) (w : (A.res P).M.F), Indep E (PrimeCoordinates.restrictTo I) ∧
    (∀ h : finiteRenamingGroup, rename2 h E = E → h • w = w) ∧ dist (A.reduceFiltration P y) w ≤ e

def NearFixedOfApprox (S : PrimeFrameData d n) {σ : Type} [Fintype σ] [DecidableEq σ] (F : σ → IntRandomVariable) (y :
    A.M.F)
    (e p m : ℝ) : Prop :=
  S.HoldsOutsideExceptions m fun P => ∀ E : σ → SampleDomain → ZMod ((P : ℕ) ^ n), NondegenerateModApprox ((P : ℕ) ^ n) F E p →
    ∃ w : (A.res P).M.F, (∀ h : finiteRenamingGroup, (∀ α, rename2 h (E α) = E α) → h • w = w) ∧ dist (A.reduceFiltration P y) w ≤ e

def IndepApproxExists (S : PrimeFrameData d n) {σ : Type} [Fintype σ] [DecidableEq σ] (I : Finset CoordSlot)
    (F : σ → IntRandomVariable) (g : finiteRenamingGroup) (p m : ℝ) : Prop :=
  S.HoldsOutsideExceptions m fun P => ∃ E : σ → SampleDomain → ZMod ((P : ℕ) ^ n), NondegenerateModApprox ((P : ℕ) ^ n) F E p ∧
    Indep (fun ω α => rename2 g⁻¹ (E α) ω) (PrimeCoordinates.restrictTo I)

structure AlmostSuperadditive (S : PrimeFrameData d n) (I : Finset CoordSlot) (Φ : A.M.F → ℝ) (a a' μ : ℝ) : Prop where
  box : ∀ y z : A.M.F, S.IsBoundedFiniteIntegerStep y → S.IsBoundedFiniteIntegerStep z → Φ y + Φ z - μ ≤ Φ (y ⊞₂ z)
  inv : ∀ (g : finiteRenamingGroup) (y : A.M.F), IsFreshRenaming I g → S.IsBoundedFiniteIntegerStep y → Φ y - a' * norm2 y.centerByFirstMoment ≤ Φ (g • y)
  le : ∀ y : A.M.F, S.IsBoundedFiniteIntegerStep y → Φ y ≤ a * norm2 y.centerByFirstMoment

def SwapIndepLaw : Prop :=
  ∀ {Γ : Type} (E : SampleDomain → Γ) (I K K' : Finset CoordSlot) (g : finiteRenamingGroup), Disjoint I (K ∪ K') → Disjoint K' K →
    DependsOn E ((I ∪ K : Finset CoordSlot) : Set CoordSlot) → PrimeCoordinates.isInvolutiveSwap g K K' →
      Indep E (PrimeCoordinates.restrictTo I) →
    Indep (rename2 g E) E ∧ Indep (PrimeCoordinates.pair2 (rename2 g E) E) (PrimeCoordinates.restrictTo I)

def IndepDistEqual : Prop :=
  ∀ {X : Type} [MetricSpace X] [MulAction finiteRenamingGroup X] [IsIsometricSMul finiteRenamingGroup X] {Γ : Type} (E : SampleDomain → Γ)
    (w : X) (g g' : finiteRenamingGroup), (∀ h : finiteRenamingGroup, rename2 h E = E → h • w = w) → Indep (rename2 g E) E →
    Indep (rename2 g' E) E → dist w (g • w) = dist w (g' • w)

def ExistsOrthogonalRenaming : Prop :=
  ∀ {A : ArithmeticModel} (y : A.M.F), A.isFiniteBasic y → ∀ N : Finset CoordSlot, ∃ (g : finiteRenamingGroup)
    (N' : Finset CoordSlot), Disjoint N N' ∧ dist y (g • y) ^ 2 = 2 * norm2 y.centerByFirstMoment ^ 2 ∧
    ∀ {Γ : Type} (E : SampleDomain → Γ), DependsOn E (N : Set CoordSlot) → DependsOn (rename2 g E) (N' : Set CoordSlot)

def DoublingStep : Prop :=
  ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (S : PrimeFrameData d n) (I : Finset CoordSlot) (y : A.M.F) (e m : ℝ),
    S.IsBoundedFiniteIntegerStep y → NearIndepFixed S I y e m → 0 ≤ e → m + 2 * S.degreeErrorBudget < S.candidatePrimes.card →
    ∃ g : finiteRenamingGroup, IsFreshRenaming I g ∧ norm2 (y ⊞₂ g • y).centerByFirstMoment ≤ Real.sqrt 2 * norm2 y.centerByFirstMoment + (4 * e +
        S.stepApproximationError) ∧
      NearIndepFixed S I (y ⊞₂ g • y) (2 * e + S.stepApproximationError) (m + S.degreeErrorBudget)

def IterateDoublingBound : Prop :=
  ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (S : PrimeFrameData d n) (I : Finset CoordSlot) (Φ : A.M.F → ℝ) (a a'
      μ : ℝ),
    AlmostSuperadditive S I Φ a a' μ → 0 ≤ a → 0 ≤ a' → 0 ≤ μ → 0 ≤ S.degreeErrorBudget → ∀ (j : ℕ) (y : A.M.F) (ρ :
        ℕ)
      (D e m : ℝ), A.isFiniteBasic y → LocalModels.IsIntegerStep y ρ → d.D y ≤ D → 2 ^ j * ρ ≤ S.quarterRootScale →
      2 ^ j * (D + 2 * S.degreeEstimateConstant * (S.quarterRootScale : ℝ) ^ 2) ≤ S.cutoffAt → NearIndepFixed S I y
          e m → 0 ≤ e →
      m + 2 * j * S.degreeErrorBudget < S.candidatePrimes.card →
      Φ y ≤ (a / Real.sqrt 2 ^ j + 2 * a') * norm2 y.centerByFirstMoment + 4 * j * (a + 2 * a') * (e +
          S.stepApproximationError) + μ

def NearIndepMono : Prop :=
  ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (S : PrimeFrameData d n) (I : Finset CoordSlot) (y : A.M.F) (e m e' m'
      : ℝ),
    NearIndepFixed S I y e m → e ≤ e' → m ≤ m' → NearIndepFixed S I y e' m'

def ExistsIndepModApprox : Prop :=
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q] (V : σ → IntRandomVariable) (I I' : Finset
      CoordSlot)
    (E₀ : σ → SampleDomain → ZMod q) (p : ℝ), (∀ α, DependsOn (V α) (I' : Set CoordSlot)) → Disjoint I I' →
    NondegenerateModApprox q V E₀ p →
      ∃ E : σ → SampleDomain → ZMod q, NondegenerateModApprox q V E p ∧ Indep (fun ω α => E α ω) (PrimeCoordinates.restrictTo I)

def NearIndepOfApprox : Prop :=
  ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (S : PrimeFrameData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
    (I : Finset CoordSlot) (F : σ → IntRandomVariable) (g : finiteRenamingGroup) (y : A.M.F) (e p m m' : ℝ), NearFixedOfApprox S F y e p m
        →
    IndepApproxExists S I F g p m' → NearIndepFixed S I (g⁻¹ • y) e (m + m')

def NearFixedPullback : Prop :=
  ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (S : PrimeFrameData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
    {τ : Type} [Fintype τ] [DecidableEq τ] (F : σ → IntRandomVariable) (Z : τ → IntRandomVariable) (w :
        TowerApproximation2.ResidueFamily A n τ) (y : A.M.F)
      (e p m m' : ℝ) (Φ : ∀ P : Nat.Primes, (σ → ZMod ((P : ℕ) ^ n)) →+ (τ → ZMod ((P : ℕ) ^ n))),
    TowerApproximation2.approximatesResidues S Z w y e p m → TowerApproximation2.renamingEquivariant S w → S.HoldsOutsideExceptions m'
        (fun P => Function.Surjective (Φ P) ∧
      ∀ ω, Φ P (fun α => (F α ω : ZMod ((P : ℕ) ^ n))) = fun β => (Z β ω : ZMod ((P : ℕ) ^ n))) →
    NearFixedOfApprox S F y e p (m + m')

def NearFixedAdd : Prop :=
  ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (S : PrimeFrameData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
    (F : σ → IntRandomVariable) (y y' : A.M.F) (e e' p m m' : ℝ), NearFixedOfApprox S F y e p m → NearFixedOfApprox S F y' e' p
        m' →
    S.IsBoundedFiniteIntegerStep y → S.IsBoundedFiniteIntegerStep y' → NearFixedOfApprox S F (y ⊞₂ y') (e + e' + S.stepApproximationError) p (m + m' +
        S.degreeErrorBudget)

def NearFixedSmul : Prop :=
  ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (S : PrimeFrameData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
    (F : σ → IntRandomVariable) (y : A.M.F) (e p m : ℝ) (ξ : ℝ≥0), NearFixedOfApprox S F y e p m →
    NearFixedOfApprox S F (ξ • y) (ξ * e) p m

def NearFixedOfDist : Prop :=
  ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (S : PrimeFrameData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
    (F : σ → IntRandomVariable) (y y' : A.M.F) (e e' p m : ℝ), NearFixedOfApprox S F y e p m → dist y' y ≤ e' →
    NearFixedOfApprox S F y' (e + e') p m

def NearFixedMono : Prop :=
  ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (S : PrimeFrameData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
    (F : σ → IntRandomVariable) (y : A.M.F) (e p m e' p' m' : ℝ), NearFixedOfApprox S F y e p m → e ≤ e' → p' ≤ p → m
        ≤ m' →
    NearFixedOfApprox S F y e' p' m'

def NearFixedComp : Prop :=
  ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (S : PrimeFrameData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
    (F : σ → IntRandomVariable) (y : A.M.F) (e p m : ℝ) (φ : ℝ → ℝ) (hφ : AuxiliaryTheory.Filtration2.MonotoneWithLinearGrowth φ), LipschitzWith 1
        φ →
    NearFixedOfApprox S F y e p m → NearFixedOfApprox S F (AuxiliaryTheory.Filtration2.comp φ hφ y) e p m

def SymmetrizationLaws : Prop :=
  SwapIndepLaw ∧ IndepDistEqual ∧ ExistsOrthogonalRenaming ∧ DoublingStep ∧ IterateDoublingBound ∧ NearIndepMono ∧
    ExistsIndepModApprox ∧ NearIndepOfApprox ∧ NearFixedPullback ∧ NearFixedAdd ∧ NearFixedSmul ∧ NearFixedOfDist ∧
    NearFixedMono ∧ NearFixedComp

end ArithBounds.Symmetrization
