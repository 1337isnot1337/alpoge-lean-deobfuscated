/- Reading edition
Truncates a scaling record to a chosen depth while preserving its other fields, defines
cross energy and distance between weight families, and introduces realization systems
producing equivariant fixed outputs from admissible inputs.
-/

module

public import P.ZeroEstimates.V.VanishingLiftScaleWitnesses
public import P.ZeroEstimates.W.WeightPairingNormEstimates
public import P.ZeroEstimates.C.ComponentStatementsForMainAssembly

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def InfiniteDepthScaling.depth (sc : InfiniteDepthScaling) (m : ℕ) : InfiniteDepthScaling where
  ω := sc.ω
  n := max 1 (min m sc.n)
  T := sc.T
  e := sc.e
  τ := sc.τ
  G := sc.G
  lo := sc.lo
  Y := sc.Y
  bounded2 := sc.bounded2
  one_le_n := le_max_left _ _
  depthBound2 := by
    rcases le_or_gt 0 (Real.log sc.Y) with h | h
    · calc ((max 1 (min m sc.n) : ℕ) : ℝ) * Real.log sc.Y ≤ (sc.n : ℝ) * Real.log sc.Y := by
            apply mul_le_mul_of_nonneg_right _ h
            exact_mod_cast max_le sc.one_le_n (min_le_right _ _)
        _ ≤ sc.T := sc.depthBound2
    · have h0 : ((max 1 (min m sc.n) : ℕ) : ℝ) * Real.log sc.Y ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) h.le
      linarith [sc.hundred_le_T]
  hundred_le_T := sc.hundred_le_T
  threshold_le_half := sc.threshold_le_half
  tPowInvPos := sc.tPowInvPos
  power_bound := sc.power_bound
  tauPos := sc.tauPos
  tauBound2 := sc.tauBound2
  lambdaLe := sc.lambdaLe

theorem InfiniteDepthScaling.depth_n_of_bounds {sc : InfiniteDepthScaling} {m : ℕ} (h1 : 1 ≤ m) (h2 : m ≤ sc.n) : (InfiniteDepthScaling.depth sc m).n = m := by
  show max 1 (min m sc.n) = m
  rw [min_eq_left h2, max_eq_right h1]

theorem InfiniteDepthScaling.depth_fields_eq (sc : InfiniteDepthScaling) (m : ℕ) :
    (InfiniteDepthScaling.depth sc m).ω = sc.ω ∧ (InfiniteDepthScaling.depth sc m).T = sc.T ∧ (InfiniteDepthScaling.depth sc m).e = sc.e ∧
      (InfiniteDepthScaling.depth sc m).τ = sc.τ ∧ (InfiniteDepthScaling.depth sc m).G = sc.G ∧ (InfiniteDepthScaling.depth sc m).lo = sc.lo ∧
      (InfiniteDepthScaling.depth sc m).Y = sc.Y :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

abbrev GaloisWeightFamily (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : Type := (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0

def GaloisWeightFamily.On2 (g : ExtendedGridPoint) (m : ℕ) (a : GaloisWeightFamily L) : Prop :=
  ∀ τ, IsDecreasingProfile m (a τ) ∧ g.IsBandConstant (a τ) ∧ ∀ k μ, a τ k μ ≤ 1

def totalCrossEnergy (m : ℕ) (a a' : GaloisWeightFamily L) : ℝ := ∑ τ, crossEnergy m (a τ) (a' τ)

def totalWeightSum (m : ℕ) (a : GaloisWeightFamily L) : ℝ := ∑ τ, totalWeight5 m (a τ)

def energyDistanceSq (m : ℕ) (a a' : GaloisWeightFamily L) : ℝ := totalCrossEnergy m a a + totalCrossEnergy m a' a' - 2 * totalCrossEnergy m a a'

def ShiftChainCondition (w : Quantitative2.Setup2 L) (sc : InfiniteDepthScaling) (c : ℕ) (B : ℝ) (m : ℕ) (a : GaloisWeightFamily L) : Prop :=
  1 ≤ m ∧ m ≤ sc.n ∧ ∃ g : ExtendedGridPoint, w.HasBalancedWitness c sc g ∧ g.β * sc.T ≤ B ∧ GaloisWeightFamily.On2 g m a

def IsAdmissibleExtension (w : Quantitative2.Setup2 L) (sc : InfiniteDepthScaling) (m q : ℕ) : Prop :=
  sc.Y ^ m * sc.lo ≤ q ∧ (Fintype.card w.D : ℝ) * Real.log q ≤ sc.T

structure RealizationSystem (w : Quantitative2.Setup2 L) (sc : InfiniteDepthScaling) (c : ℕ) (B : ℝ) where
  evalOrZero : GaloisWeightFamily L → (q : ℕ) → [NeZero q] → (SampleDomain → ResidueVector w.D q) → w.W.M.F
  eqv : ∀ {m q : ℕ} [NeZero q] {a : GaloisWeightFamily L}, ShiftChainCondition w sc c B m a → IsAdmissibleExtension w sc m q → Eqv (evalOrZero a q)
  outputNode : ∀ {m q : ℕ} [NeZero q] {a : GaloisWeightFamily L} (X : SampleDomain → ResidueVector w.D q), ShiftChainCondition w sc c B m a → IsAdmissibleExtension w sc m q →
    Uniform2 X → InFixedPolar (evalOrZero a q X)
  fix : ∀ {m q : ℕ} [NeZero q] {a : GaloisWeightFamily L} (X : SampleDomain → ResidueVector w.D q), ShiftChainCondition w sc c B m a → IsAdmissibleExtension w sc m q →
    Uniform2 X → Invariant2 X (evalOrZero a q X)
  approx : ∀ {m q : ℕ} [NeZero q] {a : GaloisWeightFamily L} (X : SampleDomain → ResidueVector w.D q), ShiftChainCondition w sc c B m a → IsAdmissibleExtension w sc m q →
    Uniform2 X → w.PathApproximation (evalOrZero a q X) sc.G sc.G (sc.e / sc.T ^ 2)
  zero : ∀ (q : ℕ) [NeZero q] (X : SampleDomain → ResidueVector w.D q), evalOrZero 0 q X = 0
  hApproximation8 : ∀ {ν : Type} [Fintype ν] [DecidableEq ν] (m : ℕ) (a : ν → GaloisWeightFamily L) (q : ν → ℕ) [∀ i, NeZero (q i)]
    (X : ∀ i, SampleDomain → ResidueVector w.D (q i)) (κ : ν → ℝ≥0), (Fintype.card ν : ℝ) ≤ sc.T →
    (∀ i, ShiftChainCondition w sc c B m (a i)) → (∀ i, IsAdmissibleExtension w sc m (q i)) → (∀ i, Uniform2 (X i)) → (∀ i, κ i ≤ 1) →
    w.IsGoodCombinedPoint (InfiniteDepthScaling.depth sc m) (fun p => κ p.1 • a p.1 p.2) (fun i => w.galoisIntegerLift 1 (X i))
      (coneSum Finset.univ fun i => κ i • evalOrZero (a i) (q i) (X i))

end ZetaTheory
