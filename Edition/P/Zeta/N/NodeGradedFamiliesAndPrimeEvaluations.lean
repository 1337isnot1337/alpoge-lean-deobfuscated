/- Reading edition
Constructs grid weight sums, prefix and suffix coordinate profiles, node-indexed graded
families from vanishing weights, prime-guarded local cone and saturated evaluations, and
coordinate-slice restrictions for modular input arrays.
-/

module
public import P.Zeta.C.CellIndicatorProfiles
public import P.Zeta.W.WeightedPushedFamilyValuation
public import P.Zeta.B.BoundedShiftInterpolationProfiles
public import P.Zeta.F.FrameGramDefinitions

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.Full2
open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZetaTheory.ProjectiveLineShells ZetaTheory.Filter

open Classical in
def gridWeightSum (g : ExtendedGridPoint) (f : ℕ → ℕ) : ℝ → ℕ := fun μ =>
  ∑ i ∈ Finset.range g.K, if μ ∈ g.schemeTensor i then f i else 0

def rootNodeWeight (k : ℕ) : IntegralProjectivePoint → ℝ≥0
  | none => k
  | some _ => 0

def singleWeightNodeFamily {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {a : ℕ → ℝ → ℝ≥0} {q : ℕ} [NeZero q] (m k : ℕ)
    (J : w.VanishingWeights sc q a) (q' : ℕ) [NeZero q'] (ϖ : ℝ≥0) (R : ℕ) : StructuralData w (Unit × Fin (m + 1) → ZMod q') :=
  combineNodes ϖ R fun v => GradedFlag.pushNodeFamily (fun _ : Unit × Fin (m + 1) => q') v (rootNodeWeight k v)
    (GradedFlag.weightedStackFamily (Q := fun _ : Unit × Fin (m + 1) => q) (rootNodeWeight k v) fun _ => J)

def hkLe4 {w : ZeroEstimates.Setup2} (n : ℕ) (ϖ : ℝ≥0) (m k : ℕ) (g : ExtendedGridPoint) (f : ℕ → ℕ) (P : Nat.Primes)
    (E : SampleDomain → Unit × Fin (m + 1) → ZMod ((P : ℕ) ^ n)) : (w.core P).W'.M.F :=
  if h : 7 ≤ (P : ℕ) then IsSaturated2.normalizedThreePointFibreInterp (w.sys P h) n ϖ m k (gridWeightSum g f) fun o i => E o ((), i) else 0

def scaledBandProfile (r m k n : ℕ) (g : ExtendedGridPoint) (i₀ kl logTwoSteps : ℕ) : ProfileFamily m := fun i j μ =>
  (if j < n then ((5 * r - k : ℕ) : ℝ≥0) else 0) + (5 * m : ℝ≥0) * BlockIndex3.tieredWeight g (κ := 1) i₀ kl logTwoSteps ((0 : Fin 1), i) j μ

def budgetConePrimeEval {w : ZeroEstimates.Setup2} (r m k n : ℕ) (g : ExtendedGridPoint) (i₀ kl logTwoSteps : ℕ) (P : Nat.Primes)
    (E : SampleDomain → Unit × Fin (m + 1) → ZMod ((P : ℕ) ^ n)) : (w.core P).W'.M.F :=
  if h : 7 ≤ (P : ℕ) then ZeroEstimates.Cone.coneSum2 (w.sys P h) n (scaledBandProfile r m k n g i₀ kl logTwoSteps) fun o i => E o ((), i) else 0

def suffixGridProfile (g : ExtendedGridPoint) (f : ℕ → ℕ) (r k : ℕ) (α : Unit × Fin (r + 1)) : ℕ → ℝ → ℝ≥0 :=
  if (α.2 : ℕ) < k then 0 else bandIndicatorProfile2 g f

def prefixGridProfile (g : ExtendedGridPoint) (f : ℕ → ℕ) (r m : ℕ) (α : Unit × Fin (r + 1)) : ℕ → ℝ → ℝ≥0 :=
  if m < (α.2 : ℕ) then 0 else bandIndicatorProfile2 g f

def splitNodeFamily {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {f : ℕ → ℕ} {Q : ℕ} [NeZero Q] (r k m : ℕ)
    (J₁ : ∀ α, w.VanishingWeights sc Q (suffixGridProfile g f r k α)) (family8 : ∀ α, w.VanishingWeights sc Q (prefixGridProfile g f r m α)) (q' : ℕ) [NeZero q']
    (ϖ : ℝ≥0) (R : ℕ) : StructuralData w (Unit × Fin (r + 1) → ZMod q') :=
  combineNodes ϖ R fun v => match v with
    | none => GradedFlag.pushNodeFamily (fun _ : Unit × Fin (r + 1) => q') none 0 (GradedFlag.weightedStackFamily (Q := fun _ => Q) 0 family8)
    | some u => GradedFlag.pushNodeFamily (fun _ : Unit × Fin (r + 1) => q') (some u) 0 (GradedFlag.weightedStackFamily (Q := fun _ => Q) 0 J₁)

def conePrimeEval {w : ZeroEstimates.Setup2} {r : ℕ} (n : ℕ) (a : ProfileFamily r) (P : Nat.Primes)
    (E : SampleDomain → Unit × Fin (r + 1) → ZMod ((P : ℕ) ^ n)) : (w.core P).W'.M.F :=
  if h : 7 ≤ (P : ℕ) then ZeroEstimates.Cone.coneSum2 (w.sys P h) n a fun o i => E o ((), i) else 0

def restrictCoordSlice {P : Nat.Primes} {n r : ℕ} (k m : ℕ) (E : SampleDomain → Unit × Fin (r + 1) → ZMod ((P : ℕ) ^ n)) :
    SampleDomain → Unit × Fin (m + 1) → ZMod ((P : ℕ) ^ n) :=
  fun o α => IsSaturated2.sub2 r k m (fun l => E o ((), l)) α.2

end ZetaTheory.Full2
