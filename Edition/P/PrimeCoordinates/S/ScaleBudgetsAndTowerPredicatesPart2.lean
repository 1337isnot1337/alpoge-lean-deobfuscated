/- Reading edition
Defines scale budgets and real constants for a tower argument together with tagged slot,
prime shift, shift bound and sandwich predicates, and proves each predicate is monotone in
its error parameter.
-/

module

public import P.PrimeCoordinates.S.SteppedTowerConstantsAndGeodesicMixingPart2
public import P.PrimeCoordinates.R.RationalApproximationAcrossGoodPrimes
public import P.PrimeCoordinates.G.GenericFiberPointEvaluationEstimates

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone

namespace Sc
def budget (s : Sc) (n C₀ k : ℕ) : ℕ := s.base_proof n C₀ ^ k + 2
instance (s : Sc) (n C₀ k : ℕ) : NeZero (s.budget n C₀ k) := ⟨Nat.succ_ne_zero _⟩
theorem two_le_budget (s : Sc) (n C₀ k : ℕ) : 2 ≤ s.budget n C₀ k := le_add_self
def lambdaNNReal (s : Sc) : ℝ≥0 := s.lam.toNNReal
def rho2 (s : Sc) (r : ℕ) : ℝ≥0 := (s.t ^ r).toNNReal
def exceptionRateNNReal (s : Sc) (c : ℕ) : ℝ≥0 := (s.invLambdaPow c).toNNReal
def floorJPower (s : Sc) (C₀ : ℕ) : ℕ := ⌊s.J ^ (3 * C₀)⌋₊
end Sc
def ex (n j : ℕ) : ℕ := 50 + 2 * (n - j)
def castSuccIndex (K : Type) [Field K] {m : ℕ} (i : Fin (m + 1)) : K := (((i : ℕ) + 1 : ℕ) : K)
def Box.pointAtSix {q q' : ℕ} (B : Box q q') : SampleDomain → ZMod q := rename2 (B.g 6) B.X

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} {n : ℕ} {lam η : ℝ} (T : TowerConstants2 W n lam η)
variable {q : ℕ} [NeZero q]

structure TaggedSlotIndex (j : ℕ) (δ : ℝ) (yo : (SampleDomain → ZMod q) → W.M.F) : Prop where
  eqv : Eqv yo
  down2 : ∀ X, Uniform2 X → ApproxShiftInvariant δ (T.q j) X (fun x => (x.val : ZMod (p ^ n))) (yo X)
  up : ApproxLe δ yo fun X => upperScaleNN η lam • partitionValue W X
def ApproxPrimeShift (s : Sc) (j : ℕ) (δ : ℝ) (q' : ℕ) [NeZero q'] (yo : (SampleDomain → ZMod q) → W.M.F) : Prop :=
  ∀ (X : SampleDomain → ZMod q) (Y : SampleDomain → ZMod q') (E : SampleDomain → ZMod (p ^ n)), Uniform2 (pair2 X Y) →
    PrimePowerApproximation s E (lift2 Y) →
    dist (yo (shift2 X fun ω => p * lift2 Y ω) ⊞₂ upperScaleNN η lam • T.G j E) (yo X ⊞₂ upperScaleNN η lam • T.G j E) ≤ δ
structure TowerShiftBounds (j : ℕ) (δ m : ℝ) (yo : (SampleDomain → ZMod q) → W.M.F) : Prop where
  one : ∀ (X : SampleDomain → ZMod q) (V : SampleDomain → ℤ), Uniform2 X → Indep X V →
    (∀ ω, (p : ℤ) ^ (j + 1) ∣ V ω ∧ |(V ω : ℝ)| ≤ m) →
    dist (yo (shift2 X V)) (yo X) ≤ δ
  two : ∀ (X : SampleDomain → ZMod q) (E : SampleDomain → ZMod (p ^ n)), Uniform2 (pair2 X E) →
    dist (yo (shift2 X fun ω => -(p * lift2 E ω)) ⊞₂ upperScaleNN η lam • T.G j E) (yo X ⊞₂ upperScaleNN η lam • T.G j E) ≤ δ
structure TowerSandwichBounds (j : ℕ) (δ : ℝ) (yh : (SampleDomain → ZMod (p ^ n)) → W.M.F) : Prop where
  eqv : Eqv yh
  up : ApproxLe δ yh fun E => lam.toNNReal • partitionValue W E
  low : ApproxLe δ (fun E => lam.toNNReal • T.G (j + 1) E) yh
  high : ApproxLe δ yh fun E => lam.toNNReal • T.f j E
def cutBoxAtSix {q q' : ℕ} (θ : ℝ≥0) (B : Box q q') (z : W.M.F) : W.M.F :=
  cut2 W θ (hDataZ p (fun v => (sampleDegrees v : ℤ)) (fun v => B.g (sampleDegrees v) • z) 6)

variable {T}
theorem TaggedSlotIndex.mono {j δ δ'} {yo : (SampleDomain → ZMod q) → W.M.F} (h : TaggedSlotIndex T j δ yo) (hδ : δ ≤ δ') :
    TaggedSlotIndex T j δ' yo :=
  ⟨h.eqv, fun X hX E hE hI => (h.down2 X hX E hE hI).trans hδ,
    fun E E' hE => (h.up E E' hE).trans hδ⟩
theorem ApproxPrimeShift.mono {s j δ δ' q'} [NeZero q'] {yo : (SampleDomain → ZMod q) → W.M.F} (h : ApproxPrimeShift T s j δ q' yo)
    (hδ : δ ≤ δ') : ApproxPrimeShift T s j δ' q' yo :=
  fun X Y E hU hH => (h X Y E hU hH).trans hδ
theorem TowerShiftBounds.mono {j δ δ' m} {yo : (SampleDomain → ZMod q) → W.M.F} (h : TowerShiftBounds T j δ m yo)
    (hδ : δ ≤ δ') : TowerShiftBounds T j δ' m yo :=
  ⟨fun X V hX hI hV => (h.one X V hX hI hV).trans hδ, fun X E hU => (h.two X E hU).trans hδ⟩
theorem TowerSandwichBounds.mono {j δ δ'} {yh : (SampleDomain → ZMod (p ^ n)) → W.M.F} (h : TowerSandwichBounds T j δ yh) (hδ : δ ≤ δ') :
    TowerSandwichBounds T j δ' yh :=
  ⟨h.eqv, fun E E' hE => (h.up E E' hE).trans hδ, fun E E' hE => (h.low E E' hE).trans hδ,
    fun E E' hE => (h.high E E' hE).trans hδ⟩
end AuxiliaryTheory.PrimeCoordinates
