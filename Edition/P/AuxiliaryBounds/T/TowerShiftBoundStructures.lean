/- Reading edition
Defines scale budgets and exponents and packages approximate prime-shift, tower-shift and
sandwich bound conditions on correction families, each proved monotone in its error
tolerance.
-/

module

public import P.AuxiliaryBounds.T.TowerConstantsAndTransferSites
public import P.PrimeCoordinates.R.RationalApproximationAcrossGoodPrimes
public import P.PrimeCoordinates.G.GenericFiberPointEvaluationEstimates

namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
export _root_.AuxiliaryTheory.PrimeCoordinates (Box PrimePowerApproximation ApproxLe Sc lift2 shift2)
export _root_.AuxiliaryTheory.PrimeCoordinates (eq_zero_of_zsmul_eq_zero up)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.Box
export _root_.AuxiliaryTheory.PrimeCoordinates.Box (X Y)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.Box
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.Sc
export _root_.AuxiliaryTheory.PrimeCoordinates.Sc (lam)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.Sc
namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
open _root_.AuxiliaryTheory _root_.AuxiliaryTheory.PrimeCoordinates
open MetricCone

namespace Sc
open _root_.AuxiliaryTheory.PrimeCoordinates.Sc
def basePowAddTwo (s : Sc) (n C₀ k : ℕ) : ℕ := s.base_proof n C₀ ^ k + 2
instance (s : Sc) (n C₀ k : ℕ) : NeZero (s.basePowAddTwo n C₀ k) := ⟨Nat.succ_ne_zero _⟩
theorem two_le_base_pow_add_two (s : Sc) (n C₀ k : ℕ) : 2 ≤ s.basePowAddTwo n C₀ k := le_add_self
def lambdaNNReal (s : Sc) : ℝ≥0 := s.lam.toNNReal
def rho2 (s : Sc) (r : ℕ) : ℝ≥0 := (s.t ^ r).toNNReal
def invLambdaPowNN (s : Sc) (c : ℕ) : ℝ≥0 := (s.invLambdaPow c).toNNReal
def floorJPowTriple (s : Sc) (C₀ : ℕ) : ℕ := ⌊s.J ^ (3 * C₀)⌋₊
end Sc
def ex (n j : ℕ) : ℕ := 50 + 2 * (n - j)
def succCast (K : Type) [Field K] {m : ℕ} (i : Fin (m + 1)) : K := (((i : ℕ) + 1 : ℕ) : K)
def Box.shiftedCoordinate {q q' : ℕ} (B : Box q q') : SampleDomain → ZMod q := rename2 (B.g 6) B.X

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} {n : ℕ} {lam η : ℝ} (T : TowerConstants2 W n lam η)
variable {q : ℕ} [NeZero q]

structure IsShiftCompatible (j : ℕ) (δ : ℝ) (yo : (SampleDomain → ZMod q) → W.M.F) : Prop where
  eqv : Eqv yo
  hReduction41 : ∀ X, Uniform2 X → ApproxShiftInvariant δ (T.q j) X (fun x => (x.val : ZMod (p ^ n))) (yo X)
  up : ApproxLe δ yo fun X => hiNNReal η lam • partitionValue W X
def PrimePowerShiftStability (s : Sc) (j : ℕ) (δ : ℝ) (q' : ℕ) [NeZero q'] (yo : (SampleDomain → ZMod q) → W.M.F) : Prop :=
  ∀ (X : SampleDomain → ZMod q) (Y : SampleDomain → ZMod q') (E : SampleDomain → ZMod (p ^ n)), Uniform2 (pair2 X Y) →
    PrimePowerApproximation s E (lift2 Y) →
    dist (yo (shift2 X fun ω => p * lift2 Y ω) ⊞₂ hiNNReal η lam • T.G j E) (yo X ⊞₂ hiNNReal η lam • T.G j E) ≤ δ
structure ShiftStability (j : ℕ) (δ m : ℝ) (yo : (SampleDomain → ZMod q) → W.M.F) : Prop where
  one : ∀ (X : SampleDomain → ZMod q) (V : SampleDomain → ℤ), Uniform2 X → Indep X V →
    (∀ ω, (p : ℤ) ^ (j + 1) ∣ V ω ∧ |(V ω : ℝ)| ≤ m) →
    dist (yo (shift2 X V)) (yo X) ≤ δ
  two : ∀ (X : SampleDomain → ZMod q) (E : SampleDomain → ZMod (p ^ n)), Uniform2 (pair2 X E) →
    dist (yo (shift2 X fun ω => -(p * lift2 E ω)) ⊞₂ hiNNReal η lam • T.G j E) (yo X ⊞₂ hiNNReal η lam • T.G j E) ≤ δ
structure ApproximateGrowthBounds (j : ℕ) (δ : ℝ) (yh : (SampleDomain → ZMod (p ^ n)) → W.M.F) : Prop where
  eqv : Eqv yh
  up : ApproxLe δ yh fun E => lam.toNNReal • partitionValue W E
  low : ApproxLe δ (fun E => lam.toNNReal • T.G (j + 1) E) yh
  high : ApproxLe δ yh fun E => lam.toNNReal • T.f j E
def cutOutBoxInterpolation {q q' : ℕ} (θ : ℝ≥0) (B : Box q q') (z : W.M.F) : W.M.F :=
  cut2 W θ (hDataZ p (fun v => (interpolationNodes v : ℤ)) (fun v => B.g (interpolationNodes v) • z) 6)

variable {T}
theorem IsShiftCompatible.mono {j δ δ'} {yo : (SampleDomain → ZMod q) → W.M.F} (h : IsShiftCompatible T j δ yo) (hδ : δ ≤ δ') :
    IsShiftCompatible T j δ' yo :=
  ⟨h.eqv, fun X hX E hE hI => (h.hReduction41 X hX E hE hI).trans hδ,
    fun E E' hE => (h.up E E' hE).trans hδ⟩
theorem PrimePowerShiftStability.mono {s j δ δ' q'} [NeZero q'] {yo : (SampleDomain → ZMod q) → W.M.F} (h : PrimePowerShiftStability T s j δ q' yo)
    (hδ : δ ≤ δ') : PrimePowerShiftStability T s j δ' q' yo :=
  fun X Y E hU hH => (h X Y E hU hH).trans hδ
theorem ShiftStability.mono {j δ δ' m} {yo : (SampleDomain → ZMod q) → W.M.F} (h : ShiftStability T j δ m yo)
    (hδ : δ ≤ δ') : ShiftStability T j δ' m yo :=
  ⟨fun X V hX hI hV => (h.one X V hX hI hV).trans hδ, fun X E hU => (h.two X E hU).trans hδ⟩
theorem ApproximateGrowthBounds.mono {j δ δ'} {yh : (SampleDomain → ZMod (p ^ n)) → W.M.F} (h : ApproximateGrowthBounds T j δ yh) (hδ : δ ≤ δ') :
    ApproximateGrowthBounds T j δ' yh :=
  ⟨h.eqv, fun E E' hE => (h.up E E' hE).trans hδ, fun E E' hE => (h.low E E' hE).trans hδ,
    fun E E' hE => (h.high E E' hE).trans hδ⟩
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
