import RationalAbc.LocalEstimate.CongruenceErrors
import RationalAbc.LocalEstimate.CongruenceReduction

/-!
# One arithmetic path for all divisors

Project 11, P.M04019:114–203 and P.M40186:68–98,123–132.
One tuple, family and collection of coefficient spaces suffice.
We assume regularity at every index. For points of height ≤ J^(3/2)
we assume a degree bound on each step and a normalized comparison.
`WordDegrees.select` supplies `Path.select` for every positive index.

This adapter takes the tuple and agreement, source, family, reference,
scale gap, cut and degree bounds, coefficient and word data as inputs.
-/

noncomputable section
open scoped NNReal Real
namespace RationalAbcReading.LocalGeometry
open LinearSystems PrimeGeometry.Estimates Preliminary Preliminary.Selection
open LocalEstimate UniformTransfer WeightedCount.Support Preliminary.ResidueSampling
open Preliminary.Selection.IntegerFrame
namespace PrimeCosts
namespace Congruence

variable {A : PrimeArithmetic} {U : UnitModel A} {L : Levels.Geometry A.arithmetic}
  {T : RuleSystem} {S : SizeWitness A.arithmetic T.n} {J t : ℝ} {Q b C k R : ℕ}
  {B : IntegerFrame (T := T) S J} {z : T.ι → ℤ} {l : T.ι} {s : WittCoordIdx T.dep → ℝ≥0}

/-- Combine the degree and coefficient comparisons before choosing the
divisor, the exponent or the averaging interval. Any x ≤ −t² works.
In the application x is the lower logarithmic scale minus the upper. -/
def Path.of_interpolation (pre : Preconditions S b C J t Q) (model : Levels.LocalModel L)
    (hk : k = Q ^ 122) (radius : R = k * ⌊t ^ (b + 16)⌋₊)
    (digit : WittCoordIdx T.dep) (slot : slotOf digit = l)
    (tuple : Label T.dep → A.arithmetic.Ω → ℤ)
    (agrees : Agrees A.arithmetic tuple (shearInteger z B.Z) (tolerance J))
    (source : A.Global) (F : ℕ → A.Global) (reference : ℝ)
    (upper : A.degree source ≤ reference + (S.lam : ℝ) / (Q : ℝ) ^ 60 * S.lam * J)
    (lower : (k : ℝ) * (reference - 3 * ((S.lam : ℝ) / (Q : ℝ) ^ 9) * S.lam * J) ≤
      A.degree (F 0))
    (regular : ∀ n : ℕ, ∀ c : ℤ, U.P.regular (U.step (F n) c))
    (x : ℝ) (gap : x ≤ -t ^ 2)
    (atPoint : ∀ n : ℕ, Real.log ((max n 1 : ℕ) : ℝ) ≤ J ^ (3 / 2 : ℝ) →
      (∀ c : ℤ, -U.d.deg (U.step (F n) c) ≤ J ^ 2) ∧
      CloseOn S (undo tuple (digit, false) (digit, true) n) (weights T.dep s 0)
        (L.scale (k : ℝ≥0)⁻¹ (F n))
        ((S.lam : ℝ) / (Q : ℝ) ^ 60 + 1 + S.lam * √((T.n : ℝ) / k))
        (100 * tolerance J - 2 * k * Real.exp x) (J ^ 6 + J ^ 5))
    (anti : ∀ i, Antitone (U.step (F i)))
    (low : ∀ i, U.step (F i) (-(R : ℝ)) = ⊤) (high : U.step (F 0) (R + 1) = ⊥)
    (coeff : ∀ p, Coefficients U k R F p)
    (degrees : WordDegrees
      (Evaluation.localLoss (fun p => (coeff p).evaluation) anti low high) source) :
    Path U B Q z l s where
  k := k
  positive := by rw [hk]; exact pow_pos (by have := pre.large; omega) _
  digit := digit
  slot := slot
  tuple := tuple
  agrees := agrees
  source := source
  path := F
  reference := reference
  upper := upper
  lower := lower
  regular n _ := regular n
  degree n hn c := ((atPoint n (height_at_index (by linarith [pre.scale.J_large]) n hn)).1 c).trans
    (by linarith [sq_nonneg J])
  close n hn := close_of_normalized pre model hk gap
    (atPoint n (height_at_index (by linarith [pre.scale.J_large]) n hn)).2
  select := degrees.select pre hk radius

end Congruence
end PrimeCosts
end RationalAbcReading.LocalGeometry
