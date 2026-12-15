import RationalAbc.LocalEstimate.CongruenceErrors

/-!
# Supplying the two estimates of a congruence path

Project 11, P.M04019:145–175 and P.M40186:68–98,123–132.
The point estimate is needed only at logarithmic height ≤ J^(3/2).
Selection must still work for every positive integer index. Keeping
these hypotheses separate lets the affine jet proof supply selection
without carrying an additional set of word and coefficient data.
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
  {T : RuleSystem} {S : SizeWitness A.arithmetic T.n} {J t : ℝ} {Q b C k : ℕ}
  {B : IntegerFrame (T := T) S J} {z : T.ι → ℤ} {l : T.ι} {s : WittCoordIdx T.dep → ℝ≥0}

def Path.of_estimates (pre : Preconditions S b C J t Q) (model : Levels.LocalModel L)
    (hk : k = Q ^ 122)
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
    (select : ∀ (i u g m : ℕ) (a₀ : ℤ), 0 < i → u ∣ i → 0 < m →
      ∃ c : ℤ, a₀ < c ∧ c ≤ a₀ + m ∧
        (m : ℝ) * cost U.P u g (U.step (F 0) c) (U.step (F i) ((c : ℝ) - g * k)) ≤
          k * A.degree source - A.degree (F 0) + J) :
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
  select := select

end Congruence
end PrimeCosts
end RationalAbcReading.LocalGeometry
