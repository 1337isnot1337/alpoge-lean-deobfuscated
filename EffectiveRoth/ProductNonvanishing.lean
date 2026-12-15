import EffectiveRoth.Basic
import RationalAbc.WeightedPoint.Vanishing

/-!
# Nonvanishing of the lifted product at an integer Witt point

Reading edition of project 11, `P.M75506` (lines 112–116) and `P.M22415` (lines 10–36).
Evaluates `(wittVariables p (fun _ => n) (PrimeFieldClosure p) l).coeff 0` at `integerWittPoint`
and deduces that `liftForm (X 0 * X 1) ^ (2 * H)` does not vanish at `![x, y, evalForm F x y]`
when `¬ (p : ℤ) ∣ x * y`.
-/

open MvPolynomial
open RationalAbcReading.Certificates
open RationalAbcReading.WeightedCount.Support
open RationalAbcReading.WeightedPoint

noncomputable section

namespace EffectiveRothReading

-- Project 11 · P.M22415 · lines 10–20
/-- Evaluating the zeroth Witt coordinate variable at `integerWittPoint` recovers `(z l : PrimeFieldClosure p)`. -/
theorem eval_integerWittPoint_coeff_zero (p : ℕ) [Fact p.Prime] {ι : Type} (n : ℕ) (hn : 1 ≤ n)
    (z : ι → ℤ) (l : ι) :
    evalWitt (PrimeFieldClosure p) (fun _ : ι => n)
        (integerWittPoint p (PrimeFieldClosure p) z)
        ((wittVariables p (fun _ : ι => n) (PrimeFieldClosure p) l).coeff 0) =
      (z l : PrimeFieldClosure p) := by
  have hu : (wittVariables p (fun _ : ι => n) (PrimeFieldClosure p) l).coeff 0 =
      X (⟨(l, 0), hn⟩ : WittCoordIdx (fun _ : ι => n)) := by
    rw [wittVariables, WittVector.coeff_mk]
    exact dite_eq_left hn
  rw [hu]
  exact (aeval_X _ _).trans (integerWittPoint_coeff_zero z l)

-- Project 11 · P.M22415 · lines 22–34 · P.M75506 · lines 112–116
/-- If `p ∤ x * y`, then `liftForm (X 0 * X 1) ^ (2 * H)` does not vanish at `integerWittPoint` of `(x, y, evalForm F x y)`. -/
theorem product_lift_nonvanishing :
    ∀ (p : ℕ) [Fact p.Prime] (n H : ℕ) (F : MvPolynomial (Fin 2) ℤ) (x y : ℤ),
      1 ≤ n → ¬ (p : ℤ) ∣ x * y →
      evalWitt (PrimeFieldClosure p) (fun _ : Fin 3 => n)
        (integerWittPoint p (PrimeFieldClosure p) ![x, y, evalForm F x y])
        (liftForm p (fun _ : Fin 3 => n) (PrimeFieldClosure p) (X 0 * X 1) ^ (2 * H)) ≠ 0 := by
  intro p _ n H F x y hn hxy
  have : CharP (PrimeFieldClosure p) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (PrimeFieldClosure p)).injective p
  rw [map_pow, map_mul, liftForm, aeval_X, aeval_X, map_mul, map_pow, map_pow,
    eval_integerWittPoint_coeff_zero p n hn, eval_integerWittPoint_coeff_zero p n hn, ← mul_pow]
  refine pow_ne_zero _ (pow_ne_zero _ ?_)
  have hx : ((![x, y, evalForm F x y] 0 : ℤ) : PrimeFieldClosure p) *
      ((![x, y, evalForm F x y] 1 : ℤ) : PrimeFieldClosure p) =
      ((x * y : ℤ) : PrimeFieldClosure p) := by
    simp
  rw [hx]
  intro h0
  exact hxy ((CharP.intCast_eq_zero_iff (PrimeFieldClosure p) p (x * y)).1 h0)

end EffectiveRothReading
