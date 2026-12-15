import RationalAbc.LocalEstimate.HomogeneousJets
import Mathlib.Algebra.Polynomial.Roots

/-!
# Pulling a multiplier through a change of coordinates

For e > 0 we work at homogeneous degree e − 1. For e = 0 there are
no columns to check. A multiplier of ordinary degree at most m keeps
its prescribed degree m after substitution. The scalar c will let
each node contribute its own normalization.

This is a direct homogeneous version of the linear-factor calculation
at P.M13905 lines 132–144. It uses P.M85138 lines 63–102. The comparison
of matrices by evaluation in the last two lemmas assumes an infinite field.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open Polynomial Matrix
noncomputable section
namespace RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation.JetSteps

variable {K : Type} [Field K]

/-- Action on an actual pair of coordinates, before renormalization. -/
def onPair (g : Matrix (Fin 2) (Fin 2) K) (p : K × K) : K × K :=
  (g 0 0 * p.1 + g 0 1 * p.2, g 1 0 * p.1 + g 1 1 * p.2)

private theorem eval_length (p : K × K) {e : ℕ} (he : 0 < e) (q : K[X]) :
    (∑ i : Fin e, p.1 ^ (i : ℕ) * p.2 ^ (e - 1 - i) * q.coeff i) =
      homogeneousAt p (e - 1) q := by
  obtain ⟨d, rfl⟩ : ∃ d, e = d + 1 := ⟨e - 1, by omega⟩
  exact (homogeneousAt_sum p d q).symm

theorem eval_monomial (p : K × K) {e : ℕ} (i : Fin e) :
    homogeneousAt p (e - 1) (X ^ (i : ℕ)) = p.1 ^ (i : ℕ) * p.2 ^ (e - 1 - i) := by
  rw [← eval_length p (Nat.zero_lt_of_lt i.2)]
  simp [coeff_X_pow, Fin.val_inj]

/-- The extra power of the second coordinate, including when q has
degree less than m, is accounted for by homogeneousAt. -/
theorem evaluation_multiply (p : K × K) {q : K[X]} {m : ℕ} (hq : q.natDegree ≤ m)
    (e : ℕ) : evaluation p (e + m) * multiply q e (e + m) =
      homogeneousAt p m q • evaluation p e := by
  ext u j
  change (∑ i : Fin (e + m), p.1 ^ (i : ℕ) * p.2 ^ (e + m - 1 - i) *
      (q * X ^ (j : ℕ)).coeff i) =
    homogeneousAt p m q * (p.1 ^ (j : ℕ) * p.2 ^ (e - 1 - j))
  have positive : 0 < e := Nat.zero_lt_of_lt j.2
  have deg : (X ^ (j : ℕ) : K[X]).natDegree ≤ e - 1 := by rw [natDegree_X_pow]; omega
  rw [eval_length p (show 0 < e + m by omega), show e + m - 1 = m + (e - 1) by omega,
    homogeneousAt_mul p hq deg, eval_monomial p j]

variable [Infinite K]

theorem ext_by_evaluation {e : ℕ} {ι : Type} {A B : Matrix (Fin e) ι K}
    (h : ∀ p, evaluation p e * A = evaluation p e * B) : A = B := by
  ext i j
  have pol : (∑ r : Fin e, C (A r j) * X ^ (r : ℕ)) = ∑ r : Fin e, C (B r j) * X ^ (r : ℕ) := by
    apply Polynomial.funext
    intro t
    have test := congrFun₂ (h (t, 1)) () j
    simp only [evaluation, Matrix.mul_apply, one_pow, mul_one] at test
    rw [eval_finsetSum, eval_finsetSum]
    simpa only [eval_mul, eval_C, eval_pow, eval_X, mul_comm] using test
  simpa [finsetSum_coeff, coeff_C_mul_X_pow, Fin.val_inj] using congrArg (fun f : K[X] => f.coeff i) pol

theorem change_multiply (g : Matrix (Fin 2) (Fin 2) K) (e : ℕ) {q r : K[X]} {m : ℕ}
    (hq : q.natDegree ≤ m) (hr : r.natDegree ≤ m) (c : K)
    (same : ∀ p, homogeneousAt (onPair g p) m q = c * homogeneousAt p m r) :
    changeMatrix g (e + m) * multiply q e (e + m) =
      c • (multiply r e (e + m) * changeMatrix g e) := by
  apply ext_by_evaluation
  intro p
  have move (d : ℕ) : evaluation p d * changeMatrix g d = evaluation (onPair g p) d :=
    evaluation_changeMatrix g p d
  rw [← Matrix.mul_assoc, move, evaluation_multiply _ hq,
    Matrix.mul_smul, ← Matrix.mul_assoc, evaluation_multiply _ hr, Matrix.smul_mul,
    move, smul_smul, same]

end RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation.JetSteps
