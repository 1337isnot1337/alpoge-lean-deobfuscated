import RationalAbc.LocalEstimate.CongruenceSelection

/-!
# Why the weighted losses fit in the degree budget

Project 11, P.M04268:13–91. Summing the bounds for evaluation at zero
cancels all the interior word degrees. The remaining step degrees add
up to minus the degree of the initial filtration. The loss 186 splits
as 96 from the individual steps and 90 from the final word.

This reading takes the projected degree identities and inequalities for
the interpolation spaces as input. It allows the final cost estimate to
be used without assuming either a total budget or a window selection law.
-/

noncomputable section
open scoped NNReal ENNReal Real
namespace RationalAbcReading.LocalGeometry
open LinearSystems PrimeGeometry.Estimates Preliminary Preliminary.Selection
namespace PrimeCosts
namespace Congruence

variable {A : PrimeArithmetic} {U : UnitModel A} {k R : ℕ}
  {F : ℕ → A.Global} {n : ℕ} {S : SizeWitness A.arithmetic n} {J t : ℝ} {Q b C : ℕ}

-- P.M69642:12–19 and P.M44989:16–22.
def wordError (m : ℕ) : ℝ := m * Real.log (2 * m)

private theorem error_mono : Monotone wordError := fun m n h => by
  rcases m.eq_zero_or_pos with rfl | hm
  · have hn : 0 ≤ wordError n := mul_nonneg n.cast_nonneg
      (by exact_mod_cast Real.log_natCast_nonneg (2 * n))
    simpa [wordError] using hn
  · have h' : (m : ℝ) ≤ n := Nat.cast_le.2 h
    exact mul_le_mul h' (Real.log_le_log (by positivity) (by linarith))
      (by exact_mod_cast Real.log_natCast_nonneg (2 * m)) n.cast_nonneg

-- P.M88585:70–85. Here the height H of the interpolation grid equals k.
private theorem error_sum (hR : 1 ≤ R) (hk : 1 ≤ k) :
    2 * R * (4 * wordError (4 * R)) ≤ 96 * R ^ 2 * Real.log (2 * k * R) := by
  have hR' : (1 : ℝ) ≤ R := Nat.one_le_cast.2 hR
  have hk' : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
  have h₁ : (R : ℝ) ≤ k * R := le_mul_of_one_le_left (by linarith) hk'
  have h₂ : (k * R : ℝ) ≤ (k * R) ^ 3 := le_self_pow₀ (hR'.trans h₁) three_ne_zero
  have log : Real.log (2 * (4 * R : ℕ)) ≤ 3 * Real.log (2 * k * R) := by
    rw [show (3 : ℝ) = (3 : ℕ) by norm_num, ← Real.log_pow]
    refine Real.log_le_log (by positivity) ?_
    rw [mul_assoc 2 (k : ℝ), mul_pow]
    push_cast
    linarith
  have := mul_le_mul_of_nonneg_left log (by positivity : (0 : ℝ) ≤ 32 * R ^ 2)
  rw [wordError]
  push_cast at this ⊢
  linarith

/-- P.M04268:31–52,58–62,87–90. At step e, evaluation compares the
word and kernel degrees with the degree of the initial step at R−e,
including the weighted loss. The bound `terminal` uses P.M40518:88–94
with no exceptional primes and k nodes of the same degree. -/
structure WordDegrees (D : LocalLoss U k R F) (source : A.Global) where
  word : ℕ → ℝ
  kernel : ℕ → ℝ
  initial : word 0 ≤ 0
  terminal : -(k * A.degree source) - 90 * (R : ℝ) ^ 2 * Real.log (2 * k * R) ≤ word (2 * R)
  steps : A.degree (F 0) = -∑ i ∈ Finset.Ioc (-(R : ℤ)) R, U.d.deg (U.step (F 0) i)
  summable : ∀ e, Summable fun p : Nat.Primes => Real.log p * (D.loss e p).toReal
  -- Evaluation and multiplication estimates from P.M88585:32–46.
  evaluate : ∀ e, word (e + 1) - kernel e - U.d.deg (U.step (F 0) ((R : ℝ) - e)) +
    (∑' p : Nat.Primes, Real.log p * (D.loss e p).toReal) ≤ 2 * wordError (e + 1 + 1)
  multiply : ∀ e, kernel e ≤ word e + 2 * wordError (2 * e + 1)

namespace WordDegrees
variable {D : LocalLoss U k R F} {source : A.Global} (W : WordDegrees D source)

-- P.M04268:13–29.
private theorem reverse_sum (f : ℝ → ℝ) (R : ℕ) :
    ∑ e ∈ Finset.range (2 * R), f ((R : ℝ) - e) = ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, f i := by
  refine Finset.sum_nbij' (fun e => (R : ℤ) - e) (fun i => ((R : ℤ) - i).toNat) ?_ ?_ ?_ ?_ ?_
  · intro e he
    simp only [Finset.mem_range, Finset.mem_Ioc] at he ⊢
    omega
  · intro i hi
    simp only [Finset.mem_range, Finset.mem_Ioc] at hi ⊢
    omega
  · intro e _
    omega
  · intro i hi
    simp only [Finset.mem_Ioc] at hi
    omega
  · intro e _
    push_cast
    rfl

theorem step_bound (s : Finset Nat.Primes) (e : ℕ) :
    ∑ p ∈ s, (D.loss e p).toReal * Real.log p ≤ W.word e - W.word (e + 1) +
      U.d.deg (U.step (F 0) ((R : ℝ) - e)) + 4 * wordError (2 * e + 2) := by
  have part : ∑ p ∈ s, (D.loss e p).toReal * Real.log p ≤
      ∑' p : Nat.Primes, Real.log p * (D.loss e p).toReal := by
    simp only [mul_comm _ (Real.log _)]
    exact (W.summable e).sum_le_tsum s fun p _ =>
      mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  have h₁ : wordError (e + 1 + 1) ≤ wordError (2 * e + 2) := error_mono (by omega)
  have h₂ : wordError (2 * e + 1) ≤ wordError (2 * e + 2) := error_mono (by omega)
  linarith only [W.evaluate e, W.multiply e, part, h₁, h₂]

include W in
theorem total_bound (hk : 1 ≤ k) (s : Finset Nat.Primes) :
    ∑ p ∈ s, D.total p * Real.log p ≤
      k * A.degree source - A.degree (F 0) + 186 * (R : ℝ) ^ 2 * Real.log (2 * k * R) := by
  have lhs : ∑ p ∈ s, D.total p * Real.log p = ∑ e ∈ Finset.range (2 * R),
      ∑ p ∈ s, (D.loss e p).toReal * Real.log p := by
    simp only [LocalLoss.total, Finset.sum_mul]
    exact Finset.sum_comm
  have one : ∀ e ∈ Finset.range (2 * R),
      ∑ p ∈ s, (D.loss e p).toReal * Real.log p ≤ W.word e - W.word (e + 1) +
        U.d.deg (U.step (F 0) ((R : ℝ) - e)) + 4 * wordError (4 * R) := by
    intro e he
    have cmp : wordError (2 * e + 2) ≤ wordError (4 * R) :=
      error_mono (by have := Finset.mem_range.1 he; omega)
    linarith only [W.step_bound s e, cmp]
  have steps : ∑ e ∈ Finset.range (2 * R), U.d.deg (U.step (F 0) ((R : ℝ) - e)) =
      -A.degree (F 0) := by
    rw [W.steps, neg_neg]
    exact reverse_sum (fun a => U.d.deg (U.step (F 0) a)) R
  have sum := Finset.sum_le_sum one
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_range_sub', steps,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul] at sum
  push_cast at sum
  have err : 2 * R * (4 * wordError (4 * R)) ≤ 96 * R ^ 2 * Real.log (2 * k * R) := by
    rcases R.eq_zero_or_pos with zero | pos
    · simp [zero]
    · exact error_sum pos hk
  rw [lhs]
  linarith only [sum, W.initial, W.terminal, err]

include W in
theorem select (pre : Preconditions S b C J t Q)
    (hk : k = Q ^ 122) (radius : R = k * ⌊t ^ (b + 16)⌋₊) :
    ∀ (i u G m : ℕ) (a₀ : ℤ), 0 < i → u ∣ i → 0 < m →
      ∃ c : ℤ, a₀ < c ∧ c ≤ a₀ + m ∧
        (m : ℝ) * cost U.P u G (U.step (F 0) c) (U.step (F i) ((c : ℝ) - G * k)) ≤
          k * A.degree source - A.degree (F 0) + J :=
  D.select pre hk radius source (W.total_bound (by rw [hk]; exact one_le_pow₀ (by have := pre.large; omega)))

end WordDegrees
end Congruence
end PrimeCosts
end RationalAbcReading.LocalGeometry
