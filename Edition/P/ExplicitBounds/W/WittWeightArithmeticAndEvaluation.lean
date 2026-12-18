/- Reading edition
Proves Witt weight bounds weaken with the bound and hold for zero at any bound.
The Teichmuller result covers only the Teichmuller lift of the zeroth coefficient.
In characteristic p, finite sums keep the bound, powers multiply it, and univariate
evaluation gives the stated degree factor bound. Warning:
`wittWeightAtMost.teichmuller_coeff_zero2` is a weight bound, not a coefficient
formula.
-/

import P.ExplicitBounds.E.EvaluatedWittFiltrationLaws

section

noncomputable section

namespace ArithBounds.WittChartReduction

open Polynomial

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {η S : Type} [CommRing S] [Algebra K S]
  {x : η → WittVector p S}

theorem wittWeightAtMost.mono {c c' : ℝ} {a : WittVector p S} (h : wittWeightAtMost p K n x c a) (hc : c ≤ c') :
    wittWeightAtMost p K n x c' a :=
  fun j hj => monotone4 p K n x (by gcongr) (h j hj)

variable (K n x) in
theorem witt_weight_at_most_zero (c : ℝ) : wittWeightAtMost p K n x c 0 := by
  intro j _
  rw [WittVector.zero_coeff]
  exact zero_mem _

theorem wittWeightAtMost.teichmuller_coeff_zero2 {c : ℝ} {a : WittVector p S} (h : wittWeightAtMost p K n x c a) :
    wittWeightAtMost p K n x c (WittVector.teichmuller p (a.coeff 0)) := by
  intro j hj
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · rw [WittVector.teichmuller_coeff_zero]
    exact h 0 hj
  · rw [WittVector.teichmuller_coeff_pos _ _ _ hj0]
    exact zero_mem _

variable [CharP K p]

theorem witt_weight_at_most_sum {c : ℕ} {ι : Type} (s : Finset ι) (f : ι → WittVector p S)
    (h : ∀ i ∈ s, wittWeightAtMost p K n x c (f i)) : wittWeightAtMost p K n x c (∑ i ∈ s, f i) :=
  Finset.sum_induction f (wittWeightAtMost p K n x c) (fun _ _ => wittWeightAtMost.add) (witt_weight_at_most_zero K n x _) h

theorem wittWeightAtMost.pow {c : ℕ} {a : WittVector p S} (ha : wittWeightAtMost p K n x c a) (m : ℕ) :
    wittWeightAtMost p K n x (m * c : ℕ) (a ^ m) := by
  induction m with
  | zero => simpa using witt_weight_at_most_zero_int_cast K n x 1
  | succ m ih =>
    rw [pow_succ, add_one_mul]
    exact ih.mul ha

theorem wittWeightAtMost.eval {c D : ℕ} (q : (WittVector p S)[X]) {θ : WittVector p S}
    (hq : ∀ m, wittWeightAtMost p K n x c (q.coeff m)) (hθ : wittWeightAtMost p K n x c θ)
    (hD : q.natDegree ≤ D) :
    wittWeightAtMost p K n x ((D + 1) * c : ℕ) (q.eval θ) := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hD)]
  refine witt_weight_at_most_sum _ _ fun m hm => ((hq m).mul (hθ.pow m)).mono (Nat.cast_le.2 ?_)
  calc c + m * c = (m + 1) * c := by ring
    _ ≤ (D + 1) * c := Nat.mul_le_mul_right _ (Finset.mem_range.1 hm)

end ArithBounds.WittChartReduction
