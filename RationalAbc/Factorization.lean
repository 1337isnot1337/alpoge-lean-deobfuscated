import Mathlib.Data.Nat.GCD.BigOperators
import RationalAbc.Reduction

/-!
# Higher-power factorization data for positive integers

For each prime dividing x, write v for its exponent and set q = ⌈v/r⌉.
Put the prime power p^q in the group indexed by k − 1, where k = ⌊v/q⌋.
The exponent left over is v − qk. This puts each prime in just one group,
so different groups are coprime. The loss in the weighted sum is bounded
by a fraction of log x and one log p for each distinct prime divisor.
-/

open scoped BigOperators
namespace RationalAbcReading

-- Project 11 · P.M41697 · lines 87–89
def FactorizationData : Prop := ∀ x r : ℕ, 0 < x → 0 < r → ∃ (w : ℕ) (u : Fin r → ℕ), x = w * ∏ e, u e ^ ((e : ℕ) + 1) ∧
  Pairwise (fun e e' => (u e).Coprime (u e')) ∧
  (1 - 2 / r) * Real.log x - Real.log (naturalRadical x) ≤ ∑ e : Fin r, (e : ℕ) * Real.log (u e)

-- Project 11 · P.M63695 · lines 8–127
private lemma exponent_partition_bounds (v r : ℕ) (hv : 0 < v) (hr : 0 < r) :
    1 ≤ v / ((v + r - 1) / r) ∧ v / ((v + r - 1) / r) ≤ r ∧
      (v + r - 1) / r * (v / ((v + r - 1) / r)) ≤ v ∧
      (1 - 2 / (r : ℝ)) * v - 1 ≤
        ((v / ((v + r - 1) / r) - 1 : ℕ) : ℝ) * ((v + r - 1) / r : ℕ) := by
  set q := (v + r - 1) / r with hq
  set k := v / q with hk
  have hq_ge_one : 1 ≤ q := by
    rw [hq, Nat.le_div_iff_mul_le hr]; omega
  have hqv : q ≤ v := by
    have h1 : v - 1 ≤ r * (v - 1) := Nat.le_mul_of_pos_left _ hr
    have h2 : r * (v - 1) + r = r * v := by
      rw [← Nat.mul_succ]; congr 1; omega
    rw [hq]; apply Nat.div_le_of_le_mul
    omega
  have hrq : r * q ≤ v + r - 1 := by
    rw [hq, mul_comm]; exact Nat.div_mul_le_self _ _
  have hv_le_rq : v ≤ r * q := by
    have := Nat.lt_mul_div_succ (v + r - 1) hr
    rw [← hq, Nat.mul_succ] at this
    omega
  have hk_ge_one : 1 ≤ k := by
    rw [hk, Nat.le_div_iff_mul_le (by omega)]; omega
  have hk_le_r : k ≤ r := by
    rw [hk]; apply Nat.div_le_of_le_mul; linarith
  have hqk_le_v : q * k ≤ v := by
    rw [hk, mul_comm]; exact Nat.div_mul_le_self _ _
  have hlt : v < q * (k + 1) := Nat.lt_mul_div_succ v (by omega)
  refine ⟨hk_ge_one, hk_le_r, hqk_le_v, ?_⟩
  -- Pass from the integer division bounds to a lower bound on the weighted exponent.
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hlt' : (v : ℝ) + 1 ≤ q * (k + 1) := by exact_mod_cast hlt
  have hrq_le : (r : ℝ) * q + 1 ≤ v + r := by
    have : r * q + 1 ≤ v + r := by omega
    exact_mod_cast this
  rw [Nat.cast_sub hk_ge_one, Nat.cast_one]
  have e1 : (1 - 2 / (r : ℝ)) * v - 1 = ((r - 2) * v - r) / r := by
    field_simp
  rw [e1, div_le_iff₀ hrR]
  nlinarith [mul_le_mul_of_nonneg_left hlt' hrR.le]

-- Construct the factors prime by prime and sum the exponent bound against log p.
theorem factorization_data : FactorizationData := by
  intro x r hx hr
  classical
  -- On the prime support, 1 ≤ k ≤ r makes the capped index equal to k − 1.
  set S := x.primeFactors with hS
  set v := x.factorization with hv
  set q : ℕ → ℕ := fun p => (v p + r - 1) / r with hq
  set k : ℕ → ℕ := fun p => v p / q p with hk
  set c : ℕ → Fin r := fun p => ⟨min (k p - 1) (r - 1), by omega⟩ with hc
  set u : Fin r → ℕ := fun e => ∏ p ∈ S with c p = e, p ^ q p with hu
  set w : ℕ := ∏ p ∈ S, p ^ (v p - q p * k p) with hw
  have hpos : ∀ p ∈ S, 0 < v p := fun p hp =>
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization]; exact hp))
  have hprime : ∀ p ∈ S, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have hbounds : ∀ p ∈ S, 1 ≤ k p ∧ k p ≤ r ∧ q p * k p ≤ v p ∧
      (1 - 2 / (r : ℝ)) * v p - 1 ≤ ((k p - 1 : ℕ) : ℝ) * (q p : ℝ) :=
    fun p hp => exponent_partition_bounds (v p) r (hpos p hp) hr
  have hcp : ∀ p ∈ S, ((c p : Fin r) : ℕ) = k p - 1 := by
    intro p hp
    obtain ⟨h1, h2, -, -⟩ := hbounds p hp
    simp only [hc]
    omega
  refine ⟨w, u, ?_, ?_, ?_⟩
  ·
    have hU : ∏ e : Fin r, u e ^ ((e : ℕ) + 1) = ∏ p ∈ S, p ^ (q p * k p) := by
      calc ∏ e : Fin r, u e ^ ((e : ℕ) + 1)
          = ∏ e : Fin r, ∏ p ∈ S with c p = e, p ^ (q p * (((c p : Fin r) : ℕ) + 1)) := by
            refine Finset.prod_congr rfl fun e _ => ?_
            rw [hu, ← Finset.prod_pow]
            refine Finset.prod_congr rfl fun p hp => ?_
            rw [(Finset.mem_filter.mp hp).2, pow_mul]
        _ = ∏ p ∈ S, p ^ (q p * (((c p : Fin r) : ℕ) + 1)) := Finset.prod_fiberwise S c _
        _ = ∏ p ∈ S, p ^ (q p * k p) := by
            refine Finset.prod_congr rfl fun p hp => ?_
            rw [hcp p hp, Nat.sub_add_cancel (hbounds p hp).1]
    rw [hU, hw, ← Finset.prod_mul_distrib]
    conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hx.ne']
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [← pow_add, Nat.sub_add_cancel (hbounds p hp).2.2.1]
  ·
    intro e e' hee'
    refine Nat.Coprime.prod_left fun p hp => Nat.Coprime.prod_right fun p' hp' => ?_
    have hp1 := Finset.mem_filter.mp hp
    have hp2 := Finset.mem_filter.mp hp'
    refine Nat.Coprime.pow _ _ ((Nat.coprime_primes (hprime p hp1.1) (hprime p' hp2.1)).2 ?_)
    rintro rfl
    exact hee' (hp1.2.symm.trans hp2.2)
  ·
    have hp_ne_zero : ∀ p ∈ S, (p : ℝ) ≠ 0 := fun p hp => by
      exact_mod_cast (hprime p hp).ne_zero
    have hlog_x : Real.log x = ∑ p ∈ S, (v p : ℝ) * Real.log p := by
      rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]
    -- The sum of one log p per prime is exactly the logarithm of the radical.
    have hlog_rad : Real.log (naturalRadical x) = ∑ p ∈ S, Real.log p := by
      rw [naturalRadical, Nat.cast_prod, Real.log_prod hp_ne_zero]
    have hlog_u : ∀ e, Real.log (u e) = ∑ p ∈ S with c p = e, (q p : ℝ) * Real.log p := by
      intro e
      rw [hu, Nat.cast_prod, Real.log_prod]
      · refine Finset.sum_congr rfl fun p _ => ?_
        rw [Nat.cast_pow, Real.log_pow]
      · intro p hp
        rw [Nat.cast_pow]
        exact pow_ne_zero _ (hp_ne_zero p (Finset.mem_filter.mp hp).1)
    have hsum : ∑ e : Fin r, ((e : ℕ) : ℝ) * Real.log (u e) =
        ∑ p ∈ S, ((k p - 1 : ℕ) : ℝ) * ((q p : ℝ) * Real.log p) := by
      calc ∑ e : Fin r, ((e : ℕ) : ℝ) * Real.log (u e)
          = ∑ e : Fin r, ∑ p ∈ S with c p = e,
              (((c p : Fin r) : ℕ) : ℝ) * ((q p : ℝ) * Real.log p) := by
            refine Finset.sum_congr rfl fun e _ => ?_
            rw [hlog_u, Finset.mul_sum]
            refine Finset.sum_congr rfl fun p hp => ?_
            rw [(Finset.mem_filter.mp hp).2]
        _ = ∑ p ∈ S, (((c p : Fin r) : ℕ) : ℝ) * ((q p : ℝ) * Real.log p) :=
            Finset.sum_fiberwise S c _
        _ = ∑ p ∈ S, ((k p - 1 : ℕ) : ℝ) * ((q p : ℝ) * Real.log p) := by
            refine Finset.sum_congr rfl fun p hp => ?_
            rw [hcp p hp]
    rw [hsum, hlog_x, hlog_rad, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun p hp => ?_
    have hl : 0 ≤ Real.log p := Real.log_natCast_nonneg p
    have := mul_le_mul_of_nonneg_right (hbounds p hp).2.2.2 hl
    nlinarith

end RationalAbcReading
