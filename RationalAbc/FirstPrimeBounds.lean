import RationalAbc.RankEvaluation

/-!
# Preparing the first prime

Choose a common increment m by rounding a real step down in units
of log q. Each coordinate receives ceil(τ Q¹³) + 1 increments. The
extra increment absorbs the entire accumulated rounding error.
The same bounds on J also pay for all edge and direction exceptions.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open scoped NNReal Real
open RationalAbcReading.LocalEstimate RationalAbcReading.UniformTransfer
open RationalAbcReading.WeightedCount.Support

noncomputable section

namespace RationalAbcReading.Preliminary

namespace Selection

variable {A : ArithmeticData} {n b C Q : ℕ} {S : SizeWitness A n} {J t : ℝ}

namespace Preconditions
variable (pre : Preconditions S b C J t Q)
include pre

theorem t_large : 20 ≤ t := by
  linarith [pre.scale.parameters.2.1, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

-- Project 11 · P.M20073 · lines 203–221
theorem direction_budget : S.exceptionBudget ≤ J ^ 6 := by
  have hJ := pre.scale.J_large
  have hJ1 : 1 ≤ J := by linarith
  have hJ0 : 0 < J := by linarith
  have ht : 1 ≤ t := by linarith [pre.t_large]
  have ht2 : t ^ 2 ≤ J :=
    (pow_le_pow_right₀ ht (by omega : 2 ≤ 10 * (b + 30))).trans pre.scale.short_power_le
  have hr : (S.radius : ℝ) ≤ J := by
    rw [pre.num.radius]
    exact (Nat.floor_le (by positivity)).trans
      ((Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num : (1 / 4 : ℝ) ≤ 1)).trans_eq
        (Real.rpow_one J))
  have hc : S.c₀ * (S.radius : ℝ) ^ 2 ≤ J ^ 3 := by
    rw [show J ^ 3 = J * J ^ 2 by ring]
    exact mul_le_mul (pre.num.c₀.trans ht2) (pow_le_pow_left₀ (by positivity) hr 2)
      (by positivity) hJ0.le
  unfold SizeWitness.exceptionBudget
  rw [pre.num.degreeCap, pre.num.η, inv_pow, div_inv_eq_mul]
  calc
    _ ≤ 4 * (J ^ 3 + J ^ 3) * J ^ 2 := by gcongr
    _ = 8 * J ^ 5 := by ring
    _ ≤ J * J ^ 5 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = J ^ 6 := by ring

-- Project 11 · P.M14276 · lines 79–86
-- Project 11 · P.M17789 · lines 135–153
theorem first_room {k d : ℕ} (hk : k ≤ Q ^ 15) (hd : d ≤ Q) :
    (k : ℝ) * J ^ 6 + d * S.exceptionBudget + 2 * ((Q : ℝ) * J) < S.primes.card := by
  have hJ := pre.scale.J_large
  have hJ1 : 1 ≤ J := by linarith
  have hJ0 : 0 < J := by linarith
  have hq := pre.ranges.1
  have hk' : (k : ℝ) ≤ J := (show (k : ℝ) ≤ (Q : ℝ) ^ 15 by exact_mod_cast hk).trans
    (pre.power_le_J (by norm_num))
  have hd' : (d : ℝ) ≤ J := (Nat.cast_le.2 hd).trans hq
  have h₁ : (k : ℝ) * J ^ 6 ≤ J * J ^ 6 := mul_le_mul_of_nonneg_right hk' (by positivity)
  have h₂ : (d : ℝ) * S.exceptionBudget ≤ J * J ^ 6 :=
    (mul_le_mul_of_nonneg_left pre.direction_budget (Nat.cast_nonneg d)).trans
      (mul_le_mul_of_nonneg_right hd' (by positivity))
  have h₃ : (Q : ℝ) * J ≤ J * J ^ 6 :=
    mul_le_mul hq (le_self_pow₀ hJ1 (by norm_num)) hJ0.le hJ0.le
  have h₄ := mul_lt_mul_of_pos_left (show (8 : ℝ) < J ^ 2 by nlinarith)
    (show 0 < J ^ 7 by positivity)
  linarith [pre.num.count_lower]

-- Project 11 · P.M14276 · lines 83–86
-- Rounding the exponent down can lose at most one log q.
theorem rounding_room : t ^ 2 + S.logCap ≤ J / (Q : ℝ) ^ 60 := by
  have hQ : (100 : ℝ) ≤ Q := by exact_mod_cast pre.large
  have hp : 0 < (Q : ℝ) := by linarith
  have ht := pre.t_large
  have ht1 : 1 ≤ t := by linarith
  have hl : (Q : ℝ) ^ 60 ≤ t :=
    (pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ Q) (by norm_num : 60 ≤ 200)).trans pre.power
  rw [pre.num.logCap, le_div_iff₀ (by positivity)]
  calc
    _ ≤ t ^ 3 * t := mul_le_mul (by nlinarith [mul_le_mul_of_nonneg_right ht (sq_nonneg t)])
      hl (by positivity) (by positivity)
    _ = t ^ 4 := by ring
    _ ≤ J := (pow_le_pow_right₀ ht1 (by omega : 4 ≤ 10 * (b + 30))).trans pre.scale.short_power_le

end Preconditions

-- Project 11 · P.M97351 · lines 29–33, 111–115
def gridHeight (Q : ℕ) (τ : ℝ≥0) : ℕ := ⌈(τ : ℝ) * (Q : ℝ) ^ 13⌉₊ + 1

-- Project 11 · P.M74046 · lines 13–28
theorem gridHeight_bounds {τ : ℝ≥0} (hτ : τ ≤ 1) :
    gridHeight Q τ ≤ Q ^ 13 + 1 ∧
    (τ : ℝ) * (Q : ℝ) ^ 13 + 1 ≤ gridHeight Q τ ∧
    (gridHeight Q τ : ℝ) ≤ (τ : ℝ) * (Q : ℝ) ^ 13 + 2 := by
  have h : (τ : ℝ) * (Q : ℝ) ^ 13 ≤ ((Q ^ 13 : ℕ) : ℝ) := by
    push_cast
    exact mul_le_of_le_one_left (by positivity) (by exact_mod_cast hτ)
  have hx : 0 ≤ (τ : ℝ) * (Q : ℝ) ^ 13 := by positivity
  refine ⟨Nat.succ_le_succ (Nat.ceil_le.2 h), ?_, ?_⟩ <;>
    simp only [gridHeight, Nat.cast_add, Nat.cast_one]
  · linarith [Nat.le_ceil ((τ : ℝ) * (Q : ℝ) ^ 13)]
  · linarith [Nat.ceil_lt_add_one hx]

structure PrimeStep (S : SizeWitness A n) (J t : ℝ) (Q : ℕ) (q : Nat.Primes) (m : ℕ) : Prop where
  mem : q ∈ S.primes
  pos : 0 < m
  lo : J / (Q : ℝ) ^ 13 - J / (Q : ℝ) ^ 60 ≤ m * Real.log (q : ℕ)
  hi : m * Real.log (q : ℕ) ≤ J / (Q : ℝ) ^ 13 - t ^ 2

-- Project 11 · P.M17789 · lines 154–169
theorem choose_step (pre : Preconditions S b C J t Q) {q : Nat.Primes} (hq : q ∈ S.primes) :
    ∃ m, PrimeStep S J t Q q m := by
  have hQ : (100 : ℝ) ≤ Q := by exact_mod_cast pre.large
  have hp : 0 < (Q : ℝ) := by linarith
  have hJ : 0 < J := by linarith [pre.scale.J_large]
  have hroom := pre.rounding_room
  have hlq := (S.prime_bounds q hq).2
  have hlog : 0 < Real.log (q : ℕ) := Real.log_pos (by exact_mod_cast q.2.one_lt)
  have hsmall : J / (Q : ℝ) ^ 60 ≤ J / (Q : ℝ) ^ 13 :=
    div_le_div_of_nonneg_left hJ.le (by positivity) (pow_le_pow_right₀ (by linarith) (by norm_num))
  set m := ⌊(J / (Q : ℝ) ^ 13 - t ^ 2) / Real.log (q : ℕ)⌋₊
  have hpos : 0 ≤ (J / (Q : ℝ) ^ 13 - t ^ 2) / Real.log (q : ℕ) :=
    div_nonneg (by linarith) hlog.le
  have hhi : (m : ℝ) * Real.log (q : ℕ) ≤ J / (Q : ℝ) ^ 13 - t ^ 2 :=
    (le_div_iff₀ hlog).1 (Nat.floor_le hpos)
  have hlo : J / (Q : ℝ) ^ 13 - t ^ 2 < ((m : ℝ) + 1) * Real.log (q : ℕ) :=
    (div_lt_iff₀ hlog).1 (Nat.lt_floor_add_one _)
  exact ⟨m, hq, Nat.floor_pos.2 ((one_le_div hlog).2 (by linarith)), by linarith, hhi⟩

-- Project 11 · P.M42109 · lines 95–115
theorem PrimeStep.cap_bounds {q : Nat.Primes} {m : ℕ}
    (h : PrimeStep S J t Q q m) (pre : Preconditions S b C J t Q) {τ : ℝ≥0} (hτ : τ ≤ 1) :
    (τ : ℝ) * J ≤ (m * gridHeight Q τ : ℕ) * Real.log (q : ℕ) ∧
      (m * gridHeight Q τ : ℕ) * Real.log (q : ℕ) ≤ 2 * J := by
  obtain ⟨hr, hlo, -⟩ := gridHeight_bounds (Q := Q) hτ
  have hr' : (gridHeight Q τ : ℝ) ≤ (Q : ℝ) ^ 13 + 1 := by exact_mod_cast hr
  have hQ : (100 : ℝ) ≤ Q := by exact_mod_cast pre.large
  have hp : 0 < (Q : ℝ) := by linarith
  have hJ : 0 < J := by linarith [pre.scale.J_large]
  have hstep : (Q : ℝ) ^ 13 * (J / (Q : ℝ) ^ 13) = J := by field_simp
  have herr : (Q : ℝ) ^ 13 * (J / (Q : ℝ) ^ 60) = J / (Q : ℝ) ^ 47 := by field_simp
  have hratio : 2 * (J / (Q : ℝ) ^ 47) ≤ J / (Q : ℝ) ^ 13 := by
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    have hi : 2 * (Q : ℝ) ^ 13 ≤ (Q : ℝ) ^ 47 :=
      calc 2 * (Q : ℝ) ^ 13 ≤ (Q : ℝ) * (Q : ℝ) ^ 13 :=
              mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = (Q : ℝ) ^ 14 := by ring
        _ ≤ _ := pow_le_pow_right₀ (by linarith) (by norm_num)
    linarith [mul_le_mul_of_nonneg_left hi hJ.le]
  have h13 : 1 ≤ (Q : ℝ) ^ 13 := one_le_pow₀ (by linarith)
  have hsmall : J / (Q : ℝ) ^ 13 ≤ J := div_le_self hJ.le h13
  have hcost : (gridHeight Q τ : ℝ) * (J / (Q : ℝ) ^ 60) ≤ J / (Q : ℝ) ^ 13 := by
    have : (gridHeight Q τ : ℝ) ≤ 2 * (Q : ℝ) ^ 13 := by linarith
    linarith [mul_le_mul_of_nonneg_right this (show 0 ≤ J / (Q : ℝ) ^ 60 by positivity)]
  have hlog : 0 < Real.log (q : ℕ) := Real.log_pos (by exact_mod_cast q.2.one_lt)
  rw [Nat.cast_mul, mul_comm (m : ℝ), mul_assoc]
  constructor
  · have scale := mul_le_mul_of_nonneg_right hlo (show 0 ≤ J / (Q : ℝ) ^ 13 by positivity)
    have step := mul_le_mul_of_nonneg_left h.lo (Nat.cast_nonneg (α := ℝ) (gridHeight Q τ))
    linarith [congrArg ((τ : ℝ) * ·) hstep]
  · have scale := mul_le_mul hr' (h.hi.trans (by linarith [sq_nonneg t] :
        J / (Q : ℝ) ^ 13 - t ^ 2 ≤ J / (Q : ℝ) ^ 13)) (by positivity) (by positivity)
    linarith

end Selection

end RationalAbcReading.Preliminary
