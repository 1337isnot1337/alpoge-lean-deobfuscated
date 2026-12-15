/- Reading edition
Splits an interval into complete periods and a remainder to bound the discrepancy in
polynomial divisibility counts by the number of roots modulo the divisor.
-/

module
public import P.Arithmetic.P.PowerFreeSieveEstimateStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.PolynomialValues2
open Polynomial

private theorem periodic_dvd_eval (f : ℤ[X]) (n : ℕ) :
    Function.Periodic (fun m : ℕ => (n : ℤ) ∣ f.eval ((m : ℕ) : ℤ)) n := by
  intro m
  have h := Polynomial.sub_dvd_eval_sub ((m + n : ℕ) : ℤ) ((m : ℕ) : ℤ) f
  rw [show ((m + n : ℕ) : ℤ) - ((m : ℕ) : ℤ) = n by push_cast; ring] at h
  exact propext (dvd_iff_dvd_of_dvd_sub h)

private theorem card_dvd_eval_period (f : ℤ[X]) (n a : ℕ) :
    {m ∈ Finset.Ico a (a + n) | (n : ℤ) ∣ f.eval ((m : ℕ) : ℤ)}.card = rootCountMod2 f n := by
  rw [Nat.filter_Ico_card_eq_of_periodic _ _ _ (periodic_dvd_eval f n), rootCountMod2,
    Nat.count_eq_card_filter_range]

private theorem divisibleValueCount_add_period (f : ℤ[X]) (n X : ℕ) :
    divisibleValueCount f n (X + n) = divisibleValueCount f n X + rootCountMod2 f n := by
  have hI : ∀ Y : ℕ, Finset.Icc 1 Y = Finset.Ico 1 (Y + 1) := fun Y => (Finset.Ico_add_one_right_eq_Icc 1 Y).symm
  rw [divisibleValueCount, divisibleValueCount, hI, hI, ← card_dvd_eval_period f n (X + 1),
    show X + n + 1 = X + 1 + n by ring,
    ← Finset.Ico_union_Ico_eq_Ico (by omega : 1 ≤ X + 1) (by omega : X + 1 ≤ X + 1 + n),
    Finset.filter_union, Finset.card_union_of_disjoint]
  exact Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive _ _ _)

private theorem divisibleValueCount_mul_add (f : ℤ[X]) (n Q R : ℕ) :
    divisibleValueCount f n (n * Q + R) = Q * rootCountMod2 f n + divisibleValueCount f n R := by
  induction Q with
  | zero => simp
  | succ Q ih =>
    rw [show n * (Q + 1) + R = n * Q + R + n by ring, divisibleValueCount_add_period, ih]
    ring

private theorem divisibleValueCount_le_root_count (f : ℤ[X]) (n X : ℕ) (hX : X ≤ n) : divisibleValueCount f n X ≤ rootCountMod2 f n := by
  have h := divisibleValueCount_mul_add f n 1 0
  simp only [mul_one, add_zero, one_mul] at h
  have h0 : divisibleValueCount f n 0 = 0 := by simp [divisibleValueCount]
  rw [h0, add_zero] at h
  rw [← h]
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.Icc_subset_Icc le_rfl hX))

theorem periodic_divisibility_count_bound : PeriodicDivisibilityCountBound := by
  intro f n X hn
  have hX := (Nat.div_add_mod X n).symm
  set Q := X / n
  set R := X % n
  have hR : R ≤ n := (Nat.mod_lt X (by omega)).le
  have hD := divisibleValueCount_le_root_count f n R hR
  have hc : divisibleValueCount f n X = Q * rootCountMod2 f n + divisibleValueCount f n R := by
    rw [hX]; exact divisibleValueCount_mul_add f n Q R
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hXEq : (X : ℝ) = n * Q + R := by exact_mod_cast hX
  have hsplit : (X : ℝ) * rootCountMod2 f n / n = Q * rootCountMod2 f n + R * rootCountMod2 f n / n := by
    rw [hXEq]; field_simp
  have hρ : (0 : ℝ) ≤ rootCountMod2 f n := by positivity
  have hRemLe : (R : ℝ) * rootCountMod2 f n / n ≤ rootCountMod2 f n := by
    rw [div_le_iff₀ hn', mul_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hR) hρ
  have hRemNonneg : (0 : ℝ) ≤ R * rootCountMod2 f n / n := by positivity
  have hD' : (divisibleValueCount f n R : ℝ) ≤ rootCountMod2 f n := by exact_mod_cast hD
  rw [hc, hsplit]
  push_cast
  rw [abs_le]
  constructor <;> nlinarith [(Nat.cast_nonneg (divisibleValueCount f n R) : (0 : ℝ) ≤ _)]

end ArithmeticCore.PolynomialValues2
