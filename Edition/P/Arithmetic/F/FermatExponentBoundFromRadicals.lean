/- Reading edition
Combines radical invariance under positive powers with a growth comparison for Zᴺ to bound
exponents in positive coprime solutions of Xᴺ + Yᴺ = Zᴺ.
-/

module
public import P.Arithmetic.E.EqualPowerSumsExplicitThreshold

@[expose] public section

namespace ArithmeticCore.ExplicitTowerInstances.ExplicitInequalities2

open StatementData

namespace FermatExponentBoundFromRadical

theorem natural_radical_le_self5 {m : ℕ} (hm : m ≠ 0) : abcRadical m ≤ m :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero hm) (by unfold abcRadical; exact Nat.prod_primeFactors_dvd m)

theorem natural_radical_pow2 (m : ℕ) {N : ℕ} (hN : N ≠ 0) : abcRadical (m ^ N) = abcRadical m := by
  unfold abcRadical
  rw [Nat.primeFactors_pow m hN]

theorem le_of_pow_le_pow {x z N : ℕ} (hN : N ≠ 0) (h : x ^ N ≤ z ^ N) : x ≤ z :=
  (Nat.pow_le_pow_iff_left hN).1 h

theorem two_le_of_sum_powers_eq_power {N X Y Z : ℕ} (hX : 0 < X) (hY : 0 < Y)
    (h : X ^ N + Y ^ N = Z ^ N) : 2 ≤ Z := by
  by_contra hDataZ
  have hOneLeZ : Z ^ N ≤ 1 := pow_le_one₀ (Nat.zero_le Z) (by omega)
  have hX1 : 1 ≤ X ^ N := Nat.one_le_pow _ _ hX
  have hYBound : 1 ≤ Y ^ N := Nat.one_le_pow _ _ hY
  omega

theorem exponent_lt_of_pow_le_mul_sixth {k N Z : ℕ} (hDataZ : 2 ≤ Z) (h : Z ^ N ≤ k * Z ^ 6) : N < k + 7 := by
  by_contra hN
  replace hN : k + 7 ≤ N := Nat.le_of_not_lt hN
  have hZPowSix : 0 < Z ^ 6 := by positivity
  have hsplit : Z ^ N = Z ^ (N - 6) * Z ^ 6 := by
    rw [← pow_add]; congr 1; omega
  have h1 : Z ^ (N - 6) ≤ k := by
    rw [hsplit] at h
    exact Nat.le_of_mul_le_mul_right h hZPowSix
  have h2 : 2 ^ (N - 6) ≤ Z ^ (N - 6) := Nat.pow_le_pow_left hDataZ _
  have h3 : 2 ^ (k + 1) ≤ 2 ^ (N - 6) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h4 : k < 2 ^ k := Nat.lt_two_pow_self
  have h5 : 2 ^ k ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

end FermatExponentBoundFromRadical

open FermatExponentBoundFromRadical in
theorem fermat_exponent_bound_of_radical : FermatExponentBoundFromRadical := by
  intro K hK N X Y Z hX hY hXY hsum hN
  have hNBound : N ≠ 0 := by omega
  have hZ2 : 2 ≤ Z := two_le_of_sum_powers_eq_power hX hY hsum
  have hXZ : X ≤ Z := le_of_pow_le_pow hNBound (by omega)
  have hZ3 : Y ≤ Z := le_of_pow_le_pow hNBound (by omega)
  have h := hK 0 (X ^ N) (Y ^ N) (Z ^ N) (by positivity) (by positivity)
    (Nat.Coprime.pow N N hXY) hsum
  have hExp : (1 : ℝ) + 1 / (((0 : ℕ) : ℝ) + 1) = ((2 : ℕ) : ℝ) := by norm_num
  rw [hExp, Real.rpow_natCast] at h
  have hMemRadical : abcRadical (X ^ N * Y ^ N * Z ^ N) ≤ Z ^ 3 := by
    rw [← mul_pow, ← mul_pow, natural_radical_pow2 _ hNBound]
    calc abcRadical (X * Y * Z) ≤ X * Y * Z := natural_radical_le_self5 (by positivity)
      _ ≤ Z * Z * Z := Nat.mul_le_mul (Nat.mul_le_mul hXZ hZ3) le_rfl
      _ = Z ^ 3 := by ring
  have hEstimate20 : Z ^ N ≤ K 0 * abcRadical (X ^ N * Y ^ N * Z ^ N) ^ 2 := by exact_mod_cast h
  have hbound : Z ^ N ≤ K 0 * Z ^ 6 := by
    calc Z ^ N ≤ K 0 * abcRadical (X ^ N * Y ^ N * Z ^ N) ^ 2 := hEstimate20
      _ ≤ K 0 * (Z ^ 3) ^ 2 := Nat.mul_le_mul le_rfl (Nat.pow_le_pow_left hMemRadical 2)
      _ = K 0 * Z ^ 6 := by ring
  have := exponent_lt_of_pow_le_mul_sixth hZ2 hbound
  omega

end ArithmeticCore.ExplicitTowerInstances.ExplicitInequalities2
