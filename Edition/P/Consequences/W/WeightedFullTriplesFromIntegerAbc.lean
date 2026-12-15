/- Reading edition
P.M74159 · What does abc say about Au + Bv = Cw when u, v, w are p-, q- and r-full?

Here A, B, C, u, v, w are nonzero integers with gcd(u, v, w) = 1, and p, q, r ≥ 1. Assume the
integer abc inequality for some ε > 0 with constant K. Let M be the largest of |Au|, |Bv|, |Cw|,
let X = |ABC| and S = 1/p + 1/q + 1/r. The result is M^(1 − (1 + ε)S) ≤ K X^(2 + ε). It bounds M
when (1 + ε)S < 1.

Common factor (source lines 10–22 and 58–63). Let g = gcd(Au, Bv). It divides Cw as well.
Only the triple u, v, w is assumed coprime, so u and v may share a factor. Choose integers
with αu + βv + γw = 1 and multiply by ABC. Each term on the left is then a multiple of Au, Bv
or Cw, so g divides ABC and g ≤ X. In 2 · 3 + 1 · 4 = 2 · 5 we have g = 2 and ABC = 4.

Radical (lines 33–41 and 68–111). The three terms divided by g have a product dividing
ABC · uvw. A p-full number u satisfies rad(u)^p ≤ |u|, and |u| ≤ |Au| ≤ M since |A| ≥ 1.
Hence rad(u) ≤ M^(1/p), and likewise for v and w. Nothing is assumed about the primes of ABC,
and rad(ABC) is bounded by X itself. Together the radical is at most X · M^S.

Conclusion (lines 112–130). The integer abc inequality of P.M00895 gives
M ≤ K g (X M^S)^(1 + ε) ≤ K X^(2 + ε) M^((1 + ε)S). One factor X comes from g and the power
X^(1 + ε) from the radical. Dividing by the power of M gives the result.
-/

module
public import P.Consequences.A.AbcCorollaryBoundsAndImplications

public section

namespace ArithmeticResults

open StatementData

private theorem weighted_gcd_dvd_coeff_product {A B C u v w : ℤ}
    (hgcd : Int.gcd (Int.gcd u v) w = 1) (heq : A * u + B * v = C * w) :
    (Int.gcd (A * u) (B * v) : ℤ) ∣ A * B * C := by
  have hu : (Int.gcd (A * u) (B * v) : ℤ) ∣ A * u := Int.gcd_dvd_left _ _
  have hWitness : (Int.gcd (A * u) (B * v) : ℤ) ∣ B * v := Int.gcd_dvd_right _ _
  have hw : (Int.gcd (A * u) (B * v) : ℤ) ∣ C * w := heq ▸ dvd_add hu hWitness
  obtain ⟨x, y, hxy⟩ := Int.isCoprime_iff_gcd_eq_one.mpr hgcd
  rw [Int.gcd_eq_gcd_ab u v] at hxy
  have hProdNeZero5 : A * B * C = A * u * (B * C * x * u.gcdA v) + B * v * (A * C * x * u.gcdB v) +
      C * w * (A * B * y) := by
    linear_combination (-(A * B * C)) * hxy
  rw [hProdNeZero5]
  exact dvd_add (dvd_add (hu.mul_right _) (hWitness.mul_right _)) (hw.mul_right _)

private theorem integer_radical_mul_le (h : NaturalRadicalProperties) (x y : ℤ) :
    integerRadical (x * y) ≤ integerRadical x * integerRadical y := by
  unfold integerRadical
  rw [Int.natAbs_mul]
  exact h.1 _ _

private theorem int_div_dvd_of_dvd {x g : ℤ} (hg : g ∣ x) : x / g ∣ x :=
  ⟨g, (Int.ediv_mul_cancel hg).symm⟩

private theorem integer_radical_le_rpow_of_k_full (hKFullBound : KFullRadicalPowerBound) {k : ℕ} (hk : 1 ≤ k) {x : ℤ} {M : ℝ}
    (hx : IsKFull k x.natAbs) (hM : |(x : ℝ)| ≤ M) : (integerRadical x : ℝ) ≤ M ^ ((1 : ℝ) / k) := by
  have hRadPowLe : ((integerRadical x : ℝ)) ^ k ≤ M := by
    calc (integerRadical x : ℝ) ^ k ≤ (x.natAbs : ℝ) := by exact_mod_cast hKFullBound k _ hx
      _ = |(x : ℝ)| := by simp [Nat.cast_natAbs]
      _ ≤ M := hM
  calc (integerRadical x : ℝ) = ((integerRadical x : ℝ) ^ k) ^ ((1 : ℝ) / k) := by
        rw [one_div, Real.pow_rpow_inv_natCast (Nat.cast_nonneg _) (by omega)]
    _ ≤ M ^ ((1 : ℝ) / k) := by gcongr

theorem weighted_full_triple_of_integer_abc : WeightedFullTripleOfIntegerAbc := by
  intro hAbc hKFullBound ε K hε hK A B C u v w p q r hp hq hr h0 hgcd hu hWitness hw heq
  have hNe := h0
  simp only [mul_ne_zero_iff] at hNe
  obtain ⟨⟨⟨⟨⟨hA, hB⟩, hC⟩, hu0⟩, hvNe⟩, hw0⟩ := hNe
  have hProdNeZero5 : A * B * C ≠ 0 := mul_ne_zero (mul_ne_zero hA hB) hC
  have key := hK (A * u) (B * v) (-(C * w)) (by linear_combination heq) (mul_ne_zero hA hu0)
    (mul_ne_zero hB hvNe) (neg_ne_zero.mpr (mul_ne_zero hC hw0))
  set g : ℕ := Int.gcd (A * u) (B * v)
  set M : ℝ := max |(A : ℝ) * u| (max |(B : ℝ) * v| |(C : ℝ) * w|) with hMDef
  set X : ℝ := |(A : ℝ) * B * C| with hX
  set S : ℝ := (1 : ℝ) / p + 1 / q + 1 / r with hS
  have hmax : ((max |A * u| (max |B * v| |-(C * w)|) : ℤ) : ℝ) = M := by
    simp [hMDef, abs_neg]
  rw [hmax] at key
  have hGDvd2 : (g : ℤ) ∣ A * B * C := weighted_gcd_dvd_coeff_product hgcd heq
  have hgLeX : (g : ℝ) ≤ X := by
    have h := Nat.le_of_dvd (Int.natAbs_pos.mpr hProdNeZero5) (Int.natAbs_dvd_natAbs.mpr hGDvd2)
    rw [Int.natAbs_natCast] at h
    calc (g : ℝ) ≤ ((A * B * C).natAbs : ℝ) := by exact_mod_cast h
      _ = X := by simp [hX, Nat.cast_natAbs]
  have hX1 : 1 ≤ X := by
    have h : (1 : ℤ) ≤ |A * B * C| := Int.one_le_abs hProdNeZero5
    simp only [hX]
    exact_mod_cast h
  have huLe : |(u : ℝ)| ≤ M := by
    have h : (1 : ℝ) ≤ |(A : ℝ)| := by exact_mod_cast Int.one_le_abs hA
    calc |(u : ℝ)| ≤ |(A : ℝ)| * |(u : ℝ)| := le_mul_of_one_le_left (abs_nonneg _) h
      _ = |(A : ℝ) * u| := (abs_mul _ _).symm
      _ ≤ M := le_max_left _ _
  have hvLe : |(v : ℝ)| ≤ M := by
    have h : (1 : ℝ) ≤ |(B : ℝ)| := by exact_mod_cast Int.one_le_abs hB
    calc |(v : ℝ)| ≤ |(B : ℝ)| * |(v : ℝ)| := le_mul_of_one_le_left (abs_nonneg _) h
      _ = |(B : ℝ) * v| := (abs_mul _ _).symm
      _ ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hwLe : |(w : ℝ)| ≤ M := by
    have h : (1 : ℝ) ≤ |(C : ℝ)| := by exact_mod_cast Int.one_le_abs hC
    calc |(w : ℝ)| ≤ |(C : ℝ)| * |(w : ℝ)| := le_mul_of_one_le_left (abs_nonneg _) h
      _ = |(C : ℝ) * w| := (abs_mul _ _).symm
      _ ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have hMPos : 0 < M := lt_of_lt_of_le (by simpa using hu0) huLe
  have hga : (g : ℤ) ∣ A * u := Int.gcd_dvd_left _ _
  have hgb : (g : ℤ) ∣ B * v := Int.gcd_dvd_right _ _
  have hgDvd : (g : ℤ) ∣ -(C * w) := dvd_neg.mpr (heq ▸ dvd_add hga hgb)
  have hRadLe : integerRadical (A * u / g * (B * v / g) * (-(C * w) / g)) ≤
      (A * B * C).natAbs * integerRadical u * integerRadical v * integerRadical w := by
    have hdvd : A * u / g * (B * v / g) * (-(C * w) / g) ∣ A * B * C * u * v * w := by
      rw [show A * B * C * u * v * w = -(A * u * (B * v) * (-(C * w))) by ring, dvd_neg]
      exact mul_dvd_mul (mul_dvd_mul (int_div_dvd_of_dvd hga) (int_div_dvd_of_dvd hgb)) (int_div_dvd_of_dvd hgDvd)
    calc _ ≤ integerRadical (A * B * C * u * v * w) :=
          hAbc.2.2.2 _ _ (Int.natAbs_dvd_natAbs.mpr hdvd) (Int.natAbs_ne_zero.mpr h0)
      _ ≤ integerRadical (A * B * C) * integerRadical u * integerRadical v * integerRadical w :=
          (integer_radical_mul_le hAbc _ _).trans (Nat.mul_le_mul_right _ ((integer_radical_mul_le hAbc _ _).trans
            (Nat.mul_le_mul_right _ (integer_radical_mul_le hAbc _ _))))
      _ ≤ (A * B * C).natAbs * integerRadical u * integerRadical v * integerRadical w := by
          gcongr
          exact hAbc.2.2.1 _ (Int.natAbs_pos.mpr hProdNeZero5)
  set R : ℝ := (integerRadical (A * u / g * (B * v / g) * (-(C * w) / g)) : ℝ) with hRDef
  have hR : R ≤ X * M ^ S := by
    calc R ≤ ((A * B * C).natAbs : ℝ) * integerRadical u * integerRadical v * integerRadical w := by
          rw [hRDef]
          exact_mod_cast hRadLe
      _ ≤ X * M ^ ((1 : ℝ) / p) * M ^ ((1 : ℝ) / q) * M ^ ((1 : ℝ) / r) := by
          rw [show ((A * B * C).natAbs : ℝ) = X by simp [hX, Nat.cast_natAbs]]
          gcongr
          · exact integer_radical_le_rpow_of_k_full hKFullBound hp hu huLe
          · exact integer_radical_le_rpow_of_k_full hKFullBound hq hWitness hvLe
          · exact integer_radical_le_rpow_of_k_full hKFullBound hr hw hwLe
      _ = X * M ^ S := by rw [hS, Real.rpow_add hMPos, Real.rpow_add hMPos]; ring
  have hK0 : 0 < K := by
    by_contra h
    have hneg : K * g * R ^ (1 + ε) ≤ 0 := by
      rw [mul_assoc]
      exact mul_nonpos_of_nonpos_of_nonneg (not_lt.mp h) (by positivity)
    linarith
  have hRPowLe : R ^ (1 + ε) ≤ X ^ (1 + ε) * M ^ (S * (1 + ε)) := by
    calc R ^ (1 + ε) ≤ (X * M ^ S) ^ (1 + ε) := by gcongr
      _ = X ^ (1 + ε) * M ^ (S * (1 + ε)) := by
          rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hMPos.le]
  have hMLe : M ≤ K * X ^ (2 + ε) * M ^ ((1 + ε) * S) := by
    calc M ≤ K * g * R ^ (1 + ε) := key
      _ ≤ K * X * (X ^ (1 + ε) * M ^ (S * (1 + ε))) := by gcongr
      _ = K * X ^ (2 + ε) * M ^ ((1 + ε) * S) := by
          rw [show (2 : ℝ) + ε = 1 + (1 + ε) by ring, Real.rpow_add (by linarith : 0 < X) 1 (1 + ε),
            Real.rpow_one, mul_comm S]
          ring
  rw [Real.rpow_sub hMPos, Real.rpow_one, div_le_iff₀ (Real.rpow_pos_of_pos hMPos _)]
  exact hMLe

end ArithmeticResults
