/- Reading edition
P.M84047 · How close can a power of a/b come to an integer?

Let a > b ≥ 2 be coprime integers, let k ≥ 1 and let q be any integer. Assume the integer abc
inequality for some ε > 0 with a constant K ≥ 1, and the usual properties of rad, the product
of the distinct prime divisors. Write T = |(a/b)ᵏ − q|. The result is
  a^(−kε) / (K (2ab)^(1 + ε)) ≤ T^(1 + ε).

Put r = aᵏ − q bᵏ, so T = |r| / bᵏ. If r were 0, then bᵏ would divide aᵏ. This is impossible
for coprime a and b with b ≥ 2 (source lines 11–19). So abc may be applied to
  q bᵏ + r − aᵏ = 0
once q ≠ 0 is known.

The case T ≥ 1 needs no abc (lines 86–90). The left side is at most 1, because K ≥ 1, 2ab ≥ 1
and a ≥ 1. This is where K ≥ 1 is used. If T < 1, then |r| < bᵏ < aᵏ, and q bᵏ = aᵏ − r gives
q > 0 and q bᵏ ≤ 2aᵏ (lines 91–97). Both use b < a.

The radical (lines 21–52 and 103–115). Let g be the gcd of q bᵏ and r, and let ρ be the radical
of the product of the three quotients by g. The bound rad(r/g) ≤ |r/g| lets us combine
this factor with g to get |r|. Powers do not change a radical, so
  g ρ ≤ rad(q bᵏ) · |r| · rad(aᵏ) ≤ q b |r| a.
For (3/2)³ and q = 3 we have r = 27 − 24 = 3, g = 3 and the quotients 8, 1, −9. So ρ = 6, and
g ρ = 18 is below q b |r| a = 54.

Combining the bounds (lines 54–64 and 116–144). Since |r| = T bᵏ, the last product equals
(q bᵏ) T ab, which is at most 2ab aᵏ T. As g ≤ g^(1 + ε), abc gives
  aᵏ ≤ K (2ab · aᵏ T)^(1 + ε).
Dividing by aᵏ leaves 1 ≤ K (2ab)^(1 + ε) a^(kε) T^(1 + ε), which is the claim. On the left of
the original bound, only a^(−kε) depends on k. P.M23335 takes a/b = 3/2 and ε = 1/4.
-/

module

public import P.Consequences.A.AbcCorollaryBoundsAndImplications

@[expose] public section

namespace ArithmeticResults

open StatementData

private theorem coprime_pow_sub_mul_pow_ne_zero {a b k : ℕ} (q : ℤ) (hb : 2 ≤ b) (hab : a.Coprime b)
    (hk : 1 ≤ k) : (a : ℤ) ^ k - q * (b : ℤ) ^ k ≠ 0 := by
  intro h
  have hdvd : b ^ k ∣ a ^ k := by
    rw [← Int.natCast_dvd_natCast]
    push_cast
    exact ⟨q, by linarith⟩
  have h1 := ((Nat.Coprime.pow k k hab).symm).eq_one_of_dvd hdvd
  rcases Nat.pow_eq_one.mp h1 with h | h <;> omega

private theorem gcd_mul_reduced_radical_le (hR : NaturalRadicalProperties) {x y z : ℤ} (h : x + y + z = 0)
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    Int.gcd x y * integerRadical (x / Int.gcd x y * (y / Int.gcd x y) * (z / Int.gcd x y)) ≤
      integerRadical x * y.natAbs * integerRadical z := by
  obtain ⟨hmul, -, hle, hdvd⟩ := hR
  set g := Int.gcd x y
  have hg : (g : ℤ) ≠ 0 := by exact_mod_cast (Int.gcd_pos_of_ne_zero_left y hx).ne'
  obtain ⟨x', hx'⟩ : (g : ℤ) ∣ x := Int.gcd_dvd_left x y
  obtain ⟨y', hy'⟩ : (g : ℤ) ∣ y := Int.gcd_dvd_right x y
  obtain ⟨z', hz'⟩ : (g : ℤ) ∣ z := by
    rw [show z = -(x + y) by linarith]
    exact (dvd_add ⟨x', hx'⟩ ⟨y', hy'⟩).neg_right
  have hDivCancel : ∀ w w' : ℤ, w = g * w' → w / g = w' := by
    rintro w w' rfl
    exact Int.mul_ediv_cancel_left _ hg
  rw [hDivCancel x x' hx', hDivCancel y y' hy', hDivCancel z z' hz']
  have hy0 : y' ≠ 0 := by rintro rfl; simp_all
  have hxr : abcRadical x'.natAbs ≤ abcRadical x.natAbs := hdvd _ _
    (Int.natAbs_dvd_natAbs.mpr (Dvd.intro_left _ hx'.symm)) (Int.natAbs_ne_zero.mpr hx)
  have hzr : abcRadical z'.natAbs ≤ abcRadical z.natAbs := hdvd _ _
    (Int.natAbs_dvd_natAbs.mpr (Dvd.intro_left _ hz'.symm)) (Int.natAbs_ne_zero.mpr hz)
  have hyr : abcRadical y'.natAbs ≤ y'.natAbs := hle _ (Int.natAbs_pos.mpr hy0)
  unfold integerRadical
  rw [Int.natAbs_mul, Int.natAbs_mul]
  calc g * abcRadical (x'.natAbs * y'.natAbs * z'.natAbs)
      ≤ g * (abcRadical x'.natAbs * abcRadical y'.natAbs * abcRadical z'.natAbs) := by
        gcongr
        exact (hmul _ _).trans (Nat.mul_le_mul_right _ (hmul _ _))
    _ ≤ g * (abcRadical x.natAbs * y'.natAbs * abcRadical z.natAbs) := by gcongr
    _ = abcRadical x.natAbs * y.natAbs * abcRadical z.natAbs := by
        rw [hy', Int.natAbs_mul, Int.natAbs_natCast]
        ring

private theorem mul_rpow_le_of_mul_le {g R P : ℕ} {K ε : ℝ} (hε : 0 ≤ ε) (hK : 0 ≤ K)
    (hg : 1 ≤ g) (h : g * R ≤ P) : K * g * (R : ℝ) ^ (1 + ε) ≤ K * (P : ℝ) ^ (1 + ε) := by
  have hGRpowLe : (g : ℝ) * (R : ℝ) ^ (1 + ε) ≤ (P : ℝ) ^ (1 + ε) :=
    calc (g : ℝ) * (R : ℝ) ^ (1 + ε) ≤ (g : ℝ) ^ (1 + ε) * (R : ℝ) ^ (1 + ε) := by
          gcongr
          exact Real.self_le_rpow_of_one_le (by exact_mod_cast hg) (by linarith)
      _ = ((g * R : ℕ) : ℝ) ^ (1 + ε) := by
          rw [Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity)]
      _ ≤ (P : ℝ) ^ (1 + ε) := by gcongr
  rw [mul_assoc]
  gcongr

theorem rational_power_gap_of_integer_abc : RationalPowerGapOfIntegerAbc := by
  intro hR ε K hε hK hE a b k q hb hba hab hk
  obtain ⟨hmul, hRadicalPow, hle, -⟩ := id hR
  have ha : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
  have hbCastPos : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hPowPos : (0 : ℝ) < (b : ℝ) ^ k := by positivity
  have hak : (0 : ℝ) < (a : ℝ) ^ k := by positivity
  set r : ℤ := (a : ℤ) ^ k - q * (b : ℤ) ^ k with hr
  have hr0 : r ≠ 0 := coprime_pow_sub_mul_pow_ne_zero q hb hab hk
  set T := |((a : ℝ) / b) ^ k - q| with hT
  have hTEq : T = |(r : ℝ)| / (b : ℝ) ^ k := by
    rw [hT, hr, ← abs_of_pos hPowPos, ← abs_div]
    congr 1
    push_cast
    rw [eq_div_iff hPowPos.ne', sub_mul, div_pow, div_mul_cancel₀ _ hPowPos.ne']
  have hOneLeTwoAB : (1 : ℝ) ≤ 2 * a * b := by
    have : (1 : ℝ) ≤ a := by exact_mod_cast (show 1 ≤ a by omega)
    have : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
    nlinarith
  have key : 1 ≤ K * (2 * a * b) ^ (1 + ε) * (a : ℝ) ^ ((k : ℝ) * ε) * T ^ (1 + ε) := by
    rcases le_or_gt 1 T with hTOne | hTOne
    · refine one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le hK (Real.one_le_rpow hOneLeTwoAB (by linarith)))
        (Real.one_le_rpow (by exact_mod_cast (show 1 ≤ a by omega)) (by positivity)))
        (Real.one_le_rpow hTOne (by linarith))
    have hAbsRLt : |(r : ℝ)| < (b : ℝ) ^ k := by rwa [hTEq, div_lt_one hPowPos] at hTOne
    have hqb : (q : ℝ) * (b : ℝ) ^ k = (a : ℝ) ^ k - r := by rw [hr]; push_cast; ring
    have hPowLt : (b : ℝ) ^ k < (a : ℝ) ^ k :=
      pow_lt_pow_left₀ (by exact_mod_cast hba) hbCastPos.le (by omega)
    have hAbsBounds := abs_lt.mp hAbsRLt
    have hq : (0 : ℝ) < q := (mul_pos_iff_of_pos_right hPowPos).mp (by linarith)
    have hQPowLe : (q : ℝ) * b ^ k ≤ 2 * a ^ k := by linarith [hAbsBounds.1]
    have hQNeZero : q ≠ 0 := by exact_mod_cast hq.ne'
    have hbz : (b : ℤ) ^ k ≠ 0 := pow_ne_zero _ (by exact_mod_cast hbCastPos.ne')
    have hAPowNeZero : (a : ℤ) ^ k ≠ 0 := pow_ne_zero _ (by exact_mod_cast ha.ne')
    have hsum : q * (b : ℤ) ^ k + r + -(a : ℤ) ^ k = 0 := by rw [hr]; ring
    have hAbcApplied := hE _ _ _ hsum (mul_ne_zero hQNeZero hbz) hr0 (neg_ne_zero.mpr hAPowNeZero)
    have hGcdMulRadicalLe := gcd_mul_reduced_radical_le hR hsum (mul_ne_zero hQNeZero hbz) hr0
      (neg_ne_zero.mpr hAPowNeZero)
    have hx : integerRadical (q * (b : ℤ) ^ k) ≤ q.natAbs * b := by
      unfold integerRadical
      rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
      calc abcRadical (q.natAbs * b ^ k) ≤ abcRadical q.natAbs * abcRadical (b ^ k) := hmul _ _
        _ = abcRadical q.natAbs * abcRadical b := by rw [hRadicalPow _ _ hk]
        _ ≤ q.natAbs * b := Nat.mul_le_mul (hle _ (Int.natAbs_pos.mpr hQNeZero)) (hle _ (by omega))
    have hz : integerRadical (-(a : ℤ) ^ k) ≤ a := by
      unfold integerRadical
      rw [Int.natAbs_neg, Int.natAbs_pow, Int.natAbs_natCast, hRadicalPow _ _ hk]
      exact hle _ (by omega)
    have hRadicalLe := hGcdMulRadicalLe.trans (Nat.mul_le_mul (Nat.mul_le_mul_right r.natAbs hx) hz)
    have h1 : (a : ℝ) ^ k ≤ K * ((q.natAbs * b * r.natAbs * a : ℕ) : ℝ) ^ (1 + ε) := by
      refine le_trans (le_trans ?_ hAbcApplied) (mul_rpow_le_of_mul_le hε.le (by linarith)
        (Int.gcd_pos_of_ne_zero_left _ (mul_ne_zero hQNeZero hbz)) hRadicalLe)
      push_cast
      exact le_max_of_le_right (le_max_of_le_right (le_abs.mpr (Or.inr (neg_neg _).ge)))
    have hTNonneg : 0 ≤ T := abs_nonneg _
    have hP : ((q.natAbs * b * r.natAbs * a : ℕ) : ℝ) ≤ 2 * a * b * (a : ℝ) ^ k * T := by
      rw [hTEq, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_natAbs, Nat.cast_natAbs,
        Int.cast_abs, Int.cast_abs, abs_of_pos hq]
      calc (q : ℝ) * b * |(r : ℝ)| * a = (q * b ^ k) * (|(r : ℝ)| / b ^ k) * (a * b) := by
            field_simp
        _ ≤ (2 * a ^ k) * (|(r : ℝ)| / b ^ k) * (a * b) := by gcongr
        _ = 2 * a * b * (a : ℝ) ^ k * (|(r : ℝ)| / b ^ k) := by ring
    have hsplit : (2 * a * b * (a : ℝ) ^ k * T) ^ (1 + ε) =
        (2 * a * b) ^ (1 + ε) * ((a : ℝ) ^ k * (a : ℝ) ^ ((k : ℝ) * ε)) * T ^ (1 + ε) := by
      rw [Real.mul_rpow (by positivity) hTNonneg, Real.mul_rpow (by positivity) (by positivity),
        Real.rpow_add hak, Real.rpow_one, Real.rpow_mul ha.le, Real.rpow_natCast]
    refine le_of_mul_le_mul_left ?_ hak
    calc (a : ℝ) ^ k * 1 = (a : ℝ) ^ k := mul_one _
      _ ≤ K * (2 * a * b * (a : ℝ) ^ k * T) ^ (1 + ε) := h1.trans (by gcongr)
      _ = _ := by rw [hsplit]; ring
  calc (a : ℝ) ^ (-((k : ℝ) * ε)) / (K * (2 * a * b) ^ (1 + ε))
      = 1 / (K * (2 * a * b) ^ (1 + ε) * (a : ℝ) ^ ((k : ℝ) * ε)) := by
        rw [Real.rpow_neg ha.le]
        field_simp
    _ ≤ T ^ (1 + ε) := by
        rw [div_le_iff₀ (by positivity)]
        calc (1 : ℝ) ≤ _ := key
          _ = _ := by ring

end ArithmeticResults
