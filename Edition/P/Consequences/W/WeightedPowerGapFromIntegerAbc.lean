/- Reading edition
P.M21766 · How does abc keep Axᵐ and Byⁿ apart?

Take nonzero integers A, B, x, y and positive exponents m, n. Suppose k = Axᵐ − Byⁿ ≠ 0.
Write M = max(|Axᵐ|, |Byⁿ|) and let rad be the product of the distinct prime divisors.
For ε > 0 the integer abc inequality with constant K and the radical properties give
  M^(1 − (1 + ε)(1/m + 1/n)) ≤ K (rad(AB) |k|)^(1 + ε).

Apply abc to the three numbers Axᵐ, −Byⁿ and −k, which have sum 0. They may share a factor.
Let g be the gcd of the first two and ρ the radical of the product of the three quotients by
g. The hypothesis then reads M ≤ K g ρ^(1 + ε).

Where the factor g goes (source lines 10–36). Since g divides k, we have |k| = g · |k/g|. The
quotient k/g enters ρ only through the trivial bound rad(k/g) ≤ |k/g|, and multiplying by g
turns this into |k|. The quotients of Axᵐ and Byⁿ contribute at most the radical of Axᵐ · Byⁿ.
Powers do not change a radical, so this is at most rad(AB) |x| |y| (lines 38–53). Together
  g ρ ≤ rad(AB) |k| · |x| |y|.
For 3³ − 3² = 18 we have g = 9 and the quotients 3, −1, −2, so ρ = 6. The left side is 54 and
the right side is 18 · 3 · 3 = 162.

Back to M (lines 55–65 and 94–125). As |A| ≥ 1 and |B| ≥ 1, |x| ≤ M^(1/m) and |y| ≤ M^(1/n).
Also g ≤ g^(1 + ε), so M ≤ K (gρ)^(1 + ε). Inserting the bounds for g ρ, |x| and |y| gives
  M ≤ K (rad(AB) |k|)^(1 + ε) · M^((1 + ε)(1/m + 1/n)),
and dividing by the last power of M finishes the proof. Multiplying the inequalities needs
K ≥ 0, which follows from 0 < M ≤ K g ρ^(1 + ε) (lines 88–93).

The bound limits M only when (1 + ε)(1/m + 1/n) < 1. This never happens for m = n = 2. The
next modules choose ε with this in mind: P.M13916 for cubes and squares, P.M27249 for a fixed
difference k and P.M61600 for all perfect powers.
-/

module
public import P.Consequences.A.AbcCorollaryBoundsAndImplications

@[expose] public section

namespace ArithmeticResults

open StatementData

private theorem gcd_mul_radical_reduced_triple_le (hRad2 : NaturalRadicalProperties) {a b c : ℤ} (habc : a + b + c = 0)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    Int.gcd a b * integerRadical (a / Int.gcd a b * (b / Int.gcd a b) * (c / Int.gcd a b)) ≤
      abcRadical (a.natAbs * b.natAbs) * c.natAbs := by
  obtain ⟨hmul, -, hle, hdvd⟩ := hRad2
  have hga : (Int.gcd a b : ℤ) ∣ a := Int.gcd_dvd_left a b
  have hgb : (Int.gcd a b : ℤ) ∣ b := Int.gcd_dvd_right a b
  have hGcdDvd : (Int.gcd a b : ℤ) ∣ c := by
    rw [show c = -(a + b) by linarith]
    exact (dvd_add hga hgb).neg_right
  have habs : ∀ d : ℤ, (Int.gcd a b : ℤ) ∣ d →
      d.natAbs = Int.gcd a b * (d / Int.gcd a b).natAbs := fun d hd => by
    conv_lhs => rw [← Int.mul_ediv_cancel' hd]
    rw [Int.natAbs_mul, Int.natAbs_natCast]
  have hw : 0 < (c / Int.gcd a b).natAbs := by
    refine Int.natAbs_pos.mpr fun h => hc ?_
    rw [← Int.mul_ediv_cancel' hGcdDvd, h, mul_zero]
  have hab : a.natAbs * b.natAbs ≠ 0 := by positivity
  rw [integerRadical, Int.natAbs_mul, Int.natAbs_mul, habs c hGcdDvd]
  calc Int.gcd a b * abcRadical ((a / Int.gcd a b).natAbs * (b / Int.gcd a b).natAbs *
          (c / Int.gcd a b).natAbs)
      ≤ Int.gcd a b * (abcRadical (a.natAbs * b.natAbs) * (c / Int.gcd a b).natAbs) := by
        refine Nat.mul_le_mul_left _ ((hmul _ _).trans (Nat.mul_le_mul (hdvd _ _ ?_ hab)
          (hle _ hw)))
        rw [habs a hga, habs b hgb]
        exact mul_dvd_mul (Dvd.intro_left _ rfl) (Dvd.intro_left _ rfl)
    _ = abcRadical (a.natAbs * b.natAbs) * (Int.gcd a b * (c / Int.gcd a b).natAbs) := by ring

private theorem naturalRadical_mul_pow_le (hRad2 : NaturalRadicalProperties) {A B x y : ℤ} {m n : ℕ} (hx : x ≠ 0)
    (hy : y ≠ 0) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    abcRadical ((A * x ^ m).natAbs * (B * y ^ n).natAbs) ≤ integerRadical (A * B) * x.natAbs * y.natAbs := by
  obtain ⟨hmul, hRadProp, hle, -⟩ := hRad2
  have h : (A * x ^ m).natAbs * (B * y ^ n).natAbs =
      (A * B).natAbs * x.natAbs ^ m * y.natAbs ^ n := by
    simp only [Int.natAbs_mul, Int.natAbs_pow]
    ring
  rw [h]
  calc abcRadical ((A * B).natAbs * x.natAbs ^ m * y.natAbs ^ n)
      ≤ abcRadical ((A * B).natAbs) * abcRadical (x.natAbs ^ m) * abcRadical (y.natAbs ^ n) :=
        (hmul _ _).trans (Nat.mul_le_mul_right _ (hmul _ _))
    _ ≤ integerRadical (A * B) * x.natAbs * y.natAbs := by
        rw [hRadProp _ _ hm, hRadProp _ _ hn]
        exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (hle _ (Int.natAbs_pos.mpr hx)))
          (hle _ (Int.natAbs_pos.mpr hy))

private theorem natAbs_rpow_le_of_pow_le {x : ℤ} {m : ℕ} {ε M : ℝ} (hε : 0 < ε) (hm : 1 ≤ m)
    (h : (x.natAbs : ℝ) ^ m ≤ M) :
    (x.natAbs : ℝ) ^ (1 + ε) ≤ M ^ ((1 : ℝ) / m * (1 + ε)) := by
  have hx : (x.natAbs : ℝ) ≤ M ^ ((1 : ℝ) / m) := by
    calc (x.natAbs : ℝ) = ((x.natAbs : ℝ) ^ m) ^ ((m : ℝ)⁻¹) :=
          (Real.pow_rpow_inv_natCast (by positivity) (by omega)).symm
      _ ≤ M ^ ((1 : ℝ) / m) := by
          rw [one_div]
          exact Real.rpow_le_rpow (by positivity) h (by positivity)
  rw [Real.rpow_mul ((pow_nonneg (Nat.cast_nonneg _) m).trans h)]
  exact Real.rpow_le_rpow (by positivity) hx (by linarith)

theorem weighted_power_gap_of_integer_abc : WeightedPowerGapOfIntegerAbc := by
  intro hRad2 ε K hε hcf A B x y m n hA hB hx hy hm hn hk
  have ha : A * x ^ m ≠ 0 := mul_ne_zero hA (pow_ne_zero _ hx)
  have hb : -(B * y ^ n) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero hB (pow_ne_zero _ hy))
  have hc : -(A * x ^ m - B * y ^ n) ≠ 0 := neg_ne_zero.mpr hk
  have hsum : A * x ^ m + -(B * y ^ n) + -(A * x ^ m - B * y ^ n) = 0 := by ring
  have hbound := hcf _ _ _ hsum ha hb hc
  have hBound := gcd_mul_radical_reduced_triple_le hRad2 hsum ha hb hc
  rw [Int.natAbs_neg, Int.natAbs_neg] at hBound
  replace hBound := hBound.trans (Nat.mul_le_mul_right _
    (naturalRadical_mul_pow_le (A := A) (B := B) hRad2 hx hy hm hn))
  set g := Int.gcd (A * x ^ m) (-(B * y ^ n))
  set ρ := integerRadical (A * x ^ m / g * (-(B * y ^ n) / g) * (-(A * x ^ m - B * y ^ n) / g))
  set M := max |(A : ℝ) * (x : ℝ) ^ m| |(B : ℝ) * (y : ℝ) ^ n|
  have hMPos : 0 < M := lt_max_of_lt_left (abs_pos.mpr (by exact_mod_cast ha))
  have hM : M ≤ K * g * (ρ : ℝ) ^ (1 + ε) := by
    refine le_trans ?_ hbound
    push_cast
    simp only [abs_neg]
    exact max_le_max le_rfl (le_max_left _ _)
  have hg : (1 : ℝ) ≤ g := by exact_mod_cast Int.gcd_pos_of_ne_zero_left _ ha
  have hK : 0 ≤ K := by
    by_contra hK
    have : K * g * (ρ : ℝ) ^ (1 + ε) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
        (by positivity)
    linarith
  have hMonomialBound3 (z C : ℤ) (j : ℕ) (hC : C ≠ 0) (hj : |(C : ℝ) * (z : ℝ) ^ j| ≤ M) :
      (z.natAbs : ℝ) ^ j ≤ M := by
    refine le_trans ?_ hj
    rw [abs_mul, abs_pow, Nat.cast_natAbs, Int.cast_abs]
    exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast Int.one_le_abs hC)
  have hxBound := natAbs_rpow_le_of_pow_le hε hm (hMonomialBound3 x A m hA (le_max_left _ _))
  have hyBound := natAbs_rpow_le_of_pow_le hε hn (hMonomialBound3 y B n hB (le_max_right _ _))
  set R : ℝ := (integerRadical (A * B) : ℝ) * |((A * x ^ m - B * y ^ n : ℤ) : ℝ)|
  have hR : 0 ≤ R := by positivity
  have hgRho : (g : ℝ) * ρ ≤ R * ((x.natAbs : ℝ) * y.natAbs) := by
    calc (g : ℝ) * ρ ≤ ((integerRadical (A * B) * x.natAbs * y.natAbs *
          (A * x ^ m - B * y ^ n).natAbs : ℕ) : ℝ) := by exact_mod_cast hBound
      _ = _ := by
          push_cast [R, Nat.cast_natAbs, Int.cast_abs]
          ring
  have hMBound : M ≤ K * R ^ (1 + ε) * M ^ ((1 + ε) * ((1 : ℝ) / m + 1 / n)) := by
    calc M ≤ K * g * (ρ : ℝ) ^ (1 + ε) := hM
      _ ≤ K * ((g : ℝ) * ρ) ^ (1 + ε) := by
          rw [Real.mul_rpow (by positivity) (by positivity), ← mul_assoc]
          gcongr
          exact Real.self_le_rpow_of_one_le hg (by linarith)
      _ ≤ K * (R * ((x.natAbs : ℝ) * y.natAbs)) ^ (1 + ε) := by gcongr
      _ ≤ K * R ^ (1 + ε) * (M ^ ((1 : ℝ) / m * (1 + ε)) * M ^ ((1 : ℝ) / n * (1 + ε))) := by
          rw [Real.mul_rpow hR (by positivity), ← mul_assoc]
          gcongr
          rw [Real.mul_rpow (by positivity) (by positivity)]
          exact mul_le_mul hxBound hyBound (by positivity) (by positivity)
      _ = K * R ^ (1 + ε) * M ^ ((1 + ε) * ((1 : ℝ) / m + 1 / n)) := by
          rw [← Real.rpow_add hMPos]
          ring_nf
  rw [Real.rpow_sub hMPos, Real.rpow_one, div_le_iff₀ (Real.rpow_pos_of_pos hMPos _)]
  exact hMBound

end ArithmeticResults
