import SzpiroRationals.Basic

/-!
# Step 1: abc for signed integers

Reading edition of project 10, `P.M86726`. Assume `NaturalInequalityAt ε K`;
`gcdScaledAbcBound_of_abc` proves `GcdScaledAbcBound ε K` with the same `ε` and `K`.

Under the same assumption, `abc_of_coprime_integers` treats nonzero coprime integers with
`x + y = z`. The absolute values of two of them add up to the third. The natural abc inequality
applies to those two and their sum, whose product is `|x y z|` in every case. For arbitrary
nonzero `a + b = c`, the main proof divides by `g = gcd(a, b)`. The quotients are coprime, and
the maximum of `|a|, |b|, |c|` is `g` times the maximum of the quotients.

The private lemma of the source is public here so that the checker can compare its type.
-/

namespace SzpiroRationals

open RationalAbcReading

-- Project 10 · P.M86726 · lines 10–34
lemma abc_of_coprime_integers {ε K : ℝ} (h : NaturalInequalityAt ε K) {x y z : ℤ} (hx : x ≠ 0)
    (hy : y ≠ 0) (hz : z ≠ 0) (hxyz : x + y = z) (hcop : Int.gcd x y = 1) :
    ((max (max |x| |y|) |z| : ℤ) : ℝ) ≤ K * (naturalRadical (x * y * z).natAbs : ℝ) ^ (1 + ε) := by
  have hu : 0 < x.natAbs := Int.natAbs_pos.mpr hx
  have hv : 0 < y.natAbs := Int.natAbs_pos.mpr hy
  have hw : 0 < z.natAbs := Int.natAbs_pos.mpr hz
  have huv : Nat.Coprime x.natAbs y.natAbs := hcop
  have hsum : x.natAbs + y.natAbs = z.natAbs ∨ y.natAbs + z.natAbs = x.natAbs ∨
      x.natAbs + z.natAbs = y.natAbs := by omega
  rw [Int.natAbs_mul, Int.natAbs_mul, ← Int.natCast_natAbs x, ← Int.natCast_natAbs y,
    ← Int.natCast_natAbs z]
  generalize x.natAbs = u at *
  generalize y.natAbs = v at *
  generalize z.natAbs = w at *
  rcases hsum with rfl | rfl | rfl
  · have hm : max (max (u : ℤ) v) ((u + v : ℕ) : ℤ) = ((u + v : ℕ) : ℤ) := by omega
    rw [hm, Int.cast_natCast]
    exact h u v (u + v) hu hv huv rfl
  · have hm : max (max ((v + w : ℕ) : ℤ) v) (w : ℤ) = ((v + w : ℕ) : ℤ) := by omega
    rw [hm, Int.cast_natCast, show (v + w) * v * w = v * w * (v + w) by ring]
    exact h v w (v + w) hv hw (by simpa using huv.symm) rfl
  · have hm : max (max (u : ℤ) ((u + w : ℕ) : ℤ)) (w : ℤ) = ((u + w : ℕ) : ℤ) := by
      omega
    rw [hm, Int.cast_natCast, show u * (u + w) * w = u * w * (u + w) by ring]
    exact h u w (u + w) hu hw (by simpa using huv) rfl

-- Project 10 · P.M86726 · lines 36–55
theorem gcdScaledAbcBound_of_abc : AbcBoundImpliesGcdScaledBound := by
  intro ε K h a b c ha hb hc habc
  have hg_pos : 0 < Int.gcd a b := Int.gcd_pos_of_ne_zero_left b ha
  have hcop := Int.gcd_div_gcd_div_gcd hg_pos
  have hga : (Int.gcd a b : ℤ) ∣ a := Int.gcd_dvd_left a b
  have hgb : (Int.gcd a b : ℤ) ∣ b := Int.gcd_dvd_right a b
  generalize Int.gcd a b = g at *
  obtain ⟨a', rfl⟩ := hga
  obtain ⟨b', rfl⟩ := hgb
  subst habc
  have hg0 : (g : ℤ) ≠ 0 := by exact_mod_cast hg_pos.ne'
  rw [← mul_add] at hc ⊢
  simp only [Int.mul_ediv_cancel_left _ hg0] at hcop ⊢
  have key := abc_of_coprime_integers h (right_ne_zero_of_mul ha) (right_ne_zero_of_mul hb)
    (right_ne_zero_of_mul hc) rfl hcop
  have hm : max (max |(g : ℤ) * a'| |(g : ℤ) * b'|) |(g : ℤ) * (a' + b')| =
      (g : ℤ) * max (max |a'| |b'|) |a' + b'| := by
    simp only [abs_mul, Nat.abs_cast, mul_max_of_nonneg _ _ (Nat.cast_nonneg (α := ℤ) g)]
  rw [hm, Int.cast_mul, Int.cast_natCast, mul_assoc]
  exact mul_le_mul_of_nonneg_left key (Nat.cast_nonneg g) |>.trans_eq (by ring)

end SzpiroRationals
