/- Reading edition
P.M00895 · From a + b = c in positive integers to a + b + c = 0 in integers

The hypothesis is the abc inequality for coprime positive integers, with fixed ε and K. The
conclusion allows any signs and common factor for three nonzero integers, with the same ε and K.

Signs (source lines 12–65). If u + v + w = 0 with u and v positive and coprime, then
−w = u + v and the hypothesis applies to u, v, u + v (lines 12–27). If u and v are both
negative, change all three signs (lines 29–37). Among three nonzero integers two always have
the same sign, so a permutation brings every triple into one of these cases (lines 44–65).
The permutation needs each pair to be coprime. From xu + yv = 1 and v = −u − w one gets
(x − y)u − yw = 1, so coprimality passes from u, v to u, w (lines 39–42).

Common factor (lines 67–93). Let g = gcd(a, b). It also divides c = −(a + b). Dividing all
three by g gives a coprime triple and divides the maximum by g. So g appears once, as a
factor outside the power, and the radical is taken after the division. For 10 − 16 + 6 = 0 we
have g = 2, the divided triple comes from 3 + 5 = 8, and the radical is 30.

The conclusion is used in P.M74159, where g has to be bounded.
-/

module
public import P.Consequences.A.AbcCorollaryBoundsAndImplications

public section

namespace ArithmeticResults

open StatementData

variable {ε K : ℝ}

private theorem integer_abc_of_pos_pair (h : AbcInequalityAt ε K) {u v w : ℤ} (hs : u + v + w = 0)
    (hu : 0 < u) (hWitness : 0 < v) (huv : IsCoprime u v) :
    ((max |u| (max |v| |w|) : ℤ) : ℝ) ≤ K * (integerRadical (u * v * w) : ℝ) ^ (1 + ε) := by
  lift u to ℕ using hu.le
  lift v to ℕ using hWitness.le
  obtain rfl : w = -((u + v : ℕ) : ℤ) := by push_cast; linarith
  have hcop : u.Coprime v := by
    rwa [Int.isCoprime_iff_gcd_eq_one, Int.gcd_natCast_natCast] at huv
  have hmax : max |(u : ℤ)| (max |(v : ℤ)| |-((u + v : ℕ) : ℤ)|) = ((u + v : ℕ) : ℤ) := by
    simp only [abs_neg, Nat.abs_cast]
    omega
  have hRadEq : integerRadical ((u : ℤ) * v * -((u + v : ℕ) : ℤ)) = abcRadical (u * v * (u + v)) := by
    rw [integerRadical, show (u : ℤ) * v * -((u + v : ℕ) : ℤ) = -((u * v * (u + v) : ℕ) : ℤ) by
      push_cast; ring, Int.natAbs_neg, Int.natAbs_natCast]
  rw [hmax, hRadEq]
  exact_mod_cast h u v (u + v) (by exact_mod_cast hu) (by exact_mod_cast hWitness) hcop rfl

private theorem integer_abc_of_same_sign (h : AbcInequalityAt ε K) {u v w : ℤ} (hs : u + v + w = 0)
    (hSameSign : (0 < u ∧ 0 < v) ∨ (u < 0 ∧ v < 0)) (huv : IsCoprime u v) :
    ((max |u| (max |v| |w|) : ℤ) : ℝ) ≤ K * (integerRadical (u * v * w) : ℝ) ^ (1 + ε) := by
  rcases hSameSign with ⟨hu, hWitness⟩ | ⟨hu, hWitness⟩
  · exact integer_abc_of_pos_pair h hs hu hWitness huv
  · have := integer_abc_of_pos_pair h (u := -u) (v := -v) (w := -w) (by linarith) (by linarith)
      (by linarith) huv.neg_neg
    rwa [abs_neg, abs_neg, abs_neg, show -u * -v * -w = -(u * v * w) by ring, integerRadical,
      Int.natAbs_neg, ← integerRadical] at this

private theorem coprime_first_third_of_sum_zero {u v w : ℤ} (hs : u + v + w = 0)
    (huv : IsCoprime u v) : IsCoprime u w := by
  obtain ⟨x, y, hxy⟩ := huv
  exact ⟨x - y, -y, by linear_combination hxy - y * hs⟩

private theorem integer_abc_of_coprime (h : AbcInequalityAt ε K) {a b c : ℤ} (hs : a + b + c = 0)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hab : IsCoprime a b) :
    ((max |a| (max |b| |c|) : ℤ) : ℝ) ≤ K * (integerRadical (a * b * c) : ℝ) ^ (1 + ε) := by
  have hac : IsCoprime a c := coprime_first_third_of_sum_zero hs hab
  have hbc : IsCoprime b c := coprime_first_third_of_sum_zero (by linarith) hab.symm
  rcases ha.lt_or_gt with ha | ha <;> rcases hb.lt_or_gt with hb | hb
  · exact integer_abc_of_same_sign h hs (.inr ⟨ha, hb⟩) hab
  · rcases hc.lt_or_gt with hc | hc
    · have := integer_abc_of_same_sign h (u := a) (v := c) (w := b) (by linarith)
        (.inr ⟨ha, hc⟩) hac
      rwa [max_comm |c|, mul_right_comm] at this
    · have := integer_abc_of_same_sign h (u := b) (v := c) (w := a) (by linarith)
        (.inl ⟨hb, hc⟩) hbc
      rwa [max_comm |c|, max_left_comm, show b * c * a = a * b * c by ring] at this
  · rcases hc.lt_or_gt with hc | hc
    · have := integer_abc_of_same_sign h (u := b) (v := c) (w := a) (by linarith)
        (.inr ⟨hb, hc⟩) hbc
      rwa [max_comm |c|, max_left_comm, show b * c * a = a * b * c by ring] at this
    · have := integer_abc_of_same_sign h (u := a) (v := c) (w := b) (by linarith)
        (.inl ⟨ha, hc⟩) hac
      rwa [max_comm |c|, mul_right_comm] at this
  · exact integer_abc_of_same_sign h hs (.inl ⟨ha, hb⟩) hab

theorem integer_abc_of_natural_abc : IntegerAbcOfNaturalAbc := by
  intro _ ε K _ h a b c hs ha hb hc
  set g := Int.gcd a b with hg
  have hg0 : 0 < g := Int.gcd_pos_of_ne_zero_left b ha
  have hgDvd : (g : ℤ) ∣ c := by
    rw [show c = -(a + b) by linarith]
    exact (dvd_add (Int.gcd_dvd_left a b) (Int.gcd_dvd_right a b)).neg_right
  have ha' := Int.mul_ediv_cancel' (Int.gcd_dvd_left a b)
  have hb' := Int.mul_ediv_cancel' (Int.gcd_dvd_right a b)
  have hc' := Int.mul_ediv_cancel' hgDvd
  rw [← hg] at ha' hb'
  set a' := a / (g : ℤ)
  set b' := b / (g : ℤ)
  set c' := c / (g : ℤ)
  have hgPos : (0 : ℤ) < g := by exact_mod_cast hg0
  have hs' : a' + b' + c' = 0 := by
    have : (g : ℤ) * (a' + b' + c') = 0 := by linear_combination ha' + hb' + hc' + hs
    exact (mul_eq_zero.mp this).resolve_left hgPos.ne'
  have hcop : IsCoprime a' b' :=
    Int.isCoprime_iff_gcd_eq_one.mpr (Int.gcd_ediv_gcd_ediv_gcd hg0)
  have key := integer_abc_of_coprime h hs' (right_ne_zero_of_mul (ha'.symm ▸ ha))
    (right_ne_zero_of_mul (hb'.symm ▸ hb)) (right_ne_zero_of_mul (hc'.symm ▸ hc)) hcop
  have hmax : max |a| (max |b| |c|) = g * max |a'| (max |b'| |c'|) := by
    rw [← ha', ← hb', ← hc', abs_mul, abs_mul, abs_mul, abs_of_pos hgPos,
      mul_max_of_nonneg _ _ hgPos.le, mul_max_of_nonneg _ _ hgPos.le]
  rw [hmax, Int.cast_mul, Int.cast_natCast, mul_comm K, mul_assoc]
  exact mul_le_mul_of_nonneg_left key (by positivity)

end ArithmeticResults
