/- Reading edition
Splits x^d as x^(d−1−ε)·x^(1+ε) and combines a polynomial radical bound with a coefficient
evaluation estimate to bound the S-smooth part of f(m).
-/

module
public import P.Arithmetic.P.PolynomialRadicalAndPrimePartEstimates

public section

namespace ArithmeticCore.ExplicitTowerInstances.ExplicitInequalities2

open StatementData ArithmeticResults Polynomial ArithmeticCore.ExplicitTowerInstances

namespace polynomialSPartFromRadical

private theorem rpow_split_exponent {x : ℝ} (hx : 0 < x) (d : ℕ) (ε : ℝ) :
    x ^ d = x ^ ((d : ℝ) - 1 - ε) * x ^ (1 + ε) := by
  rw [← Real.rpow_add hx, ← Real.rpow_natCast]
  congr 1
  ring

end polynomialSPartFromRadical

open polynomialSPartFromRadical in
theorem polynomial_smooth_part_proof : polynomialSPartFromRadical := by
  intro hSplitData hESpec3 R hHeight6 f hsep hd H hH S j m hm hfm
  set P : ℝ := ((∏ p ∈ S with p.Prime, p : ℕ) : ℝ) with hP
  set k : ℕ := (f.eval m).natAbs with hk
  set x : ℝ := |(m : ℝ)|
  set δ : ℝ := 1 / ((j : ℝ) + 1)
  have hkPos : 0 < k := Int.natAbs_pos.mpr hfm
  have hx : 0 < x := abs_pos.mpr (Int.cast_ne_zero.mpr hm)
  have hCast : (k : ℝ) = |((f.eval m : ℤ) : ℝ)| := by
    rw [hk, Nat.cast_natAbs, Int.cast_abs]
  have hmul : (primePartOn S k : ℝ) * (abcRadical k : ℝ) ≤
      P * (((f.natDegree + 1) * H : ℕ) * x ^ f.natDegree) := by
    have h1 : ((abcRadical k * primePartOn S k : ℕ) : ℝ) ≤ ((∏ p ∈ S with p.Prime, p) * k : ℕ) :=
      Nat.cast_le.mpr (hSplitData S k hkPos)
    rw [mul_comm]
    calc (abcRadical k : ℝ) * primePartOn S k ≤ P * k := by rw [hP]; exact_mod_cast h1
      _ ≤ P * (((f.natDegree + 1) * H : ℕ) * x ^      f.natDegree) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [hCast]; exact hESpec3 f H hH m hm
  have hb : 0 < x ^ ((f.natDegree : ℝ) - 1 - δ) := Real.rpow_pos_of_pos hx _
  have hRb := hHeight6 f hsep hd H hH j m hm hfm
  have hs : (0 : ℝ) ≤ primePartOn S k := by positivity
  have key : (primePartOn S k : ℝ) * x ^ ((f.natDegree : ℝ) - 1 - δ) ≤
      (P * (polySPartConstant R f.natDegree H j : ℕ) * x ^ (1 + δ)) *
        x ^ ((f.natDegree : ℝ) - 1 - δ) := by
    calc (primePartOn S k : ℝ) * x ^ ((f.natDegree : ℝ) - 1 - δ)
        ≤ (primePartOn S k : ℝ) * ((R f.natDegree H j : ℝ) * (abcRadical k : ℝ)) :=
          mul_le_mul_of_nonneg_left hRb hs
      _ = (R f.natDegree H j : ℝ) * ((primePartOn S k : ℝ) * (abcRadical k : ℝ)) := by ring
      _ ≤ (R f.natDegree H j : ℝ) * (P * (((f.natDegree + 1) * H : ℕ) * x ^ f.natDegree)) :=
          mul_le_mul_of_nonneg_left hmul (by positivity)
      _ = (P * (polySPartConstant R f.natDegree H j : ℕ) * x ^ (1 + δ)) *
            x ^ ((f.natDegree : ℝ) - 1 - δ) := by
          rw [rpow_split_exponent hx f.natDegree δ, polySPartConstant]
          push_cast
          ring
  exact le_of_mul_le_mul_right key hb

end ArithmeticCore.ExplicitTowerInstances.ExplicitInequalities2
