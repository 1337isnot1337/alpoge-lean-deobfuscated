/- Reading edition
Bounds the prime valuation of the absolute norm of the different by the field degree times
one plus the valuation of its factorial.
-/

module
public import P.Consequences.D.DifferentIdealPowerNondivisibility
public import P.Consequences.P.PadicIdealNormBound
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

@[expose] public section

namespace ArithmeticResults.DegreeTheory

open NumberField Module

theorem padic_val_norm_different_le {F : Type*} [Field F] [NumberField F] {l : ℕ}
    (hl : l.Prime) :
    padicValNat l (Ideal.absNorm (differentIdeal ℤ (𝓞 F))) ≤
      finrank ℚ F * (1 + padicValNat l (finrank ℚ F).factorial) := by
  classical
  have := Fact.mk hl
  refine padic_val_abs_norm_le_finrank_mul hl differentIdeal_ne_bot ?_
  intro P hP hLogP2 e he he1
  obtain ⟨Q, hQ⟩ := he
  have hPRelation2 : P ∣ Ideal.span {(l : 𝓞 F)} :=
    Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hLogP2)
  have hQP : ¬ Q ≤ P := by
    intro h
    apply he1
    rw [hQ, pow_succ]
    exact mul_dvd_mul_left _ (Ideal.dvd_iff_le.mpr h)
  have hSpan : Ideal.absNorm (Ideal.span {(l : 𝓞 F)}) = l ^ finrank ℚ F := by
    rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank]
  have hPe : Ideal.absNorm (P ^ e) ∣ l ^ finrank ℚ F := by
    rw [← hSpan, hQ]
    exact map_dvd _ (dvd_mul_right _ _)
  have hP1 : Ideal.absNorm P ∣ l ^ finrank ℚ F := by
    rw [← hSpan]
    exact map_dvd _ hPRelation2
  obtain ⟨f, -, hf⟩ := (Nat.dvd_prime_pow hl).mp hP1
  have hef : e * f ≤ finrank ℚ F := by
    rw [map_pow, hf, ← pow_mul, mul_comm f e] at hPe
    exact (Nat.pow_dvd_pow_iff_le_right hl.one_lt).mp hPe
  have he0 : e ≠ 0 := by
    rintro rfl
    apply he1
    rwa [zero_add, pow_one]
  have hfNe : f ≠ 0 := by
    rintro rfl
    exact hP.ne_top (Ideal.absNorm_eq_one_iff.mp (by simpa using hf))
  have hn : ¬ l ^ (1 + padicValNat l (finrank ℚ F).factorial) ∣ e * f := by
    intro h
    have h2 := h.trans (Nat.dvd_factorial (Nat.pos_of_ne_zero (mul_ne_zero he0 hfNe)) hef)
    rw [padicValNat_dvd_iff_le (Nat.factorial_ne_zero _)] at h2
    omega
  exact prime_pow_not_dvd_different hl hQ.symm hQP hf hn

end ArithmeticResults.DegreeTheory
