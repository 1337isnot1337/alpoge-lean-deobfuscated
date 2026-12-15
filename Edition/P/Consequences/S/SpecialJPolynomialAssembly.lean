/- Reading edition
Assembles a statement about special j-invariant series from two hypotheses, using that
rational-mapped integer polynomials evaluate identically and that certain factorial-power
denominators are nonzero in characteristic zero.
-/

module
public import P.Consequences.A.AdaptedLiftCoefficientCriteria

@[expose] public section

namespace ArithmeticResults

open PowerSeries

private lemma factorial_pow_ne_zero (K : Type) [Field K] [CharZero K] (n : ℕ) :
    (((6 * (3 * n + 1).factorial : ℕ) : K) ^ (100 * n)) ≠ 0 :=
  pow_ne_zero _ (Nat.cast_ne_zero.2 (Nat.mul_ne_zero (by norm_num) (Nat.factorial_ne_zero _)))

private lemma aeval_map_rat_eq_aeval (K : Type) [Field K] [CharZero K] (u : K) (Q : Polynomial ℤ) :
    Polynomial.aeval u (Q.map (Int.castRingHom ℚ)) = Polynomial.aeval u Q := by
  rw [← algebraMap_int_eq, Polynomial.aeval_map_algebraMap]

theorem special_j_series_assembly : AdaptedLiftCoefficientReduction := by
  intro hP hI j₀ hj
  obtain ⟨p, hdeg, hiff⟩ := hP j₀ hj
  have imported_bound_spec : ∀ (K : Type) [Field K] [CharZero K] (u : K), u ≠ 0 →
      IsNormalizedSchwarzianSolution (j₀ : K) u (PowerSeries.mk fun n => Polynomial.aeval u (p n)) :=
    fun K _ _ u hu => (hiff K u _ hu).2 fun n => by rw [coeff_mk]
  choose Q hQ hQb using hI j₀ p hj hdeg imported_bound_spec
  refine ⟨Q, fun n => ⟨?_, hQb n⟩, ?_⟩
  · rw [← Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int (Int.castRingHom ℚ)),
      hQ n]
    exact (Polynomial.natDegree_smul_le _ _).trans (hdeg n)
  · intro K _ _ u φ hu
    rw [hiff K u φ hu]
    refine forall_congr' fun n => ?_
    rw [← aeval_map_rat_eq_aeval K u, hQ n, map_smul, Algebra.smul_def]
    simp only [map_pow, map_natCast]
    exact (mul_right_inj' (factorial_pow_ne_zero K n)).symm

end ArithmeticResults
