/- Reading edition
Extracts a polynomial exponent bound from a growth statement, bounds sums of absolute
values of integer vectors, and bounds structure constant entries under size assumptions.
-/

import P.SpecialPoints.E.EffectiveStabilizerBoundFramework

set_option autoImplicit false
namespace PureShimuraBounds2.EffectiveStabilizerBounds
open Setup6
theorem exists_poly_exponent_bound {f : ℕ → ℕ} (a : PureShimura2.GeometricPointStabilizers.SpecialPointTorsion.PolynomiallyBounded f) {b : ℕ} (l : f 2 ≤ b) : ∃ c ≤ b, ∀ W, 2 ≤ W → f W ≤ W ^ c :=
  a.elim fun p a => ⟨_, l, fun W h => by
    have := (aeval_add_one_le_pow_and_nonneg p (x := W) (by exact_mod_cast h)).1
    rw [a, a]
    exact_mod_cast (norm_eval_le_monomial_bound p (le_refl (W : ℝ))).trans ((le_add_of_nonneg_right zero_le_one).trans this)⟩
theorem sum_abs_le_card_mul2 {n x : ℕ} {f : Fin n → ℤ} (p : ∀ i, |f i| ≤ x) : ∑ i, |f i| ≤ (n * x : ℕ) :=
  (Finset.sum_le_card_nsmul _ _ _ fun i _ => p i).trans_eq (by simp)
theorem abs_killing_matrix_entry_le2 {D : PureShimura2.Datum2} {R : ℕ} (h : Setup6.SizeAtMost2 D R) (i k) : |PureShimura2.killingMatrix2 D.L ℤ i k| ≤ (D.n * (D.n * (R * R)) : ℕ) := by
  have c : ∀ i j k, |D.L.c i j k| ≤ R := fun i j k => (Int.natCast_natAbs _).symm.trans_le (by exact_mod_cast h.2 i j k)
  exact (Finset.abs_sum_le_sum_abs _ _).trans (sum_abs_le_card_mul2 fun a => (Finset.abs_sum_le_sum_abs _ _).trans (sum_abs_le_card_mul2 fun b =>
    (abs_mul _ _).trans_le ((mul_le_mul (c ..) (c ..) (abs_nonneg _) (by positivity)).trans_eq (by simp))))
def positiveParameterWitness (D : PureShimura2.Datum2) (P : PureShimura2.IntGL D.n) (c : ℝ) := rowSchedule fun h : PureShimura2.QuadraticProjectionBound ∧ 0 < c => h.1 D P c h.2
end PureShimuraBounds2.EffectiveStabilizerBounds
