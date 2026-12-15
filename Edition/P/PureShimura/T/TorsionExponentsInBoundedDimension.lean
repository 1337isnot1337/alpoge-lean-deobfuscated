/- Reading edition
Proves uniform exponents killing finite-order r-adic matrices of dimension at most n, and
that in number fields of bounded degree equal e-th powers already have equal w-th powers.
-/

import P.PureShimura.U.UniformTorsionExponentBounds
import P.SpecialPoints.Q.QuantitativeReductionSizeBounds
import P.PureShimura.P.PolynomialRootExtractionStatements
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds2.QuantitativeReduction.TenVarPoly]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.hasTranslationInvariantSize.TorsionExponents
open Matrix Polynomial
open Top (TriBits)
theorem padic_torsion_exponent_of_dim_le (n r : ℕ) [hr : Fact r.Prime] : PureShimuraBounds2.Y.ExponentVector ((PureShimuraBounds2.Y.Condition n).conj2 (PureShimuraBounds2.Y.Condition r)) (PureShimuraBounds2.Y.affineLineGrading 1) PureShimuraBounds2.Y.Condition fun c => 0 < c ∧ ∀ d ≤ n, ∀ (ζ : SquareMatrix d ℚ_[r]) (e : ℕ), 0 < e → ζ ^ e = 1 → ζ ^ c = 1 := by
  refine ⟨_, Nat.factorial_pos ((r ^ 2) ^ (n * n)), fun d l ζ e e0 h => ?_⟩
  have hMonic := minpoly.monic (Matrix.isIntegral ζ)
  have hDvdIff : ∀ k, minpoly ℚ_[r] ζ ∣ (X ^ k - C 1 : ℤ_[r][X]).map (algebraMap _ _) ↔ ζ ^ k = 1 := fun k => by
    rw [minpoly.dvd_iff]; simp [sub_eq_zero]
  obtain ⟨m, hm⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd ℚ_[r] (monic_X_pow_sub_C (1 : ℤ_[r]) e0.ne') ((hDvdIff e).2 h)
  rw [hMonic.leadingCoeff, C_1, mul_one] at hm
  have inj := IsFractionRing.injective ℤ_[r] ℚ_[r]
  have hmMonic : m.Monic := monic_of_injective inj (hm ▸ hMonic)
  let b := (AdjoinRoot.powerBasis' hmMonic).basis
  have k : ∀ k, ζ ^ k = 1 ↔ Algebra.leftMulMatrix b (AdjoinRoot.root m) ^ k = 1 := fun k => by
    rw [← hDvdIff, ← hm, map_dvd_map _ inj hmMonic, ← AdjoinRoot.mk_eq_zero, ← map_pow, ← map_one (Algebra.leftMulMatrix b),
      (Algebra.leftMulMatrix_injective b).eq_iff, map_sub, map_pow, AdjoinRoot.mk_X, C_1, map_one, sub_eq_zero]
  have dg : m.natDegree ≤ n := by
    rcases subsingleton_or_nontrivial ℚ_[r] with _ | _
    · exact (not_subsingleton ℚ_[r] ‹_›).elim
    rw [← natDegree_map_eq_of_injective inj, hm]
    exact ((natDegree_le_of_dvd (minpoly_dvd_charpoly ζ) ζ.charpoly_monic.ne_zero).trans_eq (by simp)).trans l
  exact (k _).2 (pow_factorial_eq_one e0.ne' ((k e).1 h) (Nat.pow_le_pow_right (pow_pos hr.out.pos 2) (Nat.mul_le_mul dg dg)))
theorem padic_matrix_torsion_exponent_holds : padicMatrixTorsionExponent := fun n r _ => let (.intro (b := _) c ⟨a, b⟩) := padic_torsion_exponent_of_dim_le n r; ⟨c, a, b n le_rfl⟩
theorem uniform_power_eq_of_degree_le (D : ℕ) : PureShimuraBounds2.Y.ExponentVector (PureShimuraBounds2.Y.Condition D) (PureShimuraBounds2.Y.affineLineGrading 2) PureShimuraBounds2.Y.Condition fun w => 0 < w ∧ ∀ (L : TriBits) [FiniteDimensional ℚ L], Module.finrank ℚ L ≤ D → ∀ x ∈ L, ∀ y ∈ L, ∀ e, 0 < e →
    y ≠ 0 → x ^ e = y ^ e → x ^ w = y ^ w := by
  obtain ⟨w, a, b⟩ := padic_torsion_exponent_of_dim_le D 2
  refine ⟨w, a, fun L _ l x hx y hy e e0 hE1 h => ?_⟩
  let f := (Rat.castHom ℚ_[2]).mapMatrix.comp (Algebra.leftMulMatrix (Module.finBasis ℚ L)).toRingHom
  have inj : Function.Injective f := (Matrix.map_injective (Rat.castHom ℚ_[2]).injective).comp (Algebra.leftMulMatrix_injective _)
  have k : ∀ k, f ⟨x / y, div_mem hx hy⟩ ^ k = 1 ↔ x ^ k = y ^ k := fun k => by
    rw [← map_pow, ← map_one f, inj.eq_iff, Subtype.ext_iff, ← div_eq_one_iff_eq (pow_ne_zero k hE1), ← div_pow]
    rfl
  exact (k w).1 (b _ l _ e e0 ((k e).2 h))
variable {n : ℕ} {δ : SquareMatrix n ℚ}
end PureShimura2.hasTranslationInvariantSize.TorsionExponents
