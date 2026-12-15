/- Reading edition
Transfers a height bound for monic squarefree cubics to rational Weierstrass points by
identifying prime ideals of ℚ with denominator primes and computing their norms.
-/

module

public import P.Consequences.E.EllipticDivisibilityExplicitStatements
import Mathlib.NumberTheory.Padics.HeightOneSpectrum

namespace ArithmeticResults

open StatementData NumberField IsDedekindDomain Polynomial Module Rat.HeightOneSpectrum

private theorem rat_cubic_eq_map_int_cubic (A B : ℤ) :
    (X ^ 3 + C (A : ℚ) * X + C (B : ℚ)) =
      (X ^ 3 + C A * X + C B : ℤ[X]).map (Int.castRingHom ℚ) := by
  simp [Polynomial.map_add, Polynomial.map_mul]

private theorem rat_cubic_coeff_isIntegral (A B : ℤ) (i : ℕ) :
    IsIntegral ℤ ((X ^ 3 + C (A : ℚ) * X + C (B : ℚ)).coeff i) := by
  have hint : ∀ n : ℤ, IsIntegral ℤ (n : ℚ) := fun n => by
    simpa using isIntegral_algebraMap (R := ℤ) (A := ℚ) (x := n)
  rw [rat_cubic_eq_map_int_cubic, coeff_map, eq_intCast]
  exact hint _

private theorem rat_cubic_monic (A B : ℤ) : (X ^ 3 + C (A : ℚ) * X + C (B : ℚ)).Monic := by
  monicity!

private theorem rat_cubic_natDegree (A B : ℤ) :
    (X ^ 3 + C (A : ℚ) * X + C (B : ℚ)).natDegree = 3 := by
  compute_degree!

private theorem rat_cubic_squarefree_of_disc_ne_zero {A B : ℤ} (h : shortDiscriminantFactor A B ≠ 0) :
    Squarefree (X ^ 3 + C (A : ℚ) * X + C (B : ℚ)) := by
  refine Polynomial.Separable.squarefree ?_
  have hD : ((shortDiscriminantFactor A B : ℤ) : ℚ) ≠ 0 := by exact_mod_cast h
  have hDerivCubic : derivative (X ^ 3 + C (A : ℚ) * X + C (B : ℚ)) = 3 * X ^ 2 + C (A : ℚ) := by
    rw [derivative_add, derivative_add, derivative_X_pow, derivative_C_mul_X, derivative_C,
      add_zero]
    norm_num [C_ofNat]
  have hC : C ((shortDiscriminantFactor A B : ℤ) : ℚ) = 4 * C (A : ℚ) ^ 3 + 27 * C (B : ℚ) ^ 2 := by
    simp only [shortDiscriminantFactor, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, C_add, C_mul,
      C_pow, C_ofNat]
  have key : (27 * C (B : ℚ) - 18 * C (A : ℚ) * X) * (X ^ 3 + C (A : ℚ) * X + C (B : ℚ)) +
      (6 * C (A : ℚ) * X ^ 2 - 9 * C (B : ℚ) * X + 4 * C (A : ℚ) ^ 2) *
        derivative (X ^ 3 + C (A : ℚ) * X + C (B : ℚ)) = C ((shortDiscriminantFactor A B : ℤ) : ℚ) := by
    rw [hDerivCubic, hC]
    ring
  unfold Polynomial.Separable
  refine ⟨C ((shortDiscriminantFactor A B : ℤ) : ℚ)⁻¹ * (27 * C (B : ℚ) - 18 * C (A : ℚ) * X),
    C ((shortDiscriminantFactor A B : ℤ) : ℚ)⁻¹ * (6 * C (A : ℚ) * X ^ 2 - 9 * C (B : ℚ) * X + 4 * C (A : ℚ) ^ 2),
    ?_⟩
  have hinv : C ((shortDiscriminantFactor A B : ℤ) : ℚ)⁻¹ * C ((shortDiscriminantFactor A B : ℤ) : ℚ) = 1 := by
    rw [← C_mul, inv_mul_cancel₀ hD, C_1]
  linear_combination C ((shortDiscriminantFactor A B : ℤ) : ℚ)⁻¹ * key + hinv

private theorem natCast_mem_iff_generator_dvd (v : HeightOneSpectrum (𝓞 ℚ)) (n : ℕ) :
    (n : 𝓞 ℚ) ∈ v.asIdeal ↔ natGenerator v ∣ n := by
  rw [natGenerator_dvd_iff, ← map_natCast (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)) n,
    Ideal.apply_mem_of_equiv_iff]

private theorem valuation_le_one_iff_not_dvd_den (v : HeightOneSpectrum (𝓞 ℚ)) (x : ℚ) :
    v.valuation ℚ x ≤ 1 ↔ ¬ natGenerator v ∣ x.den := by
  rw [Rat.valuation_le_one_iff_den, natCast_mem_iff_generator_dvd]

private theorem as_ideal_eq_span_nat_generator2 (v : HeightOneSpectrum (𝓞 ℚ)) :
    v.asIdeal = Ideal.span {((natGenerator v : ℕ) : 𝓞 ℚ)} := by
  have h := congrArg (Ideal.map (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)).symm) (span_natGenerator v)
  rw [Ideal.map_span, Set.image_singleton, map_natCast, Ideal.map_symm,
    Ideal.comap_map_of_bijective _ (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)).bijective] at h
  exact h.symm

private theorem ideal_absNorm_eq_natGenerator (v : HeightOneSpectrum (𝓞 ℚ)) :
    Ideal.absNorm v.asIdeal = natGenerator v := by
  rw [as_ideal_eq_span_nat_generator2, Ideal.absNorm_span_natCast, RingOfIntegers.rank, finrank_self, pow_one]

private theorem natGenerator_injective :
    Function.Injective (natGenerator : HeightOneSpectrum (𝓞 ℚ) → ℕ) := fun _ _ h =>
  primesEquiv.injective (Subtype.ext h)

private theorem ht_int_cast_le_log (n : ℤ) {M : ℝ} (h1 : |(n : ℝ)| ≤ M) (h2 : 1 ≤ M) :
    ht (n : ℚ) ≤ Real.log M := by
  simp only [ht, finrank_self, Nat.cast_one, div_one, Rat.logHeight₁_eq_log_max, Rat.num_intCast,
    Rat.den_intCast]
  refine Real.log_le_log (by positivity) ?_
  push_cast
  exact max_le (by simpa using h1) h2

public theorem rat_point_bound_of_cubic_bound : SIntegralHeightOfSuperelliptic := by
  intro c hc A B hD S x y hxy hden
  set S' : Finset (HeightOneSpectrum (𝓞 ℚ)) := S.preimage natGenerator
    natGenerator_injective.injOn with hS'
  have hx : IsSIntegral S' x := fun v hWitness => by
    rw [valuation_le_one_iff_not_dvd_den]
    intro hdvd
    apply hWitness
    rw [hS', Finset.mem_preimage]
    exact hden _ (Nat.mem_primeFactors.2 ⟨prime_natGenerator v, hdvd, x.den_nz⟩)
  have hy : IsSIntegral S' y := fun v hWitness => by
    have hxv := hx v hWitness
    have hint : ∀ n : ℤ, v.valuation ℚ (n : ℚ) ≤ 1 := fun n => by
      rw [valuation_le_one_iff_not_dvd_den]
      simp [(prime_natGenerator v).ne_one]
    have h2 : v.valuation ℚ y ^ 2 ≤ 1 := by
      rw [← map_pow, hxy]
      refine (Valuation.map_add _ _ _).trans
        (max_le ((Valuation.map_add _ _ _).trans (max_le ?_ ?_)) (hint B))
      · rw [map_pow]
        exact pow_le_one' hxv 3
      · rw [map_mul]
        exact mul_le_one' (hint A) hxv
    by_contra hlt
    exact absurd h2 (not_le.2 (one_lt_pow' (not_le.1 hlt) two_ne_zero))
  have key := hc ℚ (finrank_self ℚ) _ (rat_cubic_monic A B) (rat_cubic_natDegree A B)
    (rat_cubic_squarefree_of_disc_ne_zero hD) (rat_cubic_coeff_isIntegral A B) S' 2 x y rfl hx hy
    (by simp [hxy])
  simp only [discr_rat, Int.cast_one, abs_one, Real.log_one, add_zero] at key
  have hHtEq : ht x = Height.logHeight₁ x := by simp [ht]
  have hJ1 : (1 : ℝ) ≤ max (max ((|A| : ℝ) ^ 3) ((B : ℝ) ^ 2)) 2 :=
    le_trans (by norm_num) (le_max_right _ _)
  have hShortHtNonneg : 0 ≤ shortCurveHeight A B := Real.log_nonneg hJ1
  have hA : ht (A : ℚ) ≤ shortCurveHeight A B := by
    refine ht_int_cast_le_log A ?_ hJ1
    rcases le_or_gt |(A : ℝ)| 1 with h | h
    · exact le_trans (by linarith) (le_max_right _ _)
    · refine le_trans ?_ (le_trans (le_max_left _ _) (le_max_left _ _))
      exact le_self_pow₀ h.le (by norm_num)
  have hB : ht (B : ℚ) ≤ shortCurveHeight A B := by
    refine ht_int_cast_le_log B ?_ hJ1
    rcases le_or_gt |(B : ℝ)| 1 with h | h
    · exact le_trans (by linarith) (le_max_right _ _)
    · refine le_trans ?_ (le_trans (le_max_right _ _) (le_max_left _ _))
      rw [← sq_abs]
      exact le_self_pow₀ h.le two_ne_zero
  have h0 : ht (0 : ℚ) = 0 := by simp [ht, Height.logHeight₁_zero]
  have h1 : ht (1 : ℚ) = 0 := by simp [ht, Height.logHeight₁_one]
  have hPolyBound : coefficientHeightSum (X ^ 3 + C (A : ℚ) * X + C (B : ℚ)) ≤ 2 * shortCurveHeight A B := by
    simp only [coefficientHeightSum, rat_cubic_natDegree, Finset.sum_range_succ, Finset.sum_range_zero]
    simp only [coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]
    norm_num [h0, h1]
    linarith
  have hsum : 0 ≤ ∑ p ∈ S, Real.log p := Finset.sum_nonneg fun p _ => Real.log_natCast_nonneg p
  have hnorm : normalizedLogNormSum S' ≤ ∑ p ∈ S, Real.log p := by
    classical
    simp only [normalizedLogNormSum, finrank_self, Nat.cast_one, div_one, ideal_absNorm_eq_natGenerator]
    rw [hS', Finset.sum_preimage' natGenerator S _ (fun p : ℕ => Real.log p)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun p _ _ => Real.log_natCast_nonneg p
  rw [hHtEq] at key
  have hT : 1 + coefficientHeightSum (X ^ 3 + C (A : ℚ) * X + C (B : ℚ)) + normalizedLogNormSum S' ≤
      2 * (1 + shortCurveHeight A B + ∑ p ∈ S, Real.log p) := by
    linarith
  have e2 := mul_le_mul_of_nonneg_left hT (Nat.cast_nonneg (α := ℝ) c)
  linarith

end ArithmeticResults
