/- Reading edition
Normalizes chart variables by reciprocal row scalings and derives a weighted degeneration,
a coefficient filtration bound, and an evaluation identity under support restrictions.
-/

import P.ExplicitBounds.F.FilteredChartWeightsAndWindows

noncomputable section

namespace ArithBounds.WeightedMonomials

open MvPolynomial WittAuxiliary

variable (p : ℕ)

section Twist

variable {R : Type} [CommRing R] {s m : ℕ}

private theorem prod_pow_scale_eq (ξ : Fin s → R) (b : Fin s × Fin m →₀ ℕ) :
    (b.prod fun v k => (ξ v.1 ^ p ^ ((v.2 : ℕ) + 1)) ^ k) =
      ∏ i, ξ i ^ Finsupp.weight (Construction6.wittBlockWeight p i) b := by
  classical
  simp only [Finsupp.prod, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul,
    ← Finset.prod_pow_eq_pow_sum]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [Finset.prod_eq_single v.1
      (fun i _ hi => by simp [Construction6.wittBlockWeight, Ne.symm hi]) (by simp)]
  simp [Construction6.wittBlockWeight, ← pow_mul, mul_comm]

private theorem aeval_scale_monomial (ξ : Fin s → R) (b : Fin s × Fin m →₀ ℕ) (r : R) :
    aeval (fun v : Fin s × Fin m => C (ξ v.1 ^ p ^ ((v.2 : ℕ) + 1)) * X v) (monomial b r) =
      monomial b (r * ∏ i, ξ i ^ Finsupp.weight (Construction6.wittBlockWeight p i) b) := by
  rw [aeval_monomial, monomial_eq, algebraMap_eq, C_mul, mul_assoc, ← prod_pow_scale_eq]
  simp only [mul_pow, Finsupp.prod, map_prod, map_pow, Finset.prod_mul_distrib]

private theorem coeff_aeval_scale (ξ : Fin s → R) (Q : Construction6.WittChartPoly R s m)
    (b : Fin s × Fin m →₀ ℕ) :
    (aeval (fun v : Fin s × Fin m => C (ξ v.1 ^ p ^ ((v.2 : ℕ) + 1)) * X v) Q).coeff b =
      Q.coeff b * ∏ i, ξ i ^ Finsupp.weight (Construction6.wittBlockWeight p i) b := by
  classical
  conv_lhs => rw [Q.as_sum]
  simp only [map_sum, coeff_sum, aeval_scale_monomial, coeff_monomial, Finset.sum_ite_eq',
    mem_support_iff]
  split_ifs with h
  · rfl
  · rw [not_not.mp h, zero_mul]

private theorem eval_scale_cancel {A : Type} [CommRing A] (ξ compositeMap : Fin s → R)
    (hξ : ∀ i, ξ i * compositeMap i = 1) (f : R →+* A) (x : Fin s × Fin m → A)
    (Q : Construction6.WittChartPoly R s m) :
    eval₂ f (fun v => x v * f (compositeMap v.1) ^ p ^ ((v.2 : ℕ) + 1))
        (aeval (fun v : Fin s × Fin m => C (ξ v.1 ^ p ^ ((v.2 : ℕ) + 1)) * X v) Q) =
      eval₂ f x Q := by
  induction Q using MvPolynomial.induction_on with
  | C r => simp
  | add P Q hP hQ => simp only [map_add, eval₂_add, hP, hQ]
  | mul_X P v hP =>
    rw [map_mul, aeval_X, eval₂_mul, hP, eval₂_mul, eval₂_C, eval₂_X, mul_left_comm (f _), map_pow,
      ← mul_pow, ← map_mul, hξ, map_one, one_pow, mul_one, eval₂_mul, eval₂_X]

private theorem inv_pow_mul_pow_mem_space {K : Type} [Field K] [Algebra K R] {H : ℕ}
    (Φ : Construction6.PolynomialGrowthFiltration K R s H) {ξ compositeMap : R} (hξ : ξ * compositeMap = 1) (h₁ : ξ ∈ Φ.space 1) (h₂ :
        compositeMap ∈ Φ.space 1)
    {N d e : ℕ} (hle : d ≤ N + e) (hNLeDAdd : N ≤ d + e) : compositeMap ^ N * ξ ^ d ∈ Φ.space e := by
  rcases le_total N d with h | h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [pow_add, ← mul_assoc, ← mul_pow, mul_comm compositeMap, hξ, one_pow, one_mul]
    exact Φ.mono (by omega) (pow_mem_space Φ h₁ k)
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [pow_add, mul_right_comm, ← mul_pow, mul_comm compositeMap, hξ, one_pow, one_mul]
    exact Φ.mono (by omega) (pow_mem_space Φ h₂ k)

end Twist

variable [Fact p.Prime]

def rescale4 {R : Type} [CommRing R] {s m : ℕ} (ξ compositeMap : Fin s → R) (N : ℕ)
    (Q : Construction6.WittChartPoly R s m) : Construction6.WittChartPoly R s m :=
  C ((∏ i, compositeMap i) ^ N) * aeval (fun v : Fin s × Fin m => C (ξ v.1 ^ p ^ ((v.2 : ℕ) + 1)) * X v) Q

omit [Fact p.Prime] in
private theorem coeff_rescale3 {R : Type} [CommRing R] {s m : ℕ} (ξ compositeMap : Fin s → R) (N : ℕ)
    (Q : Construction6.WittChartPoly R s m) (b : Fin s × Fin m →₀ ℕ) :
    (rescale4 p ξ compositeMap N Q).coeff b =
      (∏ i, compositeMap i) ^ N * (Q.coeff b * ∏ i, ξ i ^ Finsupp.weight (Construction6.wittBlockWeight p i) b) := by
  rw [rescale4, coeff_C_mul, coeff_aeval_scale]

variable {p} {K : Type} [Field K]

omit [Fact p.Prime] in
theorem normalize_chart_variables_spec {s H m l c w₀ D : ℕ} {R : Type} [CommRing R] [Algebra K R]
    (Φ : Construction6.PolynomialGrowthFiltration K R s H) (ξ compositeMap : Fin s → R) (Q : Construction6.WittChartPoly R s m)
    (hξ : ∀ i, ξ i * compositeMap i = 1 ∧ ξ i ∈ Φ.space 1 ∧ compositeMap i ∈ Φ.space 1)
    (hSupportBound6 : ∀ b ∈ Q.support, AdmissibleExponent p l c w₀ b) (hD : ∀ b, Q.coeff b ∈ Φ.space D) :
    WeightedDegeneration (Construction6.chartLevelWeight p) w₀ (rescale4 p ξ compositeMap (l * p ^ m) Q) ∧
      (∀ b, (rescale4 p ξ compositeMap (l * p ^ m) Q).coeff b ∈ Φ.space (D + s * c * p ^ m)) ∧
      ∀ (A : Type) [CommRing A] (f : R →+* A) (x : Fin s × Fin m → A), eval₂ f x Q =
        f (∏ i, ξ i) ^ (l * p ^ m) *
          eval₂ f (fun v => x v * f (compositeMap v.1) ^ p ^ ((v.2 : ℕ) + 1))
            (rescale4 p ξ compositeMap (l * p ^ m) Q) := by
  refine ⟨fun b hb => ?_, fun b => ?_, fun A _ f x => ?_⟩
  · rw [mem_support_iff, coeff_rescale3] at hb
    exact (hSupportBound6 b (mem_support_iff.mpr fun h => hb (by rw [h, zero_mul, mul_zero]))).2.1
  · rw [coeff_rescale3]
    by_cases hb : b ∈ Q.support
    · rw [← Finset.prod_pow, mul_left_comm, ← Finset.prod_mul_distrib]
      refine Φ.mono (le_of_eq (by simp [mul_assoc])) (Φ.mul_mem (hD b)
        (prod_mem_space Φ Finset.univ _ (fun _ => c * p ^ m) fun i _ => ?_))
      have hi := abs_le.mp ((hSupportBound6 b hb).1 i)
      exact inv_pow_mul_pow_mem_space Φ (hξ i).1 (hξ i).2.1 (hξ i).2.2 (by zify; linarith)
        (by zify; linarith)
    · rw [notMem_support_iff.mp hb, zero_mul, mul_zero]
      exact (Φ.space _).zero_mem
  · rw [rescale4, eval₂_mul, eval₂_C, eval_scale_cancel p ξ compositeMap (fun i => (hξ i).1), ← mul_assoc,
      map_pow, ← mul_pow, ← map_mul, ← Finset.prod_mul_distrib,
      Finset.prod_eq_one fun i _ => (hξ i).1, map_one, one_pow, one_mul]

end ArithBounds.WeightedMonomials
