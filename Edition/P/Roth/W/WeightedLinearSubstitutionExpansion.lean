/- Reading edition
Rewrites uᵀ·Q as a sum of powers of the linear polynomial uX + v with weighted homogeneous
coefficients of explicit weight, using a weight arithmetic identity.
-/

module
public import P.Roth.B.BoundedAnnihilatorProofSpecifications

@[expose] public section

namespace ArithmeticCore.Roth2.MonicPolynomialData

private theorem pow_isWeightedHomogeneous {σ R : Type} [CommSemiring R] {w : σ → ℕ}
    {φ : MvPolynomial σ R} {m : ℕ} (h : φ.IsWeightedHomogeneous w m) (n : ℕ) :
    (φ ^ n).IsWeightedHomogeneous w (n * m) := by
  induction n with
  | zero => simpa using MvPolynomial.isWeightedHomogeneous_one (σ := σ) (R := R) w
  | succ n ih => rw [pow_succ, Nat.succ_mul]; exact ih.mul h

private theorem weight_arith_identity (E T w P j k : ℕ) (hjk : j ≤ k) (hkLeT : k ≤ T) (hE : P * k ≤ E) :
    E + T * w - j * (w + P) = E - P * k + (T - k) * w + (k - j) * (w + P) := by
  obtain ⟨d, rfl⟩ : ∃ d, k = j + d := ⟨k - j, by omega⟩
  obtain ⟨e, rfl⟩ : ∃ e, T = j + d + e := ⟨T - (j + d), by omega⟩
  obtain ⟨f, rfl⟩ : ∃ f, E = P * (j + d) + f := ⟨E - P * (j + d), (Nat.add_sub_cancel' hE).symm⟩
  simp only [Nat.add_sub_cancel_left]
  apply Nat.sub_eq_of_eq_add
  ring

theorem exists_weighted_linear_expansion : WeightedAffineExpansion := by
  intro p _ a b E T uWeight u v Q hQ
  obtain ⟨auxPoly, hAuxPolyEq⟩ : ∃ auxPoly : AuxiliaryPolynomial2 p, auxPoly = ∑ k ∈ Finset.range (T + 1),
      Polynomial.C (Q.coeff k * u ^ (T - k)) * (Polynomial.X + Polynomial.C (-v)) ^ k := ⟨_, rfl⟩
  have hAuxPolyDegreeLt : auxPoly.natDegree < T + 1 := by
    rw [hAuxPolyEq]
    refine Nat.lt_succ_of_le (Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk => ?_)
    have hk' : k ≤ T := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    refine (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_pow_le.trans ?_)
    rw [Polynomial.natDegree_X_add_C, mul_one]
    exact hk'
  refine ⟨auxPoly.coeff, ?_, ?_⟩
  · have hcomp : Polynomial.eval₂ Polynomial.C (Polynomial.C u * Polynomial.X + Polynomial.C v) auxPoly =
        ∑ j ∈ Finset.range (T + 1), Polynomial.C (auxPoly.coeff j) *
          (Polynomial.C u * Polynomial.X + Polynomial.C v) ^ j :=
      Polynomial.eval₂_eq_sum_range' _ hAuxPolyDegreeLt _
    rw [← hcomp, hAuxPolyEq]
    simp only [Polynomial.eval₂_finset_sum, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_pow,
      Polynomial.eval₂_add, Polynomial.eval₂_X]
    conv_lhs => rw [Q.as_sum_range' (T + 1) (Nat.lt_succ_of_le hQ), Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ T := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_neg, add_neg_cancel_right, mul_pow,
      ← pow_sub_mul_pow u hk']
    simp only [map_mul, map_pow]
    ring
  · intro hQCoeffWeight hu hv j
    have hNegVHomogeneous : (-v).IsWeightedHomogeneous (ArithmeticCore.Roth2.wt a b) (uWeight + p * (a + b)) :=
      (MvPolynomial.mem_weightedHomogeneousSubmodule (ResidueFieldClosure p) _ _ _).1
        (neg_mem ((MvPolynomial.mem_weightedHomogeneousSubmodule (ResidueFieldClosure p) _ _ _).2 hv))
    rw [← MvPolynomial.mem_weightedHomogeneousSubmodule, hAuxPolyEq, Polynomial.finset_sum_coeff]
    refine Submodule.sum_mem _ fun k hk => ?_
    have hkLeT : k ≤ T := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_add_C_pow]
    by_cases hjk : j ≤ k
    · by_cases hE : E < p * (a + b) * k
      · rw [(hQCoeffWeight k).2 hE, zero_mul, zero_mul]
        exact Submodule.zero_mem _
      · rw [MvPolynomial.mem_weightedHomogeneousSubmodule,
          weight_arith_identity E T uWeight (p * (a + b)) j k hjk hkLeT (Nat.le_of_not_lt hE)]
        have h3 : ((-v) ^ (k - j) * ((k.choose j : ℕ) : BivariatePolynomial p)).IsWeightedHomogeneous (ArithmeticCore.Roth2.wt a b)
            ((k - j) * (uWeight + p * (a + b))) := by
          have hm := nsmul_mem ((MvPolynomial.mem_weightedHomogeneousSubmodule (ResidueFieldClosure p) _ _ _).2
            (pow_isWeightedHomogeneous hNegVHomogeneous (k - j))) (k.choose j)
          rw [MvPolynomial.mem_weightedHomogeneousSubmodule, nsmul_eq_mul,
            mul_comm ((k.choose j : ℕ) : BivariatePolynomial p) _] at hm
          exact hm
        exact (((hQCoeffWeight k).1).mul (pow_isWeightedHomogeneous hu (T - k))).mul h3
    · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero, mul_zero]
      exact Submodule.zero_mem _

end ArithmeticCore.Roth2.MonicPolynomialData
