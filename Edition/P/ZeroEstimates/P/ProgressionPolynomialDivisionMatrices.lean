/- Reading edition
Derives matrix identities for division by the monic polynomial vanishing on an arithmetic
progression and factors simultaneous evaluation through the remainder matrix.
-/

module
public import P.ZeroEstimates.S.SlopeEstimateDataAndMatrices

@[expose] public section

noncomputable section
open scoped BigOperators
namespace ZeroEstimates.Field.SlopeEstimates
open AuxiliaryTheory.LocalModels Polynomial

theorem eq_sum_coeff_mul_pow_of_degree_lt (p : ℤ[X]) (N : ℕ) (hp : p.degree < N) :
    p = ∑ s ∈ Finset.range N, C (p.coeff s) * X ^ s := by
  rcases eq_or_ne p 0 with h0 | h0
  · subst h0; simp
  · conv_lhs => rw [p.as_sum_range' N ((natDegree_lt_iff_degree_lt h0).2 hp)]
    exact Finset.sum_congr rfl fun s _ => (C_mul_X_pow_eq_monomial).symm

theorem sum_mul_coeff_eq_coeff_mul (b p : ℤ[X]) (k r : ℕ) (hp : p.degree < k) :
    ∑ s : Fin k, (b * X ^ (s : ℕ)).coeff r * p.coeff s = (b * p).coeff r := by
  conv_rhs => rw [eq_sum_coeff_mul_pow_of_degree_lt p k hp, Finset.mul_sum, finsetSum_coeff, Finset.sum_range]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [mul_left_comm, coeff_C_mul, mul_comm]

theorem sum_mod_coeff_eq_coeff_mod (b p : ℤ[X]) (N r : ℕ) (hp : p.degree < N) :
    ∑ s : Fin N, (X ^ (s : ℕ) %ₘ b).coeff r * p.coeff s = (p %ₘ b).coeff r := by
  conv_rhs => rw [eq_sum_coeff_mul_pow_of_degree_lt p N hp]
  rw [← modByMonicHom_apply, map_sum, finsetSum_coeff,
    Fin.sum_univ_eq_sum_range (fun s => (X ^ s %ₘ b).coeff r * p.coeff s) N]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← smul_eq_C_mul, map_smul, modByMonicHom_apply, coeff_smul, smul_eq_mul, mul_comm]

theorem sum_div_coeff_eq_coeff_div (b p : ℤ[X]) (N r : ℕ) (hp : p.degree < N) :
    ∑ s : Fin N, (X ^ (s : ℕ) /ₘ b).coeff r * p.coeff s = (p /ₘ b).coeff r := by
  let F : ℤ[X] →+ ℤ[X] := AddMonoidHom.mk' (fun q => q /ₘ b) (fun q₁ q₂ => add_divByMonic q₁ q₂)
  have hF : ∀ q, F q = q /ₘ b := fun q => rfl
  conv_rhs => rw [eq_sum_coeff_mul_pow_of_degree_lt p N hp, ← hF, map_sum, finsetSum_coeff]
  rw [Fin.sum_univ_eq_sum_range (fun s => (X ^ s /ₘ b).coeff r * p.coeff s) N]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [hF, ← smul_eq_C_mul, smul_divByMonic, coeff_smul, smul_eq_mul, mul_comm]

theorem vanishingProduct_monic_natDegree (v : ℤ) (P J : ℕ) : (progressionRootPolynomial v P J).Monic ∧ (progressionRootPolynomial v P J).natDegree = J := by
  refine ⟨monic_prod_of_monic _ _ fun j _ => monic_X_sub_C _, ?_⟩
  unfold progressionRootPolynomial
  rw [natDegree_prod_of_monic _ _ fun j _ => monic_X_sub_C _,
    Finset.sum_congr rfl fun j _ => natDegree_X_sub_C _]
  simp

theorem degree_vanishingProduct (v : ℤ) (P J : ℕ) : (progressionRootPolynomial v P J).degree = J := by
  rw [degree_eq_natDegree (vanishingProduct_monic_natDegree v P J).1.ne_zero, (vanishingProduct_monic_natDegree v P J).2]

theorem division_matrix_identities (v : ℤ) (P J k : ℕ) :
    coeffInclusionMatrix J (k + J) * remainderMatrix (progressionRootPolynomial v P J) J (k + J) +
        multMatrix (progressionRootPolynomial v P J) k (k + J) * quotientMatrix (progressionRootPolynomial v P J) k (k + J) = 1 ∧
      remainderMatrix (progressionRootPolynomial v P J) J (k + J) * coeffInclusionMatrix J (k + J) = 1 ∧
      quotientMatrix (progressionRootPolynomial v P J) k (k + J) * multMatrix (progressionRootPolynomial v P J) k (k + J) = 1 ∧
      remainderMatrix (progressionRootPolynomial v P J) J (k + J) * multMatrix (progressionRootPolynomial v P J) k (k + J) = 0 := by
  set b := progressionRootPolynomial v P J with hbDef
  have hb : b.Monic := (vanishingProduct_monic_natDegree v P J).1
  have hDegreeB : b.degree = J := degree_vanishingProduct v P J
  have hDegreeBMul : ∀ p : ℤ[X], (b * p).degree = (J : WithBot ℕ) + p.degree := fun p => by
    rw [degree_mul, hDegreeB]
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext r i
    rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.one_apply]
    have hDegreeModLtJ : (X ^ (i : ℕ) %ₘ b).degree < J := hDegreeB ▸ degree_modByMonic_lt _ hb
    have hDegreeDivLtK : (X ^ (i : ℕ) /ₘ b).degree < k := by
      by_cases hiLt3 : (i : ℕ) < J
      · rw [(divByMonic_eq_zero_iff hb).2 (by rw [degree_X_pow, hDegreeB]; exact_mod_cast hiLt3), degree_zero]
        exact WithBot.bot_lt_coe _
      · refine lt_of_le_of_lt degree_le_natDegree ?_
        rw [natDegree_divByMonic _ hb, natDegree_X_pow, (vanishingProduct_monic_natDegree v P J).2]
        exact_mod_cast (show (i : ℕ) - J < k by omega)
    have h1 : ∑ s : Fin J, coeffInclusionMatrix J (k + J) r s * remainderMatrix b J (k + J) s i = (X ^ (i : ℕ) %ₘ b).coeff r := by
      simp only [coeffInclusionMatrix, remainderMatrix, ite_mul, one_mul, zero_mul]
      by_cases hr : (r : ℕ) < J
      · rw [Finset.sum_eq_single ⟨r, hr⟩]
        · simp
        · intro s _ hs
          have hNonzero : ¬ ((r : ℕ) = (s : ℕ)) := fun h => hs (Fin.ext h.symm)
          simp [hNonzero]
        · simp
      · rw [Finset.sum_eq_zero]
        · exact (coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hDegreeModLtJ (by exact_mod_cast (not_lt.1 hr)))).symm
        · intro s _
          have hNonzero : ¬ ((r : ℕ) = (s : ℕ)) := fun h => hr (h ▸ s.2)
          simp [hNonzero]
    have h2 : ∑ s : Fin k, multMatrix b k (k + J) r s * quotientMatrix b k (k + J) s i = (b * (X ^ (i : ℕ) /ₘ b)).coeff r :=
      sum_mul_coeff_eq_coeff_mul b _ k r hDegreeDivLtK
    rw [h1, h2, ← coeff_add, modByMonic_add_div, coeff_X_pow]
    simp only [Fin.ext_iff]
  · ext r i
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hX : ((X : ℤ[X]) ^ (i : ℕ)).degree < ((k + J : ℕ) : WithBot ℕ) := by
      rw [degree_X_pow]; exact_mod_cast (show (i : ℕ) < k + J by omega)
    have h := sum_mod_coeff_eq_coeff_mod b (X ^ (i : ℕ)) (k + J) r hX
    have hs : ∀ s : Fin (k + J), remainderMatrix b J (k + J) r s * coeffInclusionMatrix J (k + J) s i =
        (X ^ (s : ℕ) %ₘ b).coeff r * (X ^ (i : ℕ) : ℤ[X]).coeff s := fun s => by
      simp only [remainderMatrix, coeffInclusionMatrix, coeff_X_pow]
    rw [Finset.sum_congr rfl fun s _ => hs s, h,
      (modByMonic_eq_self_iff hb).2 (by rw [degree_X_pow, hDegreeB]; exact_mod_cast i.2), coeff_X_pow]
    simp only [Fin.ext_iff]
  · ext r i
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hd : (b * X ^ (i : ℕ)).degree < ((k + J : ℕ) : WithBot ℕ) := by
      rw [hDegreeBMul, degree_X_pow]; exact_mod_cast (show J + (i : ℕ) < k + J by omega)
    rw [show (∑ s : Fin (k + J), quotientMatrix b k (k + J) r s * multMatrix b k (k + J) s i) =
        ∑ s : Fin (k + J), (X ^ (s : ℕ) /ₘ b).coeff r * (b * X ^ (i : ℕ)).coeff s from rfl,
      sum_div_coeff_eq_coeff_div b _ (k + J) r hd, mul_divByMonic_cancel_left _ hb, coeff_X_pow]
    simp only [Fin.ext_iff]
  · ext r i
    rw [Matrix.mul_apply, Matrix.zero_apply]
    have hd : (b * X ^ (i : ℕ)).degree < ((k + J : ℕ) : WithBot ℕ) := by
      rw [hDegreeBMul, degree_X_pow]; exact_mod_cast (show J + (i : ℕ) < k + J by omega)
    rw [show (∑ s : Fin (k + J), remainderMatrix b J (k + J) r s * multMatrix b k (k + J) s i) =
        ∑ s : Fin (k + J), (X ^ (s : ℕ) %ₘ b).coeff r * (b * X ^ (i : ℕ)).coeff s from rfl,
      sum_mod_coeff_eq_coeff_mod b _ (k + J) r hd,
      (modByMonic_eq_zero_iff_dvd hb).2 (dvd_mul_right _ _), coeff_zero]

theorem progressionEval_eq_mul_remainder (v : ℤ) (P J k : ℕ) :
    progressionEvalMatrix v P J (k + J) = progressionEvalMatrix v P J J * remainderMatrix (progressionRootPolynomial v P J) J (k + J) := by
  set b := progressionRootPolynomial v P J with hbDef
  have hb : b.Monic := (vanishingProduct_monic_natDegree v P J).1
  ext j i
  rw [Matrix.mul_apply]
  set u : ℤ := v + (P : ℤ) * (j : ℕ) with hu
  have hEvalBZero : b.eval u = 0 := by
    rw [hbDef, progressionRootPolynomial, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hu])
  have h := congrArg (eval u) (modByMonic_add_div (X ^ (i : ℕ)) b)
  rw [eval_add, eval_mul, hEvalBZero, zero_mul, add_zero, eval_pow, eval_X] at h
  have hJPos : 0 < J := Nat.lt_of_le_of_lt (Nat.zero_le _) j.2
  have hb1 : b ≠ 1 := by
    intro h1
    have := (vanishingProduct_monic_natDegree v P J).2
    rw [← hbDef, h1, natDegree_one] at this
    omega
  have hlt : (X ^ (i : ℕ) %ₘ b).natDegree < J := by
    have := natDegree_modByMonic_lt (X ^ (i : ℕ)) hb hb1
    rwa [(vanishingProduct_monic_natDegree v P J).2] at this
  show u ^ (i : ℕ) = _
  rw [← h, eval_eq_sum_range' hlt,
    ← Fin.sum_univ_eq_sum_range (fun s => (X ^ (i : ℕ) %ₘ b).coeff s * u ^ s) J]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [progressionEvalMatrix, remainderMatrix, ← hu]
  ring

end ZeroEstimates.Field.SlopeEstimates
