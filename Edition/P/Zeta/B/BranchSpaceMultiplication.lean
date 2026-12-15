/- Reading edition
Proves that pulling back branch subspaces along multiplication matrices by polynomials
nonvanishing at the kernel point recovers the smaller branch, via symmetric power
commutation identities.
-/

module
public import P.Zeta.P.PresentationMatricesForLocalExpansion
public import P.ZeroEstimates.B.BranchSpaceComapUnderLinearForms
public import P.Auxiliary.K.KernelsOfTruncatedSymmetricPowers
public import P.Auxiliary.P.PolynomialMultiplicationMatrixIdentities
public import P.Auxiliary.S.SymmetricPowerMatricesAndFrobeniusShifts

@[expose] public section

noncomputable section
open MeasureTheory Polynomial
open scoped BigOperators NumberField NNReal ENNReal

namespace ZetaTheory.GridApproximation.Scatter

open AuxiliaryTheory ZeroEstimates ZeroEstimates.Field MetricCone

namespace BranchMultiplication

open LocalModels
open scoped Matrix

variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

theorem sum_linear_shift_coeff_eq (l l' f : K[X]) {d e j : ℕ} (hf : f.natDegree ≤ d) (hj : j < e) :
    ∑ m : Fin (e + d), C ((f * X ^ j).coeff (m : ℕ)) * (l ^ (m : ℕ) * l' ^ (e + d - 1 - m)) =
      (∑ i : Fin (d + 1), C (f.coeff i) * (l ^ (i : ℕ) * l' ^ (d + 1 - 1 - i))) *
        (l ^ j * l' ^ (e - 1 - j)) := by
  have e1 : ∑ m : Fin (e + d), C ((f * X ^ j).coeff (m : ℕ)) * (l ^ (m : ℕ) * l' ^ (e + d - 1 - m)) =
      ∑ m ∈ Finset.range (e + d), C ((f * X ^ j).coeff m) * (l ^ m * l' ^ (e + d - 1 - m)) :=
    Fin.sum_univ_eq_sum_range (fun m => C ((f * X ^ j).coeff m) * (l ^ m * l' ^ (e + d - 1 - m))) (e + d)
  have e2 : ∑ i : Fin (d + 1), C (f.coeff i) * (l ^ (i : ℕ) * l' ^ (d + 1 - 1 - i)) =
      ∑ i ∈ Finset.range (d + 1), C (f.coeff i) * (l ^ i * l' ^ (d + 1 - 1 - i)) :=
    Fin.sum_univ_eq_sum_range (fun i => C (f.coeff i) * (l ^ i * l' ^ (d + 1 - 1 - i))) (d + 1)
  rw [e1, e2, Finset.sum_mul, ← Finset.sum_range_add_sum_Ico _ (show j ≤ e + d by omega),
    Finset.sum_eq_zero (s := Finset.range j), zero_add, Finset.sum_Ico_eq_sum_range]
  · beta_reduce
    refine (Finset.sum_subset (Finset.range_mono (show d + 1 ≤ e + d - j by omega)) ?_).symm.trans
      (Finset.sum_congr rfl fun i hi => ?_)
    · intro i _ hi
      rw [Finset.mem_range, not_lt] at hi
      rw [coeff_mul_X_pow', if_pos (by omega), show j + i - j = i by omega,
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), C_0, zero_mul]
    · rw [Finset.mem_range] at hi
      rw [coeff_mul_X_pow', if_pos (by omega), show j + i - j = i by omega,
        show e + d - 1 - (j + i) = (d + 1 - 1 - i) + (e - 1 - j) by omega]
      ring
  · intro m hm
    rw [Finset.mem_range] at hm
    rw [coeff_mul_X_pow', if_neg (by omega), C_0, zero_mul]

theorem symPow_mul_multMatrix_eq (g : Matrix (Fin 2) (Fin 2) K) {q : K[X]} {d : ℕ} (hq : q.natDegree ≤ d) (e : ℕ) :
    symPowMatrix g (e + d) * multMatrix q e (e + d) =
      multMatrix (∑ i : Fin (d + 1), C (q.coeff i) * (linearForm g 0 ^ (i : ℕ) * linearForm g 1 ^ (d + 1 - 1 - i)))
        e (e + d) * symPowMatrix g e := by
  have hcols : symPowMatrix g e =
      Truncation.sigmaMatrices (fun j : Fin e => linearForm g 0 ^ (j : ℕ) * linearForm g 1 ^ (e - 1 - j)) e := by
    have h1 := Truncation.trunc_mul_coordChange g e e
    rwa [Truncation.trunc_eq_mulMatrix_one, Truncation.mulMatrix_one, Matrix.one_mul] at h1
  rw [hcols, Truncation.mulMatrix_mul_coeffMatrix _ (fun j => Truncation.natDegree_coordChange_column_lt g j)]
  ext r j
  have hcol : (symPowMatrix g (e + d) * multMatrix q e (e + d)) r j =
      (symPowMatrix g (e + d) *ᵥ PolynomialAction2.conjugationEndomorphism (e + d) (q * X ^ (j : ℕ))) r := by
    simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, multMatrix, PolynomialAction2.conjugationEndomorphism]
  rw [hcol, PolynomialAction2.symPowMatrix_mulVec_eq_coeffVector]
  simp only [PolynomialAction2.conjugationEndomorphism, Truncation.sigmaMatrices]
  rw [sum_linear_shift_coeff_eq _ _ _ hq j.2]

theorem comap_transformed_multMatrix {U : ℕ → M.Sub Unit} (hU : Monotone U) {q : K[X]} (hq : q.coeff 0 ≠ 0)
    (e d : ℕ) :
    (Determinant2.transformedFamily U (e + d)).comap2 (multMatrix q e (e + d)) = Determinant2.transformedFamily U e := by
  apply le_antisymm
  · rw [SubmoduleModel.Sub.le_iff_pointwise]
    intro x hx
    rw [SubmoduleModel.Sub.mem_comap2] at hx
    have hx' := ZeroEstimates.mem_prod_sub_iff.1 hx
    refine ZeroEstimates.mem_prod_sub_iff.2 ?_
    have key : ∀ n : ℕ, ∀ m : Fin e, (m : ℕ) = n → (fun _ : Unit => x m) ∈ (U m).1 := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro m hm
        have hlt : (m : ℕ) < e + d := by omega
        have hout := hx' ⟨m, hlt⟩
        have hsum : (fun _ : Unit => act2 M.W (multMatrix q e (e + d)) x ⟨m, hlt⟩) =
            ∑ i : Fin e, (q * X ^ (i : ℕ)).coeff m • (fun _ : Unit => x i) := by
          funext u
          rw [Finset.sum_apply]
          rfl
        rw [hsum, ← Finset.add_sum_erase _ _ (Finset.mem_univ m)] at hout
        have hErasedSumMem : ∑ i ∈ Finset.univ.erase m, (q * X ^ (i : ℕ)).coeff m • (fun _ : Unit => x i) ∈
            (U m).1 := by
          refine Submodule.sum_mem _ fun i hi => ?_
          by_cases hi' : (i : ℕ) < m
          · exact Submodule.smul_mem _ _
              (SubmoduleModel.Sub.le_iff_pointwise.1 (hU (le_of_lt hi')) (ih i (by omega) i rfl))
          · have hIndexNeM : (i : ℕ) ≠ m := fun h' => (Finset.ne_of_mem_erase hi) (Fin.ext h')
            rw [coeff_mul_X_pow', if_neg (by omega), zero_smul]
            exact Submodule.zero_mem _
        have hm0 : (q * X ^ (m : ℕ)).coeff m = q.coeff 0 := by
          rw [coeff_mul_X_pow', if_pos le_rfl, Nat.sub_self]
        have hdiff := Submodule.sub_mem _ hout hErasedSumMem
        rw [add_sub_cancel_right, hm0] at hdiff
        exact (Submodule.smul_mem_iff _ hq).1 hdiff
    exact fun m => key m m rfl
  · rw [← SubmoduleModel.Sub.map_le_iff_le_comap2]
    refine Determinant2.map_le_of_lower_triangular hU fun i j hij => ?_
    show (q * X ^ (j : ℕ)).coeff i = 0
    rw [coeff_mul_X_pow', if_neg (by omega)]

theorem comap_branchSpace_multMatrix {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {U : ℕ → M.Sub Unit}
    (hU : Monotone U) {f : K[X]} {d : ℕ} (hf : f.natDegree ≤ d)
    (h0 : ∑ i ∈ Finset.range (d + 1), f.coeff i * (kernelVector g).1 ^ i * (kernelVector g).2 ^ (d - i) ≠ 0) (e : ℕ) :
    (Determinant2.branchSpace g U (e + d)).comap2 (multMatrix f e (e + d)) = Determinant2.branchSpace g U e := by
  classical
  obtain ⟨y, hy⟩ := PolynomialAction2.exists_symPowMatrix_preimage hg (PolynomialAction2.conjugationEndomorphism (d + 1) f)
  obtain ⟨q, hQMem, rfl⟩ := PolynomialAction2.exists_polynomial_coeffVector y
  have hQNatDegreeLe : q.natDegree ≤ d := Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun N hN =>
    (Polynomial.degree_lt_iff_coeff_zero q (d + 1)).1 hQMem N (by omega)
  have hfd : f.degree < ((d + 1 : ℕ) : WithBot ℕ) :=
    (Polynomial.degree_le_of_natDegree_le hf).trans_lt (WithBot.coe_lt_coe.2 (Nat.lt_succ_self d))
  have hQNonneg2 : q.coeff 0 ≠ 0 := by
    intro hQNonneg2
    apply h0
    have hL : (evalRow (kernelVector g) (d + 1) *ᵥ PolynomialAction2.conjugationEndomorphism (d + 1) f) () =
        ∑ i ∈ Finset.range (d + 1), f.coeff i * (kernelVector g).1 ^ i * (kernelVector g).2 ^ (d - i) := by
      rw [Finset.sum_range]
      simp only [Matrix.mulVec, dotProduct, evalRow, PolynomialAction2.conjugationEndomorphism, Nat.add_sub_cancel]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hp : (g 0 0 * (kernelVector g).1 + g 0 1 * (kernelVector g).2, g 1 0 * (kernelVector g).1 + g 1 1 * (kernelVector g).2) =
        ((0 : K), g.det) := by
      simp only [kernelVector, Matrix.det_fin_two, Prod.mk.injEq]
      constructor <;> ring
    rw [← hL, hy, Matrix.mulVec_mulVec, LocalModels.evalRow_mul_symPowMatrix, hp]
    simp only [Matrix.mulVec, dotProduct, evalRow, PolynomialAction2.conjugationEndomorphism]
    rw [Fin.sum_univ_succ]
    simp [hQNonneg2]
  have hFExpansion : f = ∑ i : Fin (d + 1), C (q.coeff i) * (linearForm g 0 ^ (i : ℕ) * linearForm g 1 ^ (d + 1 - 1 - i)) := by
    have hy' := hy
    rw [PolynomialAction2.symPowMatrix_mulVec_eq_coeffVector] at hy'
    exact PolynomialAction2.eq_of_coeffVector_eq hfd (PolynomialAction2.degree_symPow_expansion_lt g _) hy'
  have hF : ∀ n, IsUnit (symPowMatrix g n).det := fun n => (det_symPowMatrix_ne_zero hg n).isUnit
  have key : symPowMatrix g (e + d) * multMatrix q e (e + d) = multMatrix f e (e + d) * symPowMatrix g e := by
    rw [symPow_mul_multMatrix_eq g hQNatDegreeLe e, ← hFExpansion]
  have hInvMulEqMulInv : (symPowMatrix g (e + d))⁻¹ * multMatrix f e (e + d) = multMatrix q e (e + d) * (symPowMatrix g e)⁻¹ := by
    calc (symPowMatrix g (e + d))⁻¹ * multMatrix f e (e + d)
        = (symPowMatrix g (e + d))⁻¹ * (multMatrix f e (e + d) * symPowMatrix g e) * (symPowMatrix g e)⁻¹ := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (hF e), Matrix.mul_one]
      _ = multMatrix q e (e + d) * (symPowMatrix g e)⁻¹ := by
          rw [← key, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (hF (e + d)), Matrix.one_mul]
  simp only [Determinant2.branchSpace]
  rw [SubmoduleModel.Sub.map_eq_comap_of_inverse (Matrix.mul_nonsing_inv _ (hF (e + d))) (Matrix.nonsing_inv_mul _ (hF (e + d))),
    SubmoduleModel.Sub.map_eq_comap_of_inverse (Matrix.mul_nonsing_inv _ (hF e)) (Matrix.nonsing_inv_mul _ (hF e)),
    SubmoduleModel.Sub.comap_comap2, hInvMulEqMulInv, ← SubmoduleModel.Sub.comap_comap2, comap_transformed_multMatrix hU hQNonneg2]

end BranchMultiplication

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : LocalExpansionData L)
variable {k : ℕ}

theorem comap_localBranch_multMatrix (E : h.ExpansionData k) (z : Fin k → h.W.M.F) (v : Fin k) (a : ℤ) (e d : ℕ)
    (F : (𝓞 L)[X]) (hF : F.natDegree ≤ d) (h0 : evalHomogenized F d (LocalModels.kernelVector (E.g v)) ≠ 0) :
    SubmoduleModel.Sub.comap2 (toF (LocalModels.multMatrix F e (e + d))) (localBranchSub E z v a (e + d)) = localBranchSub E z v a e := by
  have hU : Monotone fun j : ℕ => (z v).step ((a : ℝ) - (j : ℝ)) := by
    intro i j hij
    apply (z v).anti
    have : (i : ℝ) ≤ j := by exact_mod_cast hij
    linarith
  have hMapEq12 : (toF (LocalModels.multMatrix F e (e + d)) : Matrix (Fin (e + d)) (Fin e) L) =
      LocalModels.multMatrix (F.map (algebraMap (𝓞 L) L)) e (e + d) := by
    rw [toF, LocalModels.map_multMatrix]
  have hMappedNatDegreeLe : (F.map (algebraMap (𝓞 L) L)).natDegree ≤ d := Polynomial.natDegree_map_le.trans hF
  have hCoeffSum : ∑ i ∈ Finset.range (d + 1), (F.map (algebraMap (𝓞 L) L)).coeff i *
      (LocalModels.kernelVector (E.g v)).1 ^ i * (LocalModels.kernelVector (E.g v)).2 ^ (d - i) ≠ 0 := by
    convert h0 using 1
    unfold evalHomogenized
    simp only [Polynomial.coeff_map]
  rw [hMapEq12]
  exact BranchMultiplication.comap_branchSpace_multMatrix (E.det v) hU hMappedNatDegreeLe hCoeffSum e

theorem comap_localBranch_shiftOverlap (E : h.ExpansionData k) (z : Fin k → h.W.M.F) (v : Fin k) (a : ℤ) (e : ℕ) :
    SubmoduleModel.Sub.comap2 (toF (LocalModels.multMatrix (shiftOverlap E v) e (e + 1))) (localBranchSub E z v (a + 1) (e + 1)) = localBranchSub E z v a e := by
  have hMapEq12 : (toF (LocalModels.multMatrix (shiftOverlap E v) e (e + 1)) : Matrix (Fin (e + 1)) (Fin e) L) =
      LocalModels.multMatrix (LocalModels.linearForm (E.g v) 0 ^ 1) e (e + 1) := by
    rw [toF, LocalModels.map_multMatrix, pow_one, shiftOverlap, LocalModels.PolynomialAction2.map_linearForm, E.cast v]
  rw [hMapEq12]
  have hs := ZeroEstimates.comap_mult_pow_self_branch_space (M := h.W.M) (E.det v) 1
    (fun j : ℕ => (z v).step ((((a + 1 : ℤ)) : ℝ) - (j : ℝ))) e (e + 1) rfl
  have hStepShift : (fun j : ℕ => (z v).step ((((a + 1 : ℤ)) : ℝ) - ((j + 1 : ℕ) : ℝ))) =
      fun j : ℕ => (z v).step ((a : ℝ) - (j : ℝ)) := by
    funext j
    congr 1
    push_cast
    ring
  beta_reduce at hs
  rw [hStepShift] at hs
  exact hs

end ZetaTheory.GridApproximation.Scatter
