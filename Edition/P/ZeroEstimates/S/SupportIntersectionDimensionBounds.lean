/- Reading edition
Uses multiplication by a product of linear factors to relate successive support
intersections and bounds their dimensions under a variance distance hypothesis.
-/

module

public import P.ZeroEstimates.S.ShiftMatrixComapAndMapOnGradedSteps
public import P.ZeroEstimates.B.BranchSpaceComapUnderLinearForms
public import P.Auxiliary.C.CoordinateFiltrationsAndIntegerSteps
public import P.Auxiliary.R.RelativeSizeCalculusDimension
public import P.Auxiliary.K.KernelsOfTruncatedSymmetricPowers

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroEstimates
open AuxiliaryTheory MetricCone PrimeCoordinates LocalModels Determinant2

open Polynomial in
def jointLinearProduct {A : ArithmeticModel} {k : ℕ} (E : ArithmeticModel.IntegralSupportData A k) (s : Fin k → ℕ) : ℚ[X] :=
  ∏ v, (C (E.g v 0 0) * X + C (E.g v 0 1)) ^ s v

theorem comap_joint_sub_eq {A : ArithmeticModel} {k : ℕ} (E : ArithmeticModel.IntegralSupportData A k) (s : Fin k → ℕ) (n : ℤ) (e : ℕ) :
    SubmoduleModel.Sub.comap2 (LocalModels.multMatrix (jointLinearProduct E s) e (e + ∑ v, s v)) (jointVertexSub E s (n + 1) (e + ∑ v, s v)) =
      jointVertexSub E s n e := by
  classical
  have hinf : ∀ X : Fin k → A.M.Sub (Fin (e + ∑ v, s v)),
      SubmoduleModel.Sub.comap2 (LocalModels.multMatrix (jointLinearProduct E s) e (e + ∑ v, s v)) (⨅ v, X v) =
        ⨅ v, SubmoduleModel.Sub.comap2 (LocalModels.multMatrix (jointLinearProduct E s) e (e + ∑ v, s v)) (X v) := by
    intro X
    ext x
    show act2 A.M.W _ x ∈ (⨅ v, X v).1 ↔ x ∈ (⨅ v, SubmoduleModel.Sub.comap2 _ (X v)).1
    rw [Truncation.mem_iInf_iff, Truncation.mem_iInf_iff]
    rfl
  unfold jointVertexSub
  rw [hinf]
  congr 1
  funext v
  have hStepFormula : ∀ (a : ℤ) (e' : ℕ),
      vertexSymPowSub E v a e' = branchSpace (E.g v) (fun j : ℕ => (E.z v).step ((a : ℝ) - (j : ℝ))) e' := fun _ _ => rfl
  rw [hStepFormula, hStepFormula]
  have hmono : ∀ a : ℤ, Monotone fun j : ℕ => (E.z v).step ((a : ℝ) - (j : ℝ)) := by
    intro a i j hij
    apply (E.z v).anti
    have : (i : ℝ) ≤ j := by exact_mod_cast hij
    linarith
  have hProductSplitAtV : jointLinearProduct E s =
      linearForm (E.g v) 0 ^ s v * ∏ w ∈ Finset.univ.erase v, linearForm (E.g w) 0 ^ s w :=
    (Finset.mul_prod_erase _ (fun w => linearForm (E.g w) 0 ^ s w) (Finset.mem_univ v)).symm
  have hsum : ∑ w, s w = s v + ∑ w ∈ Finset.univ.erase v, s w :=
    (Finset.add_sum_erase _ s (Finset.mem_univ v)).symm
  have hp : (∏ w ∈ Finset.univ.erase v, linearForm (E.g w) 0 ^ s w).natDegree + e ≤
      e + ∑ w ∈ Finset.univ.erase v, s w := by
    have h1 := Polynomial.natDegree_prod_le (Finset.univ.erase v) (fun w => linearForm (E.g w) 0 ^ s w)
    have h2 : ∑ w ∈ Finset.univ.erase v, (linearForm (E.g w) 0 ^ s w).natDegree ≤
        ∑ w ∈ Finset.univ.erase v, s w :=
      Finset.sum_le_sum fun w _ => PolynomialAction2.natDegree_linear_form_pow_le _ 0 _
    omega
  have hoff : ∀ w ∈ Finset.univ.erase v, E.g v 0 0 * E.g w 0 1 - E.g v 0 1 * E.g w 0 0 ≠ 0 := by
    intro w hw
    exact sub_ne_zero.mpr (E.pairwise_first_rows_independent (Ne.symm (Finset.ne_of_mem_erase hw)))
  rw [hProductSplitAtV, ← Truncation.mulMatrix_mul_mulMatrix _ hp (e + ∑ w, s w), ← SubmoduleModel.Sub.comap_comap2,
    comap_mult_pow_self_branch_space (E.det v) (s v) _ (e + ∑ w ∈ Finset.univ.erase v, s w) (e + ∑ w, s w)
      (by omega),
    comap_mult_prod_other_branch_space (E.det v) (fun i j hij => hmono _ (Nat.add_le_add_right hij (s v))) E.g s
      (Finset.univ.erase v) hoff e _ rfl]
  congr 1
  funext j
  congr 1
  push_cast
  ring

theorem dim_joint_sub_succ_le {A : ArithmeticModel} {k : ℕ} (E : ArithmeticModel.IntegralSupportData A k) (s : Fin k → ℕ) (n : ℤ) (e : ℕ) :
    FiniteRankModel.size2 (jointVertexSub E s (n + 1) (e + ∑ v, s v)) ≤
      FiniteRankModel.size2 (jointVertexSub E s n e) + ∑ v, ∑ i ∈ Finset.range (s v),
        FiniteRankModel.size2 ((E.z v).step (((n + 1 : ℤ) : ℝ) * s v - i)) := by
  classical
  have H := distinct_chart_jet_matrix (M := A.M) E.g E.det E.pairwise_first_rows_independent s e
  dsimp only at H
  obtain ⟨-, hLinearFormCondition⟩ := H
  have hq : (∏ v, linearForm (E.g v) 0 ^ s v) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun v _ => pow_ne_zero _ (PolynomialAction2.linearForm_zero_ne_zero (E.det v))
  have hProductNatDegreeLe : (∏ v, linearForm (E.g v) 0 ^ s v).natDegree ≤ ∑ v, s v :=
    (Polynomial.natDegree_prod_le _ _).trans
      (Finset.sum_le_sum fun v _ => PolynomialAction2.natDegree_linear_form_pow_le _ 0 _)
  have ht := comap_multMatrix_bot (M := A.M) hq e (∑ v, s v) hProductNatDegreeLe
  have hlg := Truncation.dim_eq_map_add_comap_of_exact ht hLinearFormCondition (jointVertexSub E s (n + 1) (e + ∑ v, s v))
  have hc : SubmoduleModel.Sub.comap2 (multMatrix (∏ v, linearForm (E.g v) 0 ^ s v) e (e + ∑ v, s v))
      (jointVertexSub E s (n + 1) (e + ∑ v, s v)) = jointVertexSub E s n e := comap_joint_sub_eq E s n e
  rw [hlg, hc, add_comm]
  gcongr
  set U : Fin k → ℕ → A.M.Sub Unit :=
    fun v j => (E.z v).step ((((n + 1) * (s v : ℤ) : ℤ) : ℝ) - (j : ℝ)) with hU
  have hmono : ∀ v, Monotone (U v) := by
    intro v i j hij
    apply (E.z v).anti
    have : (i : ℝ) ≤ j := by exact_mod_cast hij
    linarith
  have hle : SubmoduleModel.Sub.map (fun i j => truncInvSymPow (E.g i.1) (s i.1) (e + ∑ v, s v) i.2 j)
      (jointVertexSub E s (n + 1) (e + ∑ v, s v)) ≤
      Truncation.blockProduct (fun v (i : Fin (s v)) => (⟨v, i⟩ : Σ w, Fin (s w)))
        (fun v => transformedFamily (U v) (s v)) := by
    apply Truncation.map_le_blockProduct
    intro v
    have hsub : (Matrix.submatrix (fun i j => truncInvSymPow (E.g i.1) (s i.1) (e + ∑ v, s v) i.2 j)
        (fun i : Fin (s v) => (⟨v, i⟩ : Σ w, Fin (s w))) id) = truncInvSymPow (E.g v) (s v) (e + ∑ v, s v) := by
      ext i j; rfl
    rw [hsub]
    have hF : IsUnit (symPowMatrix (E.g v) (e + ∑ v, s v)).det := (det_symPowMatrix_ne_zero (E.det v) _).isUnit
    have hFactorProductEq : truncInvSymPow (E.g v) (s v) (e + ∑ v, s v) * symPowMatrix (E.g v) (e + ∑ v, s v) =
        trunc ℚ (s v) (e + ∑ v, s v) := by
      unfold truncInvSymPow
      rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hF, Matrix.mul_one]
    calc SubmoduleModel.Sub.map (truncInvSymPow (E.g v) (s v) (e + ∑ v, s v)) (jointVertexSub E s (n + 1) (e + ∑ v, s v))
        ≤ SubmoduleModel.Sub.map (truncInvSymPow (E.g v) (s v) (e + ∑ v, s v))
            (vertexSymPowSub E v ((n + 1) * s v) (e + ∑ v, s v)) := SubmoduleModel.Sub.map_mono2 _ (iInf_le _ v)
      _ = SubmoduleModel.Sub.map (trunc ℚ (s v) (e + ∑ v, s v)) (transformedFamily (U v) (e + ∑ v, s v)) := by
          show SubmoduleModel.Sub.map _ (SubmoduleModel.Sub.map (symPowMatrix (E.g v) _) (transformedFamily (U v) _)) = _
          rw [SubmoduleModel.Sub.map_map2, hFactorProductEq]
      _ ≤ transformedFamily (U v) (s v) := map_trunc_le (hmono v) _ _
  refine (FiniteRankModel.dim_mono hle).trans (le_of_eq ?_)
  rw [Truncation.dim_blockProduct_eq_sum (f := fun v (i : Fin (s v)) => (⟨v, i⟩ : Σ w, Fin (s w))) Function.bijective_id]
  refine Finset.sum_congr rfl fun v _ => ?_
  unfold transformedFamily
  rw [LocalModels.rank_sigmaTensor, Fin.sum_univ_eq_sum_range (fun i => FiniteRankModel.size2 (U v i))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hU]
  congr 2
  push_cast
  ring

theorem dim_intersection_le_mul_dim_shift {A : ArithmeticModel} {k : ℕ} (E : ArithmeticModel.IntegralSupportData A k) {s : Fin k → ℕ} {W : ℤ → A.M.Sub Unit}
    (hW : IsCommonStepApproximation E s W) (hk : 1 ≤ k) (n : ℤ) :
    FiniteRankModel.size2 (jointVertexSub E s n (2 * ∑ v, s v + 1)) ≤ (2 * ∑ v, s v + 1) * FiniteRankModel.size2 (W (n - 3)) := by
  classical
  have hForAllLtMultiplicity : ∀ (v : Fin k) (m : ℤ) (i : ℕ), i < s v →
      FiniteRankModel.size2 ((E.z v).step ((m : ℝ) * s v - i)) ≤ FiniteRankModel.size2 (W (m - 2)) := by
    intro v m i hi
    apply FiniteRankModel.dim_mono
    have h1 : (E.z v).step ((m : ℝ) * s v - i) ≤ (E.z v).step (((m - 1 : ℤ) : ℝ) * s v) := by
      apply (E.z v).anti
      have : (i : ℝ) ≤ s v := by exact_mod_cast hi.le
      push_cast
      nlinarith
    have h2 := hW.ge v (m - 1)
    rw [show m - 1 - 1 = m - 2 by ring] at h2
    exact h1.trans h2
  have hsum : ∀ m : ℤ, n - 1 ≤ m →
      ∑ v, ∑ i ∈ Finset.range (s v), FiniteRankModel.size2 ((E.z v).step ((m : ℝ) * s v - i)) ≤
        (∑ v, (s v : ℝ)) * FiniteRankModel.size2 (W (n - 3)) := by
    intro m hm
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun v _ => ?_
    calc ∑ i ∈ Finset.range (s v), FiniteRankModel.size2 ((E.z v).step ((m : ℝ) * s v - i))
        ≤ ∑ i ∈ Finset.range (s v), FiniteRankModel.size2 (W (n - 3)) := by
          refine Finset.sum_le_sum fun i hi => ?_
          refine (hForAllLtMultiplicity v m i (Finset.mem_range.mp hi)).trans (FiniteRankModel.dim_mono (hW.anti (by omega)))
      _ = (s v : ℝ) * FiniteRankModel.size2 (W (n - 3)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hbot : FiniteRankModel.size2 (jointVertexSub E s (n - 2) 1) ≤ FiniteRankModel.size2 (W (n - 3)) := by
    let v0 : Fin k := ⟨0, hk⟩
    have hle : jointVertexSub E s (n - 2) 1 ≤ vertexSymPowSub E v0 ((n - 2) * s v0) 1 := iInf_le _ v0
    refine (FiniteRankModel.dim_mono hle).trans ?_
    unfold vertexSymPowSub
    rw [Truncation.dim_map_of_comap_bot (Truncation.comap_bot_of_det_ne_zero (det_symPowMatrix_ne_zero (E.det v0) 1)), LocalModels.rank_sigmaTensor,
      Fin.sum_univ_one]
    apply FiniteRankModel.dim_mono
    have h2 := hW.ge v0 (n - 2)
    rw [show n - 2 - 1 = n - 3 by ring] at h2
    convert h2 using 2
    push_cast
    simp
  have h1 := dim_joint_sub_succ_le E s (n - 1) (∑ v, s v + 1)
  have h2 := dim_joint_sub_succ_le E s (n - 2) 1
  rw [show n - 1 + 1 = n by ring] at h1
  rw [show n - 2 + 1 = n - 1 by ring, show 1 + ∑ v, s v = ∑ v, s v + 1 by ring] at h2
  rw [show 2 * ∑ v, s v + 1 = ∑ v, s v + 1 + ∑ v, s v by ring]
  have h3 := hsum n (by omega)
  have h4 := hsum (n - 1) le_rfl
  push_cast at h1 h2 h3 h4 ⊢
  nlinarith

end ZeroEstimates
