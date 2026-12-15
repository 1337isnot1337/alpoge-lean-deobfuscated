/- Reading edition
Shows symmetric power matrices of GL2 elements commute with saturation of graded families,
that GL2 acts transitively on the projective line, and records basic pair score and
vanishing-order facts.
-/

module
public import P.Zeta.H.HomogenizedSubstitutionMatrices
public import P.PrimeCoordinates.P.ProjectivePairScoreTransformations
public import P.Auxiliary.G.GradedFamilySaturationByLinearProducts

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ZetaTheory.HomogenizedSubstitution
open AuxiliaryTheory AuxiliaryTheory.LocalModels AuxiliaryTheory.PrimeCoordinates ZetaTheory.WeightedSupport2

variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

theorem map_symPow_saturation_le (g : GL (Fin 2) K) (a : StructuralData M) (e : ℕ) :
    (a.saturation2 e).map (symPowMatrix (g : Matrix (Fin 2) (Fin 2) K) e) ≤
      StructuralData.saturation2 (fun e => (a e).map (symPowMatrix (g : Matrix (Fin 2) (Fin 2) K) e)) e := by
  rw [LinearProducts.saturation_eq_iSup_comap, FiniteRankModel.map_iSup2]
  refine iSup_le fun x => ?_
  obtain ⟨⟨q, m⟩, hq⟩ := x
  simp only [LinearProducts.final_consequence]
  have hInvMatrixProductEq : multMatrix q e (e + m) * symPowMatrix ((g⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) e =
      symPowMatrix ((g⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) (e + m) *
        multMatrix (homogeneousSubstitution7 m (linearForm (g : Matrix (Fin 2) (Fin 2) K) 0) (linearForm (g : Matrix (Fin 2) (Fin 2) K) 1) q) e
          (e + m) := by
    have hMatrixAtZero := natDegree_submatrixLinear_le (D := m) (natDegree_linearForm_le (g : Matrix (Fin 2) (Fin 2) K) 0)
      (natDegree_linearForm_le (g : Matrix (Fin 2) (Fin 2) K) 1) q
    rw [sym_pow_matrix_mul_mult_matrix _ (by omega), show e + m - e = m by omega]
    have := submatrixLinear_inv_cancel g⁻¹ (D := m) (u := q) hq.natDegree_le2
    rw [inv_inv] at this
    rw [this]
  rw [LinearProducts.map_symPow_eq_comap_inv2, SubmoduleModel.Sub.comap_comap2, hInvMatrixProductEq, ← SubmoduleModel.Sub.comap_comap2,
    ← LinearProducts.map_symPow_eq_comap_inv2]
  exact LinearProducts.comap_linear_product_le_saturation (a := fun e => (a e).map (symPowMatrix (g : Matrix (Fin 2) (Fin 2) K) e))
    (isLinearProduct_submatrixLinear g hq) rfl

theorem map_symPow_saturation_eq (g : GL (Fin 2) K) (a : StructuralData M) (e : ℕ) :
    (a.saturation2 e).map (symPowMatrix (g : Matrix (Fin 2) (Fin 2) K) e) =
      StructuralData.saturation2 (fun e => (a e).map (symPowMatrix (g : Matrix (Fin 2) (Fin 2) K) e)) e := by
  refine le_antisymm (map_symPow_saturation_le g a e) ?_
  have h1 := map_symPow_saturation_le g⁻¹ (fun e => (a e).map (symPowMatrix (g : Matrix (Fin 2) (Fin 2) K) e)) e
  have h2 : (fun e => ((a e).map (symPowMatrix (g : Matrix (Fin 2) (Fin 2) K) e)).map
      (symPowMatrix ((g⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) e)) = a := by
    funext e
    rw [SubmoduleModel.Sub.map_map2, ← symPowMatrix_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, symPowMatrix_one,
      SubmoduleModel.Sub.map_one2]
  simp only [h2] at h1
  calc StructuralData.saturation2 (fun e => (a e).map (symPowMatrix (g : Matrix (Fin 2) (Fin 2) K) e)) e
      = ((StructuralData.saturation2 (fun e => (a e).map (symPowMatrix (g : Matrix (Fin 2) (Fin 2) K) e)) e).map
          (symPowMatrix ((g⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) e)).map
          (symPowMatrix (g : Matrix (Fin 2) (Fin 2) K) e) := by
        rw [SubmoduleModel.Sub.map_map2, ← symPowMatrix_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, symPowMatrix_one,
          SubmoduleModel.Sub.map_one2]
    _ ≤ (a.saturation2 e).map (symPowMatrix (g : Matrix (Fin 2) (Fin 2) K) e) := SubmoduleModel.Sub.map_mono2 _ h1

theorem map_symPow_powerFamily (α β : GL (Fin 2) K) {F G F' G' : K[X]} {δ : ℕ} (hF : F.natDegree ≤ δ)
    (hG : G.natDegree ≤ δ)
    (hF' : F' = C ((α⁻¹ : GL (Fin 2) K) 1 0) * homogeneousSubstitution7 δ (linearForm (β : Matrix (Fin 2) (Fin 2) K) 0)
        (linearForm (β : Matrix (Fin 2) (Fin 2) K) 1) G +
      C ((α⁻¹ : GL (Fin 2) K) 1 1) * homogeneousSubstitution7 δ (linearForm (β : Matrix (Fin 2) (Fin 2) K) 0)
        (linearForm (β : Matrix (Fin 2) (Fin 2) K) 1) F)
    (hG' : G' = C ((α⁻¹ : GL (Fin 2) K) 0 0) * homogeneousSubstitution7 δ (linearForm (β : Matrix (Fin 2) (Fin 2) K) 0)
        (linearForm (β : Matrix (Fin 2) (Fin 2) K) 1) G +
      C ((α⁻¹ : GL (Fin 2) K) 0 1) * homogeneousSubstitution7 δ (linearForm (β : Matrix (Fin 2) (Fin 2) K) 0)
        (linearForm (β : Matrix (Fin 2) (Fin 2) K) 1) F)
    (a : StructuralData M) (e : ℕ) :
    (pullbackGraded F G δ a e).map (symPowMatrix (β : Matrix (Fin 2) (Fin 2) K) e) =
      pullbackGraded F' G' δ (fun n => (a n).map (symPowMatrix (α : Matrix (Fin 2) (Fin 2) K) n)) e := by
  subst hF' hG'
  simp only [pullbackGraded, FiniteRankModel.map_iSup2, SubmoduleModel.Sub.map_map2]
  apply le_antisymm
  · refine iSup_le fun n => iSup_le fun u => iSup_le fun hu => ?_
    have hd := natDegree_submatrixLinear_le (D := e - (δ * (n - 1) + 1))
      (natDegree_linearForm_le (β : Matrix (Fin 2) (Fin 2) K) 0) (natDegree_linearForm_le (β : Matrix (Fin 2) (Fin 2) K) 1) u
    refine le_iSup_of_le n (le_iSup_of_le (homogeneousSubstitution7 (e - (δ * (n - 1) + 1)) (linearForm (β : Matrix (Fin 2) (Fin 2) K) 0)
      (linearForm (β : Matrix (Fin 2) (Fin 2) K) 1) u) (le_iSup_of_le (by omega) (le_of_eq ?_)))
    rw [symPowMatrix_mul_mult_powerBlock α β hF hG hu]
  · refine iSup_le fun n => iSup_le fun u => iSup_le fun hu => ?_
    have hd := natDegree_submatrixLinear_le (D := e - (δ * (n - 1) + 1))
      (natDegree_linearForm_le ((β⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) 0)
      (natDegree_linearForm_le ((β⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) 1) u
    have hu2 : (homogeneousSubstitution7 (e - (δ * (n - 1) + 1)) (linearForm ((β⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) 0)
        (linearForm ((β⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) 1) u).natDegree + (δ * (n - 1) + 1) ≤ e := by
      omega
    refine le_iSup_of_le n (le_iSup_of_le _ (le_iSup_of_le hu2 (le_of_eq ?_)))
    rw [symPowMatrix_mul_mult_powerBlock α β hF hG hu2, submatrixLinear_inv_cancel β (by omega)]


theorem exists_GL_smul_zero_eq [DecidableEq K] (t : OnePoint K) :
    ∃ g : GL (Fin 2) K, g • ((0 : K) : OnePoint K) = t := by
  cases t with
  | infty =>
    refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero !![0, 1; 1, 0] (by simp [Matrix.det_fin_two]), ?_⟩
    rw [OnePoint.smul_some_eq_ite]
    simp [Matrix.GeneralLinearGroup.mkOfDetNeZero]
  | coe v =>
    refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, v; 0, 1] (by simp [Matrix.det_fin_two]), ?_⟩
    rw [OnePoint.smul_some_eq_ite]
    simp [Matrix.GeneralLinearGroup.mkOfDetNeZero]

theorem pairScore_empty {ι : Type} (a : ι → ℕ) (b l : ι → OnePoint K) (f g : K[X]) :
    pairScore a ∅ b l f g = -(2 * (pairDegree f g : ℤ)) := by
  simp [pairScore]

theorem pairScore_unit (a : Unit → ℕ) (b l : Unit → OnePoint K) (f g : K[X]) :
    pairScore a Finset.univ b l f g = localPairScore (a ()) (b ()) (l ()) f g - 2 * (pairDegree f g : ℤ) := by
  simp [pairScore]

theorem targetPolynomial_ne_zero {f g : K[X]} (h : IsCoprime f g) (hδ : 1 ≤ pairDegree f g) (l : OnePoint K) :
    targetPolynomial l f g ≠ 0 := by
  have key : ¬ (f.natDegree = 0 ∧ g.natDegree = 0) := by
    rintro ⟨h1, h2⟩
    simp [pairDegree, h1, h2] at hδ
  intro h0
  cases l with
  | infty =>
    have hf : f = 0 := h0
    subst hf
    exact key ⟨natDegree_zero, natDegree_eq_zero_of_isUnit (isCoprime_zero_left.1 h)⟩
  | coe v =>
    have hg : g = C v * f := sub_eq_zero.1 h0
    subst hg
    have h1 := natDegree_eq_zero_of_isUnit (isCoprime_self.1 h.of_mul_right_right)
    exact key ⟨h1, Nat.le_zero.1 ((natDegree_C_mul_le v f).trans h1.le)⟩

theorem vanishingOrder_eq_of_localScore_eq {f g f' g' : K[X]} {b l b' l' : OnePoint K} (h : targetPolynomial l f g ≠ 0)
    (h' : targetPolynomial l' f' g' ≠ 0)
    (hc : localPairScore (projectiveVanishingOrder b (pairDegree f g) (targetPolynomial l f g) + projectiveVanishingOrder b' (pairDegree f' g') (targetPolynomial l' f' g')) b l f g =
      localPairScore (projectiveVanishingOrder b (pairDegree f g) (targetPolynomial l f g) + projectiveVanishingOrder b' (pairDegree f' g') (targetPolynomial l' f' g')) b' l' f' g') :
    projectiveVanishingOrder b (pairDegree f g) (targetPolynomial l f g) = projectiveVanishingOrder b' (pairDegree f' g') (targetPolynomial l' f' g') := by
  simp only [localPairScore, h, h', ite_false] at hc
  rw [min_eq_right (by push_cast; omega), min_eq_right (by push_cast; omega)] at hc
  omega

end ZetaTheory.HomogenizedSubstitution
