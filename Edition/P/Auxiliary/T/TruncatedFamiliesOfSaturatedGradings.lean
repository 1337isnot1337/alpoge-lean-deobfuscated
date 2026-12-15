/- Reading edition
Defines truncated families of a saturated graded family, proves their dimension grows
linearly with the growth rate, and shows coordinate changes by invertible 2×2 matrices
preserve saturation and growth rate.
-/

module
public import P.Auxiliary.S.SaturatedFamilyGrowthAndDegreePart2
public import P.Auxiliary.P.PolynomialMultiplicationMatrixIdentities

@[expose] public section

open Polynomial Topology
open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory
namespace LocalModels
namespace Truncation
open SubmoduleModel.Sub FiniteRankModel
open Filter (Tendsto atTop)
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} (𝔟 : SaturatedFamily M)

theorem invariants_eq_of_values_eq {N : FiniteRankModel.{0} K} {𝔞 : SaturatedFamily N} {𝔟 : SaturatedFamily M} (h : ∀ e, size2 (𝔞.b e) = size2 (𝔟.b e)) :
    𝔞.growthRate = 𝔟.growthRate ∧ (𝔞.HasFiniteDegree ↔ 𝔟.HasFiniteDegree) ∧ 𝔞.degree4 = 𝔟.degree4 := by
  simp only [SaturatedFamily.HasFiniteDegree, SaturatedFamily.degree4, SaturatedFamily.growthRate, h, and_self]

theorem tendsto_value_shift_sub (q : ℕ) : Tendsto (fun e => size2 (𝔟.b (e + q)) - size2 (𝔟.b e)) atTop (𝓝 (q * 𝔟.growthRate)) := by
  have h := tendsto_finsetSum (Finset.range q) fun i _ => 𝔟.tendsto_dim_diff_growthRate.comp (Filter.tendsto_add_atTop_nat i)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
  exact h.congr fun e => Finset.sum_range_sub (fun i => size2 (𝔟.b (e + i))) q

def truncatedFamily (q : ℕ) : M.Sub (Fin q) := ⨆ e, (𝔟.b e).map (trunc K q e)
theorem monotone_truncated_images (q : ℕ) : Monotone fun e => (𝔟.b e).map (trunc K q e) := by
  intro e e' h
  have hp : (1 : K[X]).natDegree + e ≤ e' := by simpa using h
  calc (𝔟.b e).map (trunc K q e) = ((𝔟.b e).map (multMatrix 1 e e')).map (trunc K q e') := by
        rw [SubmoduleModel.Sub.map_map2, trunc_mul_mulMatrix hp, trunc_eq_mulMatrix_one]
    _ ≤ _ := SubmoduleModel.Sub.map_mono2 _ (map_mult_matrix_le (stable_of_isSaturated 𝔟.sat) fun j hj => by simp; omega)
theorem map_poly_le_truncatedFamily (p : K[X]) (e q : ℕ) : (𝔟.b e).map (multMatrix p e q) ≤ truncatedFamily 𝔟 q := by
  rw [← trunc_mul_mulMatrix (le_refl (p.natDegree + e)) q, ← SubmoduleModel.Sub.map_map2]
  exact (SubmoduleModel.Sub.map_mono2 _ (map_mult_matrix_le (stable_of_isSaturated 𝔟.sat) fun j hj => by omega)).trans
    (le_iSup (fun e => (𝔟.b e).map (trunc K q e)) _)

theorem val_truncatedFamily (q : ℕ) : size2 (truncatedFamily 𝔟 q) = q * 𝔟.growthRate := by
  have h := (CompleteValuedLattice.tendsto_val_iSup (monotone_truncated_images 𝔟 q)).comp (Filter.tendsto_add_atTop_nat q)
  refine tendsto_nhds_unique h ((tendsto_value_shift_sub 𝔟 q).congr fun e => ?_)
  rw [dim_eq_map_add_comap_of_exact (comap_X_pow_bot q e) (ker_trunc_eq_range_X_pow q e) (𝔟.b (e + q)),
    (ExactPolynomialComap.X_pow2 𝔟.sat q).comap_eq e _ rfl]
  exact add_sub_cancel_right _ _
theorem map_trunc_truncatedFamily {q q' : ℕ} (h : q ≤ q') : (truncatedFamily 𝔟 q').map (trunc K q q') = truncatedFamily 𝔟 q := by
  simp only [truncatedFamily, FiniteRankModel.map_iSup2, SubmoduleModel.Sub.map_map2, trunc_mul_trunc h]
theorem map_mul_X_pow_le_truncatedFamily (r : K[X]) {i q n : ℕ} (hn : n ≤ q + i) :
    (truncatedFamily 𝔟 q).map (multMatrix (r * X ^ i) q n) ≤ truncatedFamily 𝔟 n := by
  simp only [truncatedFamily, FiniteRankModel.map_iSup2, SubmoduleModel.Sub.map_map2, mulMatrix_mul_X_pow_mul_trunc r hn]
  exact iSup_le fun e => map_poly_le_truncatedFamily 𝔟 _ e n
theorem map_poly_truncatedFamily_le (r : K[X]) (q : ℕ) : (truncatedFamily 𝔟 q).map (multMatrix r q q) ≤ truncatedFamily 𝔟 q := by
  simpa using map_mul_X_pow_le_truncatedFamily 𝔟 r (i := 0) (q := q) (n := q) (by omega)

theorem comap_X_pow_truncatedFamily (q i : ℕ) : (truncatedFamily 𝔟 (q + i)).comap2 (multMatrix (X ^ i) q (q + i)) = truncatedFamily 𝔟 q := by
  have hle : truncatedFamily 𝔟 q ≤ (truncatedFamily 𝔟 (q + i)).comap2 (multMatrix (X ^ i) q (q + i)) :=
    SubmoduleModel.Sub.map_le_iff_le_comap2.1 (by simpa using map_mul_X_pow_le_truncatedFamily 𝔟 1 (i := i) (q := q) le_rfl)
  refine (eq_of_le_of_dim_le2 hle ?_).symm
  have h := dim_eq_map_add_comap_of_exact (comap_X_pow_bot i q) (ker_trunc_eq_range_X_pow i q) (truncatedFamily 𝔟 (q + i))
  rw [map_trunc_truncatedFamily 𝔟 (Nat.le_add_left i q)] at h
  push_cast [val_truncatedFamily] at h ⊢
  linarith

variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
include hg
theorem coordChange_inv (e : ℕ) : (symPowMatrix g e)⁻¹ = symPowMatrix g⁻¹ e :=
  Matrix.inv_eq_left_inv <| by
    rw [← symPowMatrix_mul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hg), symPowMatrix_one]
theorem comap_coordChange_eq_map_inv {e : ℕ} (A : M.Sub (Fin e)) : A.comap2 (symPowMatrix g e) = A.map (symPowMatrix g⁻¹ e) := by
  rw [comap_eq_map_inv_of_det_ne_zero (det_symPowMatrix_ne_zero hg e), coordChange_inv hg]
theorem isSaturated_comap_coordChange : StructuralData.IsSaturated2 fun e => (𝔟.b e).comap2 (symPowMatrix g e) := by
  simp only [comap_coordChange_eq_map_inv hg]
  exact 𝔟.sat.changeCoordinates (Matrix.GeneralLinearGroup.mkOfDetNeZero g⁻¹ (by simpa using hg))

def chart2 : SaturatedFamily M := ⟨_, isSaturated_comap_coordChange 𝔟 hg⟩
theorem jet_eq_truncatedFamily_split (q : ℕ) : 𝔟.jets g q = truncatedFamily (chart2 𝔟 hg) q := rfl
private theorem dim_chart_eq_dim (e : ℕ) : size2 ((chart2 𝔟 hg).b e) = size2 (𝔟.b e) := by
  rw [show (chart2 𝔟 hg).b e = _ from comap_coordChange_eq_map_inv hg (𝔟.b e)]
  exact dim_map_of_comap_bot (comap_bot_of_det_ne_zero (det_symPowMatrix_ne_zero (by simpa using hg) e)) _
theorem rank_split : (chart2 𝔟 hg).growthRate = 𝔟.growthRate := (invariants_eq_of_values_eq (dim_chart_eq_dim 𝔟 hg)).1
theorem val_jet (q : ℕ) : size2 (𝔟.jets g q) = q * 𝔟.growthRate := by
  rw [jet_eq_truncatedFamily_split 𝔟 hg, val_truncatedFamily, rank_split]
theorem map_jet_eq_comap_map_trunc (q : ℕ) {e : ℕ} (A : M.Sub (Fin e)) :
    A.map (truncInvSymPow g q e) = (A.comap2 (symPowMatrix g e)).map (trunc K q e) := by
  rw [comap_coordChange_eq_map_inv hg, SubmoduleModel.Sub.map_map2, ← coordChange_inv hg]
  rfl
omit hg in
private theorem evalRow_smul_kernelVector_mul_symPow (c : K) (e : ℕ) :
    evalRow (c • kernelVector g) e * symPowMatrix g e = (c * g.det) ^ (e - 1) • (coord2 K 1 0 * trunc K 1 e) := by
  rw [evalRow_mul_symPowMatrix]
  ext _ i
  rcases i with ⟨_ | i, hi⟩ <;> simp [evalRow, coord2, trunc, Matrix.mul_apply, kernelVector, Matrix.det_fin_two]
  · ring
  · left
    ring
omit hg in
theorem eval_mul_coordChange (e : ℕ) : evalRow (kernelVector g) e * symPowMatrix g e = g.det ^ (e - 1) • (coord2 K 1 0 * trunc K 1 e) := by
  simpa using evalRow_smul_kernelVector_mul_symPow (g := g) 1 e
theorem map_first_coord_jet_eq_eval : (𝔟.jets g 1).map (coord2 K 1 0) = 𝔟.eval2 (kernelVector g) := by
  rw [← 𝔟.eval_smul_of_ne_zero _ (inv_ne_zero hg)]
  simp only [SaturatedFamily.jets, SaturatedFamily.eval2, FiniteRankModel.map_iSup2, SubmoduleModel.Sub.map_map2, comap_coordChange_eq_map_inv hg]
  refine iSup_congr fun e => congrArg (fun t => (𝔟.b e).map t) ?_
  have h := evalRow_smul_kernelVector_mul_symPow (g := g) g.det⁻¹ e
  rw [inv_mul_cancel₀ hg, one_pow, one_smul] at h
  rw [← coordChange_inv hg, ← Matrix.mul_assoc, ← h,
    Matrix.mul_nonsing_inv_cancel_right _ _ (isUnit_iff_ne_zero.2 (det_symPowMatrix_ne_zero hg e))]
omit hg in
theorem map_const_product_le {m n : ℕ} (t : Matrix (Fin m) (Fin n) K) (S : M.Sub Unit) :
    (productSub fun _ => S).map t ≤ productSub fun _ => S := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := SubmoduleModel.Sub.mem_map2.1 hy
  refine (mem_sigmaTensor_iff _ _).2 fun j => ?_
  convert Submodule.sum_mem (t := .univ) _ fun i _ =>
    Submodule.smul_mem _ (t j i) ((mem_sigmaTensor_iff _ _).1 hx i) using 1
  ext
  simp [arithmeticAction_apply]
theorem jet_const (S : M.Sub Unit) (q : ℕ) : (SaturatedFamily.const S).jets g q = productSub fun _ => S := by
  have hle : (SaturatedFamily.const S).jets g q ≤ productSub fun _ => S := iSup_le fun e =>
    (SubmoduleModel.Sub.map_mono2 _ (by rw [comap_coordChange_eq_map_inv hg]; exact map_const_product_le _ _)).trans (map_const_product_le _ _)
  refine eq_of_le_of_dim_le2 hle ?_
  simp [val_jet _ hg, rank_sigmaTensor, SaturatedFamily.growthRate_const]

end Truncation
end LocalModels
end AuxiliaryTheory
