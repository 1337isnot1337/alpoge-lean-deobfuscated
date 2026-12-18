/- Reading edition
For compatible data over an infinite field, convolution maps products of section spaces,
shift spans and saturated families into those of the combined data. At each nonzero point a
step inequality and equality of first moments identify the resulting fiber with the box sum.
-/

module

public import P.Auxiliary.S.SupportFiltrationScores
public import P.Auxiliary.T.TensorProductsOfGeneratedSubmodules
public import P.Auxiliary.P.PolynomialProductConvolutionMatrices
import P.Auxiliary.S.SymmetricPowerPolynomialAction
import P.Auxiliary.F.FiniteInfimaAndDimensionPreservation
import P.Auxiliary.F.FiltrationBoxSumAndFirstMoments

@[expose] public section

open Polynomial hiding map_map
open scoped BigOperators Kronecker
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
namespace LocalModels
namespace SupportProducts
open SubmoduleModel.Sub FiniteRankModel
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} {k : ℕ} {𝒰 𝒰' : Set (M.Sub Unit)}

theorem map_product_le_of_inf_le {U U' targetSteps : ℕ → M.Sub Unit} (hU : ∀ i j, U i ⊓ U' j ≤ targetSteps (i + j)) (e e' n : ℕ) :
    ((productSub fun i : Fin e => U i).submoduleProduct (productSub fun j : Fin e' => U' j)).map (convolveMatrix K e e' n) ≤
      productSub fun r : Fin n => targetSteps r := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨col, row⟩ := mem_submoduleProduct_iff.1 hx
  refine (mem_productSub_iff _ _).2 fun r => ?_
  have sum : (fun _ : Unit => matrixAction M.W (convolveMatrix K e e' n) x r) = ∑ q, convolveMatrix K e e' n r q • fun _ : Unit => x q := by
    funext u
    simp [matrixAction_apply]
  rw [sum]
  refine Submodule.sum_mem _ fun q _ => ?_
  rw [convolveMatrix]
  split_ifs with hr
  · rw [one_smul, hr]
    exact hU _ _ ⟨(mem_productSub_iff _ _).1 (col q.2) q.1, (mem_productSub_iff _ _).1 (row q.1) q.2⟩
  · rw [zero_smul]
    exact Submodule.zero_mem _

theorem word_of_coordinate_words {J : Type} [Fintype J] {A : J → M.Sub Unit} (hA : ∀ j, SubmoduleModel.Generated 𝒰 Unit (A j)) :
    SubmoduleModel.Generated 𝒰 J (productSub A) := by
  rw [productSub, ← Finset.inf_univ_eq_iInf]
  exact SubmoduleModel.Generated.finset_inf _ fun j _ => (hA j).comap _

theorem productPolynomial_degree_add_lt (D : Data2 M k) (n : ℕ) : D.denominatorPolynomial.natDegree + n < n + 2 * D.totalRadius + 1 := by
  have deg : D.denominatorPolynomial.natDegree ≤ ∑ v, 2 * D.R v :=
    (natDegree_prod_le _ _).trans (Finset.sum_le_sum fun v _ => PolynomialAction2.natDegree_linear_form_pow_le _ _ _)
  rw [← Finset.mul_sum, ← Data2.totalRadius] at deg
  omega

theorem saturatedFamily_eq_comap_mul (D : Data2 M k) {d n m N : ℕ} (hm : m = min d (2 * D.totalRadius)) (hN : N = n + 2 * D.totalRadius) :
    D.saturatedFamilyAt (d + 1) (n + 1) = (D.shiftSpan (m + 1) (N + 1)).comap2 (multMatrix D.denominatorPolynomial (n + 1) (N + 1)) := by
  rw [hm, hN, Data2.saturatedFamilyAt, Nat.add_min_add_right, add_right_comm n 1]

structure ProductCompatibility (𝒰 𝒰' : Set (M.Sub Unit)) (D D' D'' : Data2 M k) : Prop where
  prod : TensorDimMultiplicative2 𝒰 𝒰'
  word : ∀ v a, SubmoduleModel.Generated 𝒰 Unit ((D.z v).step a)
  stepCondition : ∀ v a, SubmoduleModel.Generated 𝒰' Unit ((D'.z v).step a)
  g' : D'.g = D.g
  g'' : D''.g = D.g
  z : ∀ v, D''.z v = D.z v ⊞₂ D'.z v
  R : ∀ v, D''.R v = D.R v + D'.R v

namespace ProductCompatibility
variable {D D' D'' : Data2 M k} (h : ProductCompatibility 𝒰 𝒰' D D' D'')
include h

theorem totalRadius : D''.totalRadius = D.totalRadius + D'.totalRadius := by simp only [Data2.totalRadius, h.R, Finset.sum_add_distrib]

theorem denominatorPolynomial : D''.denominatorPolynomial = D.denominatorPolynomial * D'.denominatorPolynomial := by
  simp only [Data2.denominatorPolynomial, h.R, h.g', h.g'', mul_add, pow_add, Finset.prod_mul_distrib]

theorem sectionSpace (d d' : ℕ) : ((D.sectionSpace (d + 1)).submoduleProduct (D'.sectionSpace (d' + 1))).map (convolveMatrix K (d + 1) (d' + 1) (d + d' + 1)) ≤
    D''.sectionSpace (d + d' + 1) := by
  refine le_iInf (α := M.Sub _) fun v => ?_
  refine (map_mono2 _ (tensor_mono (iInf_le (α := M.Sub _) _ v) (iInf_le (α := M.Sub _) _ v))).trans ?_
  rw [← h.prod.map_kronecker (word_of_coordinate_words fun _ => h.word v _) (word_of_coordinate_words fun _ => h.stepCondition v _), map_map2, h.g', h.g'',
    convolveMatrix_symPow_intertwine, ← map_map2]
  refine map_mono2 _ (map_product_le_of_inf_le (U := fun i => (D.z v).step (D.R v - i))
    (U' := fun j => (D'.z v).step (D'.R v - j)) (targetSteps := fun r => (D''.z v).step (D''.R v - r)) (fun i j => ?_) ..)
  rw [h.z, h.R]
  exact (Filtration2.inf_step_le_box_step_add ..).trans_eq (congrArg _ (by push_cast; ring))

variable [Infinite K]

theorem shiftSpan {d d' n n' : ℕ} (hn : d ≤ n) (hn' : d' ≤ n') :
    ((D.shiftSpan (d + 1) (n + 1)).submoduleProduct (D'.shiftSpan (d' + 1) (n' + 1))).map (convolveMatrix K (n + 1) (n' + 1) (n + n' + 1)) ≤
      D''.shiftSpan (d + d' + 1) (n + n' + 1) := by
  have word := (D.word_saturatedFamily_and_sections h.word 0 (d + 1)).2
  have stepCondition := (D'.word_saturatedFamily_and_sections h.stepCondition 0 (d' + 1)).2
  refine map_le_iff_le_comap2.2 (h.prod.iSup_tensor_iSup_le (fun _ => word.map _) (fun _ => stepCondition.map _) fun i j => ?_)
  rw [← map_le_iff_le_comap2, ← h.prod.map_kronecker word stepCondition, map_map2,
    convolveMatrix_mul_multMatrix_kronecker (by rw [natDegree_X_pow]; omega) (by rw [natDegree_X_pow]; omega), ← map_map2, ← pow_add]
  exact (map_mono2 _ (h.sectionSpace d d')).trans (le_iSup_of_le (α := M.Sub _) ⟨i + j, by omega⟩ le_rfl)

theorem saturatedFamilyAt (d d' n n' : ℕ) :
    ((D.saturatedFamilyAt (d + 1) (n + 1)).submoduleProduct (D'.saturatedFamilyAt (d' + 1) (n' + 1))).map (convolveMatrix K (n + 1) (n' + 1) (n + n' + 1)) ≤
      D''.saturatedFamilyAt (d + d' + 1) (n + n' + 1) := by
  have totalRadius := h.totalRadius
  have le : min d (2 * D.totalRadius) + min d' (2 * D'.totalRadius) + 1 ≤ d + d' + 1 := by omega
  refine le_trans ?_ (D''.saturatedFamily_monotone le _)
  rw [saturatedFamily_eq_comap_mul D rfl rfl, saturatedFamily_eq_comap_mul D' rfl rfl,
    saturatedFamily_eq_comap_mul D'' (m := min d (2 * D.totalRadius) + min d' (2 * D'.totalRadius)) (N := n + 2 * D.totalRadius + (n' + 2 * D'.totalRadius)) (by omega)
      (by omega), map_le_iff_le_comap2, comap_comap2, h.denominatorPolynomial, ← convolveMatrix_mul_multMatrix_kronecker (productPolynomial_degree_add_lt D n) (productPolynomial_degree_add_lt D' n'), ← comap_comap2]
  exact (tensor_comap_le_comap_kronecker ..).trans (comap_mono2 _ (map_le_iff_le_comap2.1 (h.shiftSpan (by omega) (by omega))))

theorem eval2 {p : K × K} (hp : p ≠ 0) (d d' : ℕ) :
    (D.generatedFamily (d + 1)).eval2 p ⊓ (D'.generatedFamily (d' + 1)).eval2 p ≤ (D''.generatedFamily (d + d' + 1)).eval2 p := by
  rw [D.eval_generatedFamily_eq_diagonal _ hp, D'.eval_generatedFamily_eq_diagonal _ hp, D''.eval_generatedFamily_eq_diagonal _ hp]
  refine le_trans ?_ (map_mono2 _ (h.saturatedFamilyAt d d' d d'))
  rw [map_map2, evalRow_mul_convolveMatrix, ← map_map2,
    h.prod.map_kronecker (D.word_saturatedFamily_and_sections h.word _ _).1 (D'.word_saturatedFamily_and_sections h.stepCondition _ _).1]
  exact fun y hy => mem_map_reindex.2 ⟨fun _ => y (), mem_submoduleProduct_iff.2 ⟨fun _ => hy.1, fun _ => hy.2⟩, rfl⟩

theorem inf_eval_step_le_eval_step_add {p : K × K} (hp : p ≠ 0) (a b : ℝ) :
    (D.supportFiltration.eval2 p).step a ⊓ (D'.supportFiltration.eval2 p).step b ≤ (D''.supportFiltration.eval2 p).step (a + b) := by
  have bot : ∀ E : Data2 M k, (E.generatedFamily 0).eval2 p = ⊥ := fun E => by rw [E.eval_generatedFamily_eq_diagonal _ hp, E.saturatedFamily_zero_eq_bot, SubmoduleModel.Sub.map_bot2]
  simp only [Data2.supportFiltration_eval_step]
  rcases ha : D.stepIndex a with _ | d
  · exact inf_le_left.trans ((bot D).trans_le bot_le)
  rcases hb : D'.stepIndex b with _ | d'
  · exact inf_le_right.trans ((bot D').trans_le bot_le)
  refine (h.eval2 hp d d').trans (SaturatedFamily.eval_mono (D''.saturatedFamily_monotone ?_) p)
  have ceil := Int.ceil_add_le a b
  have totalRadius := h.totalRadius
  simp only [Data2.stepIndex] at ha hb ⊢
  omega

theorem add {p : K × K} (hp : p ≠ 0) : D''.supportFiltration.eval2 p = D.supportFiltration.eval2 p ⊞₂ D'.supportFiltration.eval2 p :=
  (Filtration2.box_eq_of_step_and_firstMoment_le (h.inf_eval_step_le_eval_step_add hp) (by
    simp only [Data2.supportFiltration_degree_eq_sum _ hp, h.z, Filtration2.firstMoment_box, Finset.sum_add_distrib, le_refl])).symm
end ProductCompatibility

end SupportProducts
end LocalModels
end AuxiliaryTheory
