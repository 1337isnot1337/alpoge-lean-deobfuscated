/- Reading edition
Proves the canonical wedge form is multilinear over base field coefficients, expanding
linear combinations into sums over index functions with product coefficients.
-/

module
public import P.AbelianHeights.T.ThetaWronskianRelationStatements

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

private lemma D_linear_combination (L' : Type) {K' : Type} [Field L'] [Field K']
    [Algebra L' K'] {ι : Type} [Fintype ι] (b : ι → L') (r : ι → K') :
    KaehlerDifferential.D L' K' (∑ c, algebraMap L' K' (b c) * r c) =
      ∑ c, algebraMap L' K' (b c) • KaehlerDifferential.D L' K' (r c) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero]

private lemma iMulti_sum_expand {K' Ω : Type} [Field K'] [AddCommGroup Ω] [Module K' Ω]
    {g : ℕ} {ι : Type} [Fintype ι] (s : Fin g → ι → K') (w : ι → Ω) :
    exteriorPower.ιMulti K' g (fun j => ∑ c, s j c • w c) =
      ∑ e : Fin g → ι, (∏ j, s j (e j)) • exteriorPower.ιMulti K' g (fun j => w (e j)) := by
  classical
  refine ((exteriorPower.ιMulti K' g).toMultilinearMap.map_sum
    (fun j c => s j c • w c)).trans (Finset.sum_congr rfl fun e _ => ?_)
  exact (exteriorPower.ιMulti K' g).map_smul_univ (fun j => s j (e j)) (fun j => w (e j))

theorem wedge_form_linear_expand : wedgeMultilinearExpansion := by
  intro g L' K' _ _ _ ι _ a r
  classical
  unfold wedgeOfFunctions
  simp only [Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [D_linear_combination, iMulti_sum_expand]
  rw [← (Fin.insertNthEquiv (fun _ => ι) k).sum_comp, Fintype.sum_prod_type]
  simp only [Fin.insertNthEquiv_apply, Fin.insertNth_apply_same,
    Fin.insertNth_apply_succAbove]
  rw [Finset.mul_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Fin.prod_univ_succAbove _ k]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, smul_smul]
  congr 1
  ring

end ArithmeticCore.AbelianHeights2
