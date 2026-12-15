/- Reading edition
Proves algebraic structure properties for good plane curve charts over a subring,
including kernel generation by the defining polynomial, nonvanishing partial derivative,
polynomial representation of generated elements, and base-change tensor isomorphisms.
-/

import P.Arithmetic.H.HypothesisBundleChainFirstHalf
import P.Arithmetic.C.ChartMonomialBasisAndLocalization

noncomputable section
namespace ArithmeticCore.Pipeline
open Polynomial IntermediateField Module ChartMonomialBasis
open scoped Polynomial.Bivariate

theorem good_chart_algebraic_properties (_h : HypTensorCone) : PlaneModelStructure := by
  unfold PlaneModelStructure ForallCurveFields
  intro K L _ _ _ _ _ _ m Q R c hc
  have hG : c.G ∈ T R := mem_t_iff_coeff_coeff_mem.2 fun i j => (hc.coeff i j).1
  have hh : c.h ∈ T R := mem_t_iff_coeff_coeff_mem.2 fun i j => (hc.coeff i j).2
  have n0 : c.G.natDegree ≠ 0 := by rw [hc.degree]; exact (finrank_pos_of_model c hc.monic hc.degree hc.root).ne'
  have hst : ({c.φ, c.z} : Set L) ⊆ {c.φ, c.z, (c.val c.h)⁻¹} :=
    Set.insert_subset_insert (Set.singleton_subset_iff.2 (Set.mem_insert _ _))
  have ht : ({c.φ, c.z, (c.val c.h)⁻¹} : Set L) ⊆ insert (c.val c.h)⁻¹ {c.φ, c.z} := by
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
    tauto
  have hinv : (c.val c.h)⁻¹ ∈ ({c.φ, c.z, (c.val c.h)⁻¹} : Set L) := by simp
  refine ⟨val_eq_zero_iff_dvd c hc.tr hc.monic hc.degree hc.root hc.top,
    eval_derivative_ne_zero2 c hc.tr hc.monic hc.degree hc.root hc.top, fun y => ⟨fun hy => ?_, ?_⟩,
    fun y => mem_gen_insert_inv_iff hst (val_mem_gen_of_mem_t c hh) hc.ne hinv ht y, ?_⟩
  · obtain ⟨p, hp, rfl⟩ := exists_polynomial_val_eq_of_mem_gen c hy
    obtain ⟨r, hr, hd, e⟩ := reduce c hc.monic hc.root hG hp
    exact ⟨r, hd, mem_t_iff_coeff_coeff_mem.1 hr, e⟩
  · rintro ⟨p, -, hp, rfl⟩
    exact val_mem_gen_of_mem_t c (mem_t_iff_coeff_coeff_mem.2 hp)
  · intro R' _ _ hR
    apply tensor_equiv_of_injective R R' hR
    have hA : IsTensorEvalInjective R R' hR {c.φ, c.z} := injective_of_independent_span R R' hR _ (mono c) (fun p => mono_mem_gen c p)
      (fun y hy => exists_mono_linear_combination c hc.monic hc.root hG n0 hy) (linear_independent_mono c hc.tr hc.monic hc.degree hc.root hc.top)
    exact injective_of_localization R R' hR (gen_mono le_rfl hst) hA (val_mem_gen_of_mem_t c hh) hc.ne (mem_gen_of_mem hinv)
      (fun y hy => (mem_gen_insert_inv_iff hst (val_mem_gen_of_mem_t c hh) hc.ne hinv ht y).1 hy)

end ArithmeticCore.Pipeline
