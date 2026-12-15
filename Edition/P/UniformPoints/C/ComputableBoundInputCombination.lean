/- Reading edition
Combines two computable bound witnesses with a computable enlargement of the input
parameter to derive the required joint bound statement.
-/

import P.UniformPoints.C.ComputableGeneralTypeParameterBounds
set_option autoImplicit false

noncomputable section
namespace UniformPoints2.UniformBoundReduction
open IntermediateField GT Set MvPolynomial
theorem uniform_bound_reduction2 (bounded_field_representations : UniformPoints2.largeWeightRatiosGenerate) : UniformPoints2.tailControlledFromUniform := by
  rintro le ⟨G, cG, hG⟩ ⟨G', hGPrimeCond, hG'⟩
  obtain ⟨c, cc, lc, hc⟩ := exists_computable_recursiveStep_bound le
  obtain ⟨m, cm, hm⟩ := le
  refine ⟨⟨_, computable_mul_sq cm, fun n w hw k K _ _ _ _ z D hDCond gt tb du => ?_⟩, ⟨_, cG.comp cc, fun k L _ _ _ _ _ σ N X ξ l congr3 ge top => ?_⟩,
    ⟨_, hGPrimeCond.comp cc, fun k L _ _ _ _ _ σ N X ξ l congr3 ge top W _ _ gt => card_le_of_nonempty_imp fun j => ?_⟩⟩
  · have g := bounded_field_representations k K gt.1 (Fin n) z D ⟨gt.1, tb, fun a b => (congrFun (congrFun du a) b).trans Matrix.one_apply⟩ hDCond (m n) (hm n).1
      ((hm n).2 k K hDCond (tb.cardinalMk_eq_trdeg.symm.trans (Cardinal.mk_fin n)).le gt) w (by rwa [Fintype.card_fin])
    refine top_unique ((Eq.ge g).trans (adjoin.mono _ _ _ ?_))
    rintro _ ⟨a, p, b, q, rfl⟩
    exact ⟨a, b, UniformPoints2.BoundedFieldRepresentations.regular_of_tagged_index_one (UniformBounds2.mem_weightedDerivationSpace_iff.1 p), UniformPoints2.BoundedFieldRepresentations.regular_of_tagged_index_one (UniformBounds2.mem_weightedDerivationSpace_iff.1 q), rfl⟩
  · exact (encard_le_encard fun W gt => hc σ N l ξ W.val (fun _ => top.ge mem_top) gt).trans (hG k L (c σ) N X ξ (l.trans (lc σ)) (cutOutInWeight_mono (lc σ) congr3) ge top)
  · exact hG' k L (c σ) N X ξ (l.trans (lc σ)) (cutOutInWeight_mono (lc σ) congr3) ge top W (hc σ N l ξ j (fun _ => top.ge mem_top) gt)
end UniformPoints2.UniformBoundReduction
