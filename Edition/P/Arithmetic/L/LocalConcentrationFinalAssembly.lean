/- Reading edition
Assembles a long chain of imported hypotheses, including smoothness of hypersurfaces and
rational phase data, into the final local concentration statement by introducing every
parameter and combining the supplied estimates.
-/

import P.Arithmetic.R.ResidueReductionCalculus

namespace ArithmeticCore.ValuedFunctionFields.Conjugation

open scoped Classical NNReal

theorem local_concentration_of_inputs : TraceReductionStep := by
  intro cl hFiniteOrder co lo hGather rc hGatherAt reduceQuotientByDerivPow L Ω F _ _ _ _ _ _ t ht hg X b S M hM d a D N hI hf n hn e r q τ hq hon he ⟨m, hm, hτ⟩
  have hGatherSpec := fun i => (hGatherAt L Ω F t ht hg X b S M hM d a i hI.log hf hI.lift (hI.size i)).2 n
  have hWeightLeOne : ∀ j i, M.differentialNorm X n i (q j) ≤ 1 := fun j => (norm_le_iff_component_norms_le hM hFiniteOrder ht hg hn (hq j) 1).1 ((orthonormal_unit_norm_and_coeff_le hon).1 j).le
  have hLocalCrit : ∀ x ∈ D, ∀ h, (∀ i, M.differentialNorm X n i h ≤ 1) → (∀ y ∉ D, y.OrderAtLeast3 (-(n * X.K y)) h) → ∀ j,
      LocalCondition2 b.1 (differentialCoeff X n (centeredParameter2 M x) x j (weightedLieDerivative X n a h))
        (reducedPolarCoeff S n (reducedParameter M) (M.sp x) j (reducedLieAction S n (reducedVectorCoeff M a) (M.reduceQuotientByDerivPow X n h))) := fun x hx h hWeightBound hr j => by
    rw [← show M.reduceQuotientByDerivPow X n (weightedLieDerivative X n a h) = _ from funext fun i => (hGatherSpec i h (hWeightBound i)).2]
    refine (rc L Ω F t ht hg X b S M hM x (hI.marks.2.1 x hx)).2.2.2.2.2 n _ (hGatherSpec _ h (hWeightBound _)).1 (fun y hy e => ?_) j
    have hyNotMem4 : y ∉ D := fun hyNotMem4 => hy (hI.marks.1 hyNotMem4 hx e)
    exact (((lo Ω F X d a hI.lift).2 y _ (y.order_uniformizer cl.valNeZero)).2.1 (hI.finite_poles2.2 y hyNotMem4) h).2 n (hr y hyNotMem4)
  have hTwistedBound := fun x hx j => hLocalCrit x hx (q j) (hWeightLeOne j) fun y _ => by simpa using (mem_graded_piece_iff_order_bounds cl).1 (hq j) y
  have tail := fun j i => normalizedVal_sum_reduce hM (n := n) (i := i) D fun x hx => normalizedVal_sum_reduce hM (Finset.range N) fun l _ =>
    normalizedVal_smul_reduce hM (hTwistedBound x hx j (negativeSucc l)) ((he x hx).2 l i)
  have hLocalCond : ∀ j j', ∃ l : L, LocalCondition2 b.1 (m j j') l := fun j j' => by
    refine ((hGather L Ω F t ht hg X b S M hM).1 _).1 (((orthonormal_unit_norm_and_coeff_le hon).2 (m j) j').trans ?_)
    rw [norm_le_iff_component_norms_le hM hFiniteOrder ht hg hn (Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (hq l)),
      ← sub_eq_iff_eq_add.2 (hm j)]
    exact fun i => (normalizedVal_sub_reduce hM (hGatherSpec i _ (hWeightLeOne j i)).1 (tail j i).1).1
  choose m' hm' using hLocalCond
  refine ⟨_, ?_, Matrix.of m', fun j => funext fun i => ?_, rfl⟩
  · rw [hτ]
    refine (reduces_to_sum _ fun j _ => hm' j j).add (reduces_to_sum _ fun x hx => reduces_to_sum _ fun j _ =>
      (hLocalCrit x hx _ ((he x hx).2 j) (fun y hy => ?_) _).sub2
        (((reduceQuotientByDerivPow L Ω F t ht hg X b S M hM d a D N hI hf).2.1 x hx).mul (reduces_to_intCast _)))
    have hyNeX : y ≠ x := fun h => hy (h ▸ hx)
    simpa [Finsupp.single_eq_of_ne hyNeX] using (mem_graded_piece_iff_order_bounds cl).1 ((he x hx).1 j).1 y
  · have hd := normalizedVal_sum_reduce hM (n := n) (i := i) Finset.univ fun l _ => normalizedVal_smul_reduce hM (hm' j l) (hWeightLeOne l i)
    have := (normalizedVal_add_reduce hM hd.1 (tail j i).1).2
    rw [hd.2, (tail j i).2, ← hm j, (hGatherSpec i _ (hWeightLeOne j i)).2] at this
    simpa [Finset.sum_apply] using this

end ArithmeticCore.ValuedFunctionFields.Conjugation
