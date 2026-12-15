/- Reading edition
Combines the transport entropy package with smooth hypersurface primality and an auxiliary
input to deduce a further downstream estimate, controlling selected coordinates through
progression and rational phase finite order facts.
-/

import P.Arithmetic.D.DivisorPushforwardToNodalComponents
import P.Arithmetic.R.ResidueReductionCalculus

namespace ArithmeticCore.ValuedFunctionFields.Conjugation

open scoped Classical NNReal

theorem transport_entropy_hypersurface_bound : BasisReductionStep := by
  intro hZeroAdd hRationalPhase hProgression L Ω F _ _ _ _ _ _ t ht hg X b S M hM hB n hn r q hq hon
  have hqMem : ∀ j, q j ∈ X.R n 0 := fun j => hq ▸ Submodule.subset_span ⟨j, rfl⟩
  have hCoordLeOne : ∀ j i, M.differentialNorm X n i (q j) ≤ 1 := fun j =>
    (norm_le_iff_component_norms_le hM hRationalPhase ht hg (by omega) (hqMem j) 1).1 ((orthonormal_unit_norm_and_coeff_le hon).1 j).le
  have comb : ∀ (c : Fin r → Ω) (l : Fin r → L), (∀ j, LocalCondition2 b.1 (c j) (l j)) → ∀ i, _ := fun c l h i =>
    normalizedVal_sum_reduce hM (n := n) (i := i) Finset.univ fun j _ => normalizedVal_smul_reduce hM (h j) (hCoordLeOne j i)
  refine ⟨Fintype.linearIndependent_iff.2 fun l hl j => ?_, le_antisymm (Submodule.span_le.2 ?_) fun y hy => ?_⟩
  · refine (approx_self (b := b) (l j)).unique2 ?_
    rw [LocalCondition2, map_zero, sub_zero]
    refine ((orthonormal_unit_norm_and_coeff_le hon).2 (fun j => algebraMap L Ω (l j)) j).trans_lt ?_
    rw [(hRationalPhase L Ω F t ht hg X b S M hM).2.2.2.1 n (by omega) _
      (Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (hqMem l)), Finset.sup_lt_iff (by simp)]
    intro i _
    obtain ⟨h1, h2⟩ := comb _ l (fun j => approx_self _) i
    exact (hM.regularMem i _ h1).1 (h2.trans (by simpa [Finset.sum_apply] using congrFun hl i))
  · rintro _ ⟨j, rfl⟩
    simpa [push_zero] using ((hRationalPhase L Ω F t ht hg X b S M hM).2.2.2.2 n 0 (by simp)).1 _ (hqMem j) (hCoordLeOne j)
  · obtain ⟨s, hs, h1, rfl⟩ := hZeroAdd.map_inl3 L Ω F t ht hg X b S M hM hB n hn y hy
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 (hq.ge hs)
    choose l hl using fun j => ((hProgression L Ω F t ht hg X b S M hM).1 _).1 (((orthonormal_unit_norm_and_coeff_le hon).2 c j).trans h1)
    exact (Submodule.mem_span_range_iff_exists_fun L).2 ⟨l, funext fun i => by
      simpa [Finset.sum_apply] using (comb c l hl i).2.symm⟩

end ArithmeticCore.ValuedFunctionFields.Conjugation
