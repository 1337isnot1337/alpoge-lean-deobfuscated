/- Reading edition
Bounds plane points lying in a box by combining coefficient bounds, interpolation of
integer fibres and a specification hypothesis at a chosen point.
-/

import P.Arithmetic.F.FiniteSumAndChartLemmas
import P.Arithmetic.N.NodalVanishingPredicateAlgebra
import P.Arithmetic.F.FrameDerivationAtUniformizer
import P.Arithmetic.U.UpperTailOrderAtPlaces

namespace ArithmeticCore.ValuedFunctionFields.GluingAndGenusBound

open Module Polynomial IntermediateField
open scoped NNReal Classical

theorem plane_points_in_box : AuxiliaryConclusionReduction := by
  intro hC hK hCBound hF hS hSAux hSExtra L Ω F _ _ _ _ _ _ b S V hb hV f β hf hβ a ha h1
  have ch := hCBound L Ω F b S V hb hV f hf
  have := hb.infinite_base
  have hValBounds := fun i => (hV.val_eq_one_iff_reduce_ne_zero (h1 i).le).1 (h1 i)
  have a0 : a ≠ 0 := fun h => by simpa [h] using h1 β.1
  have fin : {γ : S.ComponentPlace | V.IsRegular3 f γ ∧ V.ev γ a = 0}.Finite := by
    refine (Set.finite_iUnion fun i => (hC.finiteSupport2 L (S.K i) _ (hValBounds i)).image (Sigma.mk i)).subset ?_
    rintro ⟨i, P⟩ ⟨h2, h3⟩
    exact Set.mem_iUnion.2 ⟨i, P, fun h => (P.val_ne_zero_iff2 hC (hValBounds i) (ch.reg a ha _ h2)).2 h h3, rfl⟩
  obtain ⟨g, hg, sep⟩ := hS L Ω F b S V hb hV f (insert β fin.toFinset) hf fun γ hγ => by
    rcases Finset.mem_insert.1 hγ with rfl | hγ
    exacts [hβ, (fin.mem_toFinset.1 hγ).1]
  obtain ⟨n, hn⟩ := hSExtra L Ω F b S V hb hV f hf g hg
  obtain ⟨ν, hν⟩ := Infinite.exists_notMem_finset
    (fin.toFinset.image fun γ => (V.ev γ (f ^ n) - V.ev β (f ^ n)) / (V.ev β g - V.ev γ g))
  obtain ⟨hf', p1, p2⟩ := hn ν
  obtain ⟨R, hR⟩ := ch.ring
  have cm := ch.const _ (hb.algebra_map_le_one ν)
  have m1 : f ^ n ∈ V.A Ω f := hR.le (R.pow_mem (hR.ge ch.self) n)
  have hConstMul : mapConstant Ω ν * g ∈ V.A Ω f := hR.le (R.mul_mem (hR.ge cm) (hR.ge hg))
  have hEvalUnique : ∀ γ, V.IsRegular3 f γ → V.ev γ a = 0 → V.ev γ (f ^ n + mapConstant Ω ν * g) = V.ev β (f ^ n + mapConstant Ω ν * g) →
      V.Auxiliary3 Ω f β γ := fun γ h2 h3 h4 => by
    have hγ := fin.mem_toFinset.2 ⟨h2, h3⟩
    refine sep β (Finset.mem_insert_self _ _) γ (Finset.mem_insert_of_mem hγ) (by_contra fun h5 => hν ?_)
    rw [ch.evalAdd2 _ h2 _ m1 _ hConstMul, ch.evalAdd2 _ hβ _ m1 _ hConstMul, ch.eventually_map_mul_on_finsets _ h2 _ cm _ hg, ch.eventually_map_mul_on_finsets _ hβ _ cm _ hg,
      ch.evalConst γ _ ν (by simp), ch.evalConst β _ ν (by simp)] at h4
    exact Finset.mem_image.2 ⟨γ, hγ, by rw [div_eq_iff (sub_ne_zero.2 h5)]; linear_combination h4⟩
  have hSumMem : f ^ n + mapConstant Ω ν * g ∈ V.A Ω f := hR.le (R.add_mem (hR.ge m1) (hR.ge hConstMul))
  generalize f ^ n + mapConstant Ω ν * g = f' at *
  have eA : V.A Ω f' = V.A Ω f := by simp only [ReductionData5.A, p1]
  refine (finsum_cond_congr_of_support (fun x hx => ⟨fun h => ⟨(p1 x).2 h.2.1, h.2.2 f' hSumMem⟩, fun h => ?_⟩)
    fun _ _ _ => rfl).trans ((hF L Ω F b S V hb hV f' a (V.ev β f') hf' h1).trans (finsum_cond_congr_of_support
      (fun γ hγ => ⟨fun h => ?_, fun h => ⟨(p2 γ).2 h.2.1, (h.2.2 f' hSumMem).symm⟩⟩) fun _ _ _ => rfl))
  · obtain ⟨γ, hγ⟩ := (hSAux L Ω F b S V hb hV f' hf').1 x h.1 (hb.le_one_of_sub_algebra_map_lt_one h.2)
    have c1 : V.Compatibility2 b f γ x := ⟨(p2 γ).1 hγ.1, (p1 x).1 h.1, eA ▸ hγ.2.2⟩
    have h2 : x.val a = 0 := by_contra fun h2 => (or_self_iff.1 hx) ((x.val_ne_zero_iff2 hC a0 (ha.1 x c1.2.1)).1 h2)
    exact (ch.iff_of_mem γ β x c1).2 (branch_rel_symm (hEvalUnique γ c1.1 (hb.eq_of_sub_algebra_map_lt_one (c1.2.2 a ha) (by simp [h2]))
      (hb.eq_of_sub_algebra_map_lt_one (c1.2.2 f' hSumMem) h.2)))
  · have h2 := (p2 γ).1 h.1
    exact hEvalUnique γ h2 (by_contra fun h3 => (or_self_iff.1 hγ) ((γ.2.val_ne_zero_iff2 hC (hValBounds _) (ch.reg a ha _ h2)).1 h3)) h.2

end ArithmeticCore.ValuedFunctionFields.GluingAndGenusBound
