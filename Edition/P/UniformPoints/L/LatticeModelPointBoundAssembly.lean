/- Reading edition
Combines bounded point tuples, rational presentations of intermediate fields, a lattice
model and auxiliary field hypotheses to obtain a point bound.
-/

import P.UniformPoints.E.EffectivePointBoundStatements
import P.UniformPoints.E.EffectiveIrreducibleComponentCovers
import P.UniformPoints.D.DefectIdealsAndBoundedVanishing
set_option autoImplicit false

noncomputable section
namespace UniformPoints2.DefectIdealSpecialization.Y
open MvPolynomial IntermediateField Set GT
open Coordinates4 (Qbar)
open BoundContext (defectIdeal)
open ImportedFramework (productCoeff BoundedDefectTuple KernelConsequences U le_U)
open UniformPoints2.Y (parameterFiber)
open Fintype (card)
theorem point_bound_of_tuples_and_lattice (effective_descent_of_trace_bound : UniformPoints2.Y.GeneralTypeSubfieldOfFiberPower) (subfield_param_main : UniformPoints2.Y.BoundedSubfieldGenerators) (lw : UniformPoints2.Y.LatticeModel) (sub : UniformBounds2.GeneralTypeStableUnderBaseChange) (down : UniformBounds2.GeneralTypeDescends) (toTensor2 : UniformBounds2.BaseChangeProperties2) (right_base_of_compatible_forms : ImportedFramework.polynomialClosureProperties) (hExtension31 : ImportedFramework.equivalenceExtension) (hundred_le_lam : ImportedFramework.boundedCommonFieldExtension)
    (hTupleBounds2 : ImportedFramework.tupleAndIdealClosureBounds) : UniformPoints2.Y.PolynomialObstructionOnFiberPower := by
  intro hBound wp
  obtain ⟨C₁, b₁, h₁⟩ := effective_descent_of_trace_bound hBound wp
  obtain ⟨C₂, b₂, h₂⟩ := subfield_param_main hBound
  obtain ⟨C₃, b₃, h₃⟩ := lw
  obtain ⟨G₀, G₂, hGSpec, hg⟩ := pow_bound_le_counting_bound UniformPoints2.EffectiveAlgebraicCharts.W.uniform_bound_le_ack_iterate b₁ b₂ b₃
  refine ⟨fun s => U 71 (hGSpec s), fun s => (hg s).2.2.2, fun s K ι _ _ _ _ _ N T η cd hT hCond dom => ?_⟩
  obtain ⟨n, hn, ξ, m, gen, W, le, hWSpec, gt⟩ := h₁ s K ι N T η cd hT hCond dom
  obtain ⟨e0, e2, hEBound, -⟩ := hg s
  beta_reduce
  generalize G₀ s = g₀ at e0 e2
  generalize G₂ s = g₂ at e2 hEBound
  generalize hGSpec s = g₄ at hEBound
  have l1 := le_U 25 g₀
  have hU1 := le_U 1 (C₂ (U 25 g₀) + U 25 g₀)
  have hU35 := le_U 35 g₂
  have hU71 := le_U 71 g₄
  have hCardLe : card (ι ⊕ Fin n × Fin N) ≤ s + C₁ s * s := by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    have := Nat.mul_le_mul hn (show N ≤ s by omega)
    omega
  have c0 : card Empty = 0 := Fintype.card_empty
  have hCardFin := Fintype.card_fin (card (ι ⊕ Fin n × Fin N) + 1)
  have c1 := Fintype.card_sum (α := ι ⊕ Fin n × Fin N) (β := Fin (card (ι ⊕ Fin n × Fin N) + 1))
  obtain ⟨I, hISpec⟩ : ∃ I : Ideal (MvPolynomial (ι ⊕ Fin n × Fin N) Qbar),
    I = Ideal.span (rename Sum.inl '' {A ∈ defectIdeal Qbar η | productCoeff s A} ∪ ⋃ i, rename (Sum.map id fun l => (i, l)) '' T) := ⟨_, rfl⟩
  have hI : KernelConsequences g₀ I := ImportedFramework.KernelConsequences.of_dist_le2 hISpec (by
    rintro _ (⟨A, a, rfl⟩ | h)
    · exact (a.2.mono (by omega)).reindex2 (by omega) Sum.inl_injective
    · obtain ⟨i, A, a, rfl⟩ := mem_iUnion.1 h
      exact ((hT A a).mono (by omega)).reindex2 (by omega) (Sum.map_injective.2 ⟨Function.injective_id, fun _ _ e => congrArg Prod.snd e⟩))
  have ev : ∀ (M : Type) [Field M] [Algebra Qbar M] (κ : ι → M) (x : Fin n × Fin N → M) i (A : MvPolynomial (ι ⊕ Fin N) Qbar),
      aeval (Sum.elim κ x) (rename (Sum.map id fun l => (i, l)) A) = aeval (Sum.elim κ fun l => x (i, l)) A := fun M _ _ κ x i A => by
    rw [aeval_rename, Sum.elim_comp_map]
    rfl
  have hTransfer : ∀ (M : Type) [Field M] [Algebra Qbar M] (κ : ι → M) (x : Fin n × Fin N → M), defectIdeal Qbar η ≤ defectIdeal Qbar κ → (∀ i, (fun l => x (i, l)) ∈ parameterFiber T κ) →
      I ≤ defectIdeal Qbar (Sum.elim κ x) := fun M _ _ κ x u v => hISpec.le.trans (Ideal.span_le.2 (by
    rintro _ (⟨A, a, rfl⟩ | h)
    · exact (aeval_rename _ _ A).trans (u a.1)
    · obtain ⟨i, A, a, rfl⟩ := mem_iUnion.1 h
      exact (ev M κ x i A).trans (v i A a)))
  have mp := defect_ideal_mem_minimal_primes hundred_le_lam (hTransfer K η ξ le_rfl m) (fun A a => hCond.2.le (J := I.comap (rename Sum.inl : _ →ₐ[Qbar] _)) (fun A a p => hISpec.ge (Ideal.subset_span (.inl ⟨A, ⟨a, p⟩, rfl⟩))) a)
    fun x h => gen x fun i A a => (ev K η x i A).symm.trans (h (hISpec.ge (Ideal.subset_span (.inr (mem_iUnion.2 ⟨i, A, a, rfl⟩)))))
  obtain ⟨K₀, _, _, z, i, u, hzSpec, top, u0⟩ := exists_generating_model_with_nonconstant _ le hWSpec
  rw [← hzSpec] at mp
  obtain ⟨L, _, _, _, _, j, hjSpec, hjExt⟩ := up K toTensor2 (K := K₀) (by
    have := fg_adjoin_of_finite (F := Qbar) (finite_range z)
    rwa [top] at this)
  have ids := (hTupleBounds2 K (ι ⊕ Fin n × Fin N) Empty g₀ (by omega)).2.1 I hI _ mp
  have e := Fintype.equivFin (ι ⊕ Fin n × Fin N)
  have hSub := UniformBounds2.GeneralTypeDescentAndProducts.valuation_det_le_pow_finrank (F := K) sub (j.comp i) gt
  obtain ⟨a, ha, a0, hW⟩ := h₂ (U 25 g₀) K Empty _ (rename (Sum.inr ∘ e) '' {A ∈ defectIdeal Qbar z | productCoeff (U 25 g₀) A}) Empty.elim (by omega)
    (by
      rintro _ ⟨A, a, rfl⟩
      exact a.2.reindex2 (by omega) (Sum.inr_injective.comp e.injective)) L (j ∘ (z ∘ e.symm))
    (fun P => (hjExt _ _ P).trans (forall_congr' fun x => imp_congr_left ⟨fun h => by
      rintro _ ⟨A, a, rfl⟩
      have := defect_ideal_le_comp h e
      rw [Function.comp_assoc, e.symm_comp_self] at this
      exact (aeval_rename _ _ A).trans (this a.1), fun h => by
      have := defect_ideal_le_comp (ids.le (J := defectIdeal Qbar (x ∘ e)) fun A a p => (aeval_rename (Sum.inr ∘ e) (Sum.elim Empty.elim x) A).symm.trans (h _ ⟨A, ⟨a, p⟩, rfl⟩)) e.symm
      rwa [Function.comp_assoc x, e.self_comp_symm] at this⟩)) (adjoin K (range (j.comp i)))
    (by
      rw [range_comp j, e.symm.surjective.range_comp, ← UniformBounds2.AnalyticRelationPropagationProof.adjoin_image_adjoin_eq, top]
      exact adjoin.mono _ _ _ (range_subset_iff.2 fun a => ⟨i a, mem_top, rfl⟩)) hSub
  choose b hb hLiftEq36 using fun o => lift (g := g₂) ((ha o).1.trans (by omega)) fun α => by
    obtain ⟨P, p, r, a', r'⟩ := (ha o).2 α
    obtain ⟨c, v, e⟩ := exists_root_of_pow_eq right_base_of_compatible_forms (g := C₂ (U 25 g₀) + U 25 g₀) (by omega) (p.mono (by omega)) r r'
    exact ⟨c, v.mono e2, e⟩
  have hAevalEq : ∀ o, aeval (j ∘ (z ∘ e.symm)) (a o) = j (aeval z (rename e.symm (b o))) := fun o => by rw [← hLiftEq36, ev_map_algHom, aeval_rename]
  have hb' : ∀ o, productCoeff g₂ (rename e.symm (b o)) := fun o => (hb o).reindex2 (by omega) e.symm.injective
  have hNoneNe : aeval z (rename e.symm (b none)) ≠ 0 := fun h => a0 (by rw [hAevalEq, h, map_zero])
  obtain ⟨w, hw, hW'⟩ : ∃ w : Fin (card (ι ⊕ Fin n × Fin N) + 1) → K₀, (∀ l, aeval z (rename e.symm (b none)) * w l = aeval z (rename e.symm (b (some l)))) ∧
      adjoin K (range (j.comp i)) = adjoin K (range (j ∘ w)) :=
    ⟨fun l => aeval z (rename e.symm (b (some l))) / aeval z (rename e.symm (b none)), fun l => mul_div_cancel₀ _ hNoneNe,
      hW.trans (congrArg (fun v => adjoin K (range v)) (funext fun l => by rw [hAevalEq, hAevalEq, Function.comp_apply, map_div₀]))⟩
  rw [hW'] at hSub
  obtain ⟨levelProduct, hLevelEq⟩ := eq_of_comp_equiv_symm_eq down j hjSpec w hSub u0 (hW'.le (subset_adjoin _ _ ⟨u, rfl⟩))
  obtain ⟨Q, q0, hQ, hQSpec⟩ := h₃ (U 35 g₂) K₀ _ w ((hTupleBounds2 K₀ _ _ g₂ (by omega)).1 z w ⟨by omega, ids.mono (by omega)⟩ fun l => ⟨_, _, hb' _, hb' _, hNoneNe, hw l⟩) levelProduct hLevelEq
  obtain ⟨P, p0, hP, hPSpec⟩ := fin hExtension31 hTupleBounds2 (g := g₄) (by omega) (by omega) (hI.mono (by omega)) mp (fun o => (hb' o).mono (by omega)) hNoneNe hw q0 (hQ.mono (by omega))
    (BoundConditions.exceptionalField (U 35 g₂)) (fun o α => (((hb' o).2 α).mono hU35).mem_hom_iff_intertwines) hQSpec
  refine ⟨n, by omega, P, hP, ⟨ξ, m, fun h => p0 (hzSpec.ge h)⟩, fun κ x c v => hPSpec _ (fun o => SubfieldClass.ratCast_mem _ _) ?_⟩
  have := hTransfer Qbar (fun i => (κ i : Qbar)) (fun i => (x i : Qbar)) c v
  convert this using 2
  ext o
  cases o <;> rfl
end UniformPoints2.DefectIdealSpecialization.Y
