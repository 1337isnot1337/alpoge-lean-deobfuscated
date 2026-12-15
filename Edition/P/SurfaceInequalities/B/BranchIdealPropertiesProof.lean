/- Reading edition
Derives the closure and evaluation properties of branch ideals from the quantitative
inputs by unpacking the local fill data.
-/

import P.SurfaceInequalities.L.LocalEstimateStatementCatalog

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.Loc

open Module ValuedFunctionFields Val
open scoped NNReal Classical

theorem local_branch_auxiliary : BranchIdealStep := by
  intro T L Ω F _ _ _ _ _ _ t hB X b S M hM β
  have hC := T.point_bound_inputs.saturated_of_lift_base
  have hm := T.loc.fill L Ω F t hB X b S M hM
  have R := M.ring hC β
  have x1 : M.par β ∈ M.ring hC β := (hM.par β).1
  have hParMem : M.par (S.other4 β) ∈ M.ring hC β := by
    have := (hM.par (S.other4 β)).1
    rwa [M.local_ring_swap_eq] at this
  have ev : ∀ a ∈ M.CoordPolynomial β, ∀ a' ∈ M.CoordPolynomial β, M.ev β (a + a') = M.ev β a + M.ev β a' ∧
      M.ev β (a * a') = M.ev β a * M.ev β a' := fun a h a' h' => by
    simp only [ReductionData5.ev]
    rw [hM.mulLe _ _ _ h.2.1 h'.2.1, hM.addLe _ _ _ h.2.1 h'.2.1]
    exact ⟨Place5.val_add16 _ hC.existence3 hC.dualSpan hC.valZero hC.valMul (hm.value β a h).1 (hm.value β a' h').1,
      Place5.val_mul50 _ hC.existence3 hC.dualSpan hC.valZero hC.valMul (hm.value β a h).1 (hm.value β a' h').1⟩
  have e0 : ∀ γ, M.ev γ (M.par γ) = 0 := fun γ =>
    (Place5.val_eq_zero_iff _ hC (hm.value γ _ (hM.par γ).1).1).mpr (.inr (hM.par γ).2.1.ge)
  refine ⟨fun a => ?_, ⟨0, (M.ring hC β).zero_mem, 0, (M.ring hC β).zero_mem, by simp⟩, ?_, ?_, ?_, fun c hc a ha => ?_,
    ev, fun hn a h a' h' => ?_⟩
  · simp only [inBranchIdeal, M.local_ring_swap_eq, S.mapEq]
    constructor <;> rintro ⟨u, hu, v, hWitness, rfl⟩ <;> exact ⟨v, hWitness, u, hu, add_comm _ _⟩
  · rintro _ _ ⟨u, hu, v, hWitness, rfl⟩ ⟨u', hu', v', hv', rfl⟩
    exact ⟨u + u', (M.ring hC β).add_mem hu hu', v + v', (M.ring hC β).add_mem hWitness hv', by ring⟩
  · rintro a ha _ ⟨u, hu, v, hWitness, rfl⟩
    exact ⟨a * u, (M.ring hC β).mul_mem ha hu, a * v, (M.ring hC β).mul_mem ha hWitness, by ring⟩
  · rintro _ ⟨u, hu, v, hWitness, rfl⟩
    have a1 := (M.ring hC β).mul_mem x1 hu
    have a2 := (M.ring hC β).mul_mem hParMem hWitness
    refine ⟨(M.ring hC β).add_mem a1 a2, ?_⟩
    have : M.ev β (M.par (S.other4 β)) = 0 := (hm.node_values_agree (fun c hc => b.valuation_algebra_map_eq_one15 hc) hParMem).trans (e0 _)
    rw [(ev _ a1 _ a2).1, (ev _ x1 _ hu).2, (ev _ hParMem _ hWitness).2, e0, this]
    simp
  · rw [Algebra.smul_def]
    exact (M.ring hC β).mul_mem (M.algebraMap_mem_ring_of_le_one hC hM.toIsReductionModel β hc) ha
  · obtain ⟨c, -, c1, c2⟩ := (hM.par β).2.2 hn
    have a1 := (M.ring hC β).mul_mem x1 h
    have a2 := (M.ring hC β).mul_mem hParMem h'
    have : M.v β.1 (M.par (S.other4 β)) < 1 := by
      have := congrArg (M.v β.1) c2
      rw [map_mul, (T.loc.coord L Ω F t hB X b S M hM β).2.2.1, one_mul, hM.ext] at this
      rwa [this]
    rw [hM.mulLe _ _ _ a1.2.1 a2.2.1, hM.addLe _ _ _ x1.2.1 h.2.1, hM.addLe _ _ _ hParMem.2.1 h'.2.1,
      (hM.regularMem _ _ this.le).mpr this, zero_mul, add_zero]

end ArithmeticCore.BogomolovMiyaokaYauTheory.Loc
