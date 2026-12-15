/- Reading edition
Assembles a conditional local statement from a bounded-slope input structure, its
saturation property and a local filling construction, under several auxiliary hypotheses
whose predicates are defined elsewhere.
-/

import P.SurfaceInequalities.L.LocalEstimateStatementCatalog

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.Loc

open Module ValuedFunctionFields Val
open scoped NNReal Classical

theorem local_span_of_inputs : ScaledLocalSpanOfInputs := by
  intro T hb hI hT L Ω F _ _ _ _ _ _ t₀ hB X b S M hM E μ k s t hE hP
  have hC := T.point_bound_inputs.saturated_of_lift_base
  have hm := T.loc.fill L Ω F t₀ hB X b S M hM
  have hbSpec := (hb L Ω F t₀ hB X b S M hM k).1
  have id := hI L Ω F t₀ hB X b S M hM
  have hRings := (T.rings L Ω F t₀ hB X b S M hM).2
  have sk := T.loc.skel L S
  have hS := hE.base23
  have en : ∀ {β}, β ∈ S.positiveDegreeBranches ↔ β ∈ S.nodeSupport2 ∧ 0 < S.d β.1 := Finset.mem_filter
  have fa : ∀ β ∈ S.positiveDegreeBranches, S.val (S.other4 β).1 = 2 ∧ S.proximity2 β ∈ S.positiveDegreeBranches := fun β h => (sk.2.2.2.2.1 hS β (en.1 h).1).2 h
  have fb := fun β h => sk.2.2.2.1 β (en.1 h).1 (fa β h).1
  have hWeightLe := fun γ => M.algebraMap_mem_ring_of_le_one hC hM.toIsReductionModel γ hE.small.2.le
  have hNodeSpec := fun β (h : β ∈ E) => hT L Ω F t₀ hB X b S M hM hS β (hE.filtration11.1 h)
    ((hE.len β h).1.trans_lt (hE.len β h).2) k
  have sh := fun β (h : β ∈ E) => hP.short _ (fa β (hE.filtration11.1 h)).2 ((hE.filtration11.2 β (hE.filtration11.1 h)).mp h)
  have hNodeData := fun β h => hNodeSpec β h s hP.mem.1 (hP.node β (en.1 (hE.filtration11.1 h)).1).1 (sh β h).1 μ (hE.len β h).1
  have tt := fun β h => hNodeSpec β h t hP.mem.2.1 (hP.node β (en.1 (hE.filtration11.1 h)).1).2 (sh β h).2 μ (hE.len β h).1
  have fl : ∀ γ ∈ S.nodeSupport2, ∀ a, MemLocalSectionSpan X M (S.other4 γ) k s t a → MemLocalSectionSpan X M γ k s t a := by
    rintro γ hγ _ ⟨u, hu, v, hv, rfl⟩
    rw [M.local_ring_swap_eq] at hu hv
    have m1 : (-1) ^ k ∈ M.ring hC γ := pow_mem (neg_mem (one_mem _)) _
    refine ⟨_, mul_mem m1 hu, _, mul_mem m1 hv, ?_⟩
    rw [(T.loc.jetData L Ω F t₀ hB X b S M hM γ hγ).1, neg_pow]
    ring
  have lo : ∀ β ∈ E, ∀ a, inBranchIdeal M β a → MemLocalSectionSpan X M β k s t (μ • a) := by
    rintro β hβ _ ⟨a, ha, a', ha', rfl⟩
    have n1 := (en.1 (hE.filtration11.1 hβ)).1
    obtain ⟨a1, m1, g1, hMulFirst, -, e1⟩ := (hNodeData β hβ).2
    obtain ⟨a0, hHeightMem, hRegular, hMulMem, u0, e0⟩ := (tt β hβ).2
    obtain ⟨l1, hLong⟩ := hP.long β hβ
    obtain ⟨-, -, -, -, -, hOneLeITwo, hAlphaLe, hOneLeSecond⟩ := id β
    rw [sectionReduction, e1, hOneLeSecond n1 _ m1 _ (hOneLeITwo μ hE.small.2.le _ hMulFirst)] at l1
    rw [sectionReduction, e0, hOneLeSecond n1 _ hHeightMem _ (hOneLeITwo μ hE.small.2.le _ hMulMem)] at hLong
    have x1 := (hM.par β).2.1
    have x0 : M.red β.1 (M.par β) ≠ 0 := fun h => by simp [h, Place5.valuation_order_zero] at x1
    have v1 : M.ev β a1 ≠ 0 := by
      have hRedNe : M.red β.1 a1 ≠ 0 := fun h => by simp [h, Place5.valuation_order_zero] at l1
      rw [hC.existence3 _ _ _ _ _ x0 hRedNe, x1] at l1
      exact (Place5.val_ne_zero_iff2 _ hC hRedNe (hm.value β _ m1).1).mpr (by omega)
    have v0 : M.ev β a0 = 0 := (Place5.val_eq_zero_iff _ hC (hm.value β _ hHeightMem).1).mpr <| by
      by_cases hRedNe : M.red β.1 a0 = 0
      · exact .inl hRedNe
      · rw [Place5.upperTail_iff_of_ne_zero _ (mul_ne_zero x0 hRedNe), hC.existence3 _ _ _ _ _ x0 hRedNe, x1] at hLong
        exact .inr (by omega)
    replace m1 : a1 ∈ M.ring hC β := m1
    replace hHeightMem : a0 ∈ M.ring hC β := hHeightMem
    replace hMulFirst : g1 ∈ M.ring hC β := hMulFirst
    replace hMulMem : hRegular ∈ M.ring hC β := hMulMem
    have hProdMem := mul_mem m1 hMulMem
    have hNegProdMem := mul_mem hHeightMem (neg_mem hMulFirst)
    obtain ⟨d0, d1⟩ := ((hRings β).2.2.2 _ (add_mem hProdMem hNegProdMem)).2.2.2.mp (by
      rw [(hAlphaLe _ hProdMem _ hNegProdMem).1, (hAlphaLe _ m1 _ hMulMem).2, (hAlphaLe _ hHeightMem _ (neg_mem hMulFirst)).2, v0, zero_mul, add_zero]
      exact mul_ne_zero v1 u0)
    refine ⟨_, mul_mem (sub_mem (mul_mem hMulMem (mul_mem (hWeightLe β) ha)) (mul_mem hHeightMem ha')) d1,
      _, mul_mem (sub_mem (mul_mem m1 ha') (mul_mem hMulFirst (mul_mem (hWeightLe β) ha))) d1, ?_⟩
    rw [e1, e0, ← mul_assoc _ _ _⁻¹, ← mul_assoc _ _ _⁻¹, ← add_mul, eq_mul_inv_iff_mul_eq₀ d0]
    simp only [Algebra.smul_def]
    ring
  have hDegZeroCase : ∀ γ : S.ComponentPlace, S.d γ.1 = 0 → S.other4 γ ∉ E → ∀ a ∈ M.CoordPolynomial γ, MemLocalSectionSpan X M γ k s t (μ • a) := fun γ h h' a ha => by
    have v2 := sk.1 γ.1
    rw [h, (hS.1 _).2 h] at v2
    obtain ⟨δ, hδ⟩ := Finset.card_pos.mp (show 0 < S.val γ.1 by omega)
    obtain ⟨hDeltaMem, hDeltaCond⟩ := Finset.mem_filter.mp hδ
    have hSwapMem : S.other4 δ ∈ S.positiveDegreeBranches := en.2 ⟨S.swap_mem_branches_iff.mpr hDeltaMem, (hS.2 δ hDeltaMem).mp (hDeltaCond ▸ h)⟩
    obtain ⟨β, hβ, e⟩ : ∃ β ∈ E, γ.1 = (S.other4 β).1 := by
      by_cases h2 : S.other4 δ ∈ E
      · exact ⟨_, h2, by rw [S.mapEq, hDeltaCond]⟩
      · obtain ⟨f1, -, -, hfSpec⟩ := fb _ hSwapMem
        exact ⟨_, not_not.mp (mt (hE.filtration11.2 _ hSwapMem).mpr h2), by
          rw [(hfSpec _ (S.swap_mem_branches_iff.mpr f1)).mpr (.inr rfl), S.mapEq, hDeltaCond]⟩
    obtain ⟨u, hu, e'⟩ := (hNodeData β hβ).1 γ e fun h2 => h' (by rwa [h2, S.mapEq])
    exact ⟨_, (M.ring hC γ).mul_mem hu ha, 0, (M.ring hC γ).zero_mem, by rw [Algebra.smul_def, e']; ring⟩
  intro γ a ha hCond
  by_cases h1 : γ ∈ E
  · exact lo γ h1 a (hCond (.inl h1))
  by_cases h2 : S.other4 γ ∈ E
  · exact fl γ (S.swap_mem_branches_iff.mp (en.1 (hE.filtration11.1 h2)).1) _ (lo _ h2 a (((id γ).1 a).mpr (hCond (.inr h2))))
  rcases (hS.1 γ.1).1.eq_or_lt with h3 | h3
  · exact hDegZeroCase γ h3.symm h2 a ha
  by_cases h4 : γ ∈ S.nodeSupport2
  · exact fl γ h4 _ (hDegZeroCase _ ((hS.2 _ (S.swap_mem_branches_iff.mpr h4)).mpr (by rwa [S.mapEq])) (by rwa [S.mapEq]) a
      (by rwa [M.local_ring_swap_eq]))
  have m := (id γ).2.2.2.2.2.1 μ hE.small.2.le a ha
  rcases hP.smooth γ h4 h3 with h | h
  · obtain ⟨d0, d1⟩ := ((hRings γ).2.2.2 _ ((hbSpec s).mp hP.mem.1 γ)).2.2.2.mp h
    exact ⟨_, (M.ring hC γ).mul_mem d1 m, 0, (M.ring hC γ).zero_mem, by rw [mul_inv_cancel_left₀ d0]; ring⟩
  · obtain ⟨d0, d1⟩ := ((hRings γ).2.2.2 _ ((hbSpec t).mp hP.mem.2.1 γ)).2.2.2.mp h
    exact ⟨0, (M.ring hC γ).zero_mem, _, (M.ring hC γ).mul_mem d1 m, by rw [mul_inv_cancel_left₀ d0]; ring⟩

end ArithmeticCore.BogomolovMiyaokaYauTheory.Loc
