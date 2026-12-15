/- Reading edition
Combines tangent solution counts, branch centres and the local count identity to bound the
local weight difference by twice the branch order defect, with equality forcing the shift
chain condition.
-/

import P.Arithmetic.F.FiniteSumAndChartLemmas
import P.Arithmetic.F.FrameDerivationAtUniformizer

namespace ArithmeticCore.ValuedFunctionFields.GluingAndGenusBound

open Module
open scoped NNReal Classical

private theorem val_zero2 {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F] (cl : FunctionFieldInputs)
    (P : Place5 k F) : P.val 0 = 0 := (P.val_eq_zero_iff cl (Or.inl rfl)).2 (Or.inl rfl)

private theorem ne_zero_of_order_ne_zero2 {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]
    {P : Place5 k F} {a : F} (h : P.order3 a ≠ 0) : a ≠ 0 := by
  rintro rfl
  exact h P.valuation_order_zero

theorem local_radical_order_bound_holds : LocalOrderDifferenceBoundReduction := by
  intro cl hK hC hS hSAux _ hL L Ω F _ _ _ _ _ _ b S V hb hV X B f β hT hβ
  have K := hK L Ω F b S V hb hV
  have hFull := hC L Ω F b S V hb hV f hT.full
  obtain ⟨a, hSlashHolo, huniq⟩ := hSAux L Ω F b S V hb hV X B f β hT hβ
  obtain ⟨hTerm, hsum⟩ := hL L Ω F b S V hb hV X B f β a hT hβ hSlashHolo huniq
  have ht : X.x - algebraMap Ω F a ≠ 0 := fun h => by
    have := X.hD
    rw [sub_eq_zero.1 h] at this
    simp at this
  obtain ⟨T, mem⟩ : ∃ T : Finset S.ComponentPlace, ∀ γ, γ ∈ T ↔ V.Auxiliary3 Ω f β γ := ⟨_, fun γ => (hFull.fin β).mem_toFinset⟩
  have hnb : V.identifiedPlaceCount Ω f β = T.card := by
    rw [ReductionData5.identifiedPlaceCount, ← Set.ncard_coe_finset]
    congr 1
    exact Set.ext fun γ => (mem γ).symm
  have slope : ∀ g, g ≠ 0 → ∑ᶠ (x) (_ : V.Compatibility2 b f β x), x.order3 g = ∑ γ ∈ T, V.normalizedReductionOrder Ω γ g := fun g hg => by
    rw [hS L Ω F b S V hb hV f β g hT.full hβ hg, finsum_cond_eq_finset_sum_filter _ _ T fun y h _ => (mem y).2 h,
      Finset.filter_true_of_mem fun y hy => (mem y).1 hy]
  have hBetaMem : β ∈ T := (mem β).2 (branch_rel_refl V hβ)
  have hpos : 0 < T.card := Finset.card_pos.2 ⟨β, hBetaMem⟩
  have none : {y | V.Compatibility2 b f β y ∧ y.order3 (X.x - algebraMap Ω F a) ≠ 0}.ncard = 0 →
      (∀ y, V.Compatibility2 b f β y → y.order3 (X.x - algebraMap Ω F a) = 0) ∧ ∑ γ ∈ T, V.normalizedReductionOrder Ω γ (X.x - algebraMap Ω F a) = 0 := by
    intro h
    rw [Set.ncard_eq_zero (finite_setOf_order_ne_zero cl _ ht), Set.eq_empty_iff_forall_notMem] at h
    have h' : ∀ y, V.Compatibility2 b f β y → y.order3 (X.x - algebraMap Ω F a) = 0 := fun y hy => by
      by_contra h0
      exact h y ⟨hy, h0⟩
    refine ⟨h', ?_⟩
    rw [← slope _ ht, finsum_cond_eq_finset_sum_filter _ _ ∅ fun y h h0 => absurd (h' y h) h0]
    simp
  have single : T.card = 1 → T = {β} := fun h => by
    obtain ⟨γ, rfl⟩ := Finset.card_eq_one.1 h
    rw [Finset.mem_singleton.1 hBetaMem]
  rw [hsum, hnb]
  constructor
  · by_contra h
    have := (none (by omega)).2
    rw [single (by omega), Finset.sum_singleton] at this
    exact hSlashHolo β (branch_rel_refl V hβ) this
  intro h
  by_cases h1 : T.card = 1
  · exact Or.inl fun γ hγ => by simpa [single h1] using (mem γ).2 hγ
  obtain ⟨hNoneLeft, hNoneRight⟩ := none (by omega)
  obtain ⟨β', hBetaNe, rfl⟩ : ∃ β', β' ≠ β ∧ T = {β, β'} := by
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.1 (by omega : T.card = 2)
    rcases Finset.mem_insert.1 hBetaMem with rfl | h
    · exact ⟨y, hxy.symm, rfl⟩
    · obtain rfl := Finset.mem_singleton.1 h
      exact ⟨x, hxy, Finset.pair_comm _ _⟩
  have g1 := branch_rel_refl (Ω := Ω) V hβ
  have g2 := (mem β').1 (by simp)
  rw [Finset.sum_pair hBetaNe.symm] at hNoneRight
  refine Or.inr ⟨β', hBetaNe, fun γ => by rw [← mem]; simp, ?_, a, hNoneLeft, fun heq => ?_⟩
  · rw [hTerm β g1, hTerm β' g2]
    omega
  obtain ⟨c, hc⟩ := K.scale β.1 _ ht
  have hc' : V.v β'.1 (c • (X.x - algebraMap Ω F a)) = 1 := by rw [K.smul, ← heq, ← K.smul, hc]
  have hc0 : c ≠ 0 := by
    rintro rfl
    simp at hc
  have key : ∀ γ : S.ComponentPlace, V.v γ.1 (c • (X.x - algebraMap Ω F a)) = 1 → V.normalizedReductionOrder Ω γ (X.x - algebraMap Ω F a) ≠ 0 →
      c • (X.x - algebraMap Ω F a) - 1 ≠ 0 ∧
        V.normalizedReductionOrder Ω γ (c • (X.x - algebraMap Ω F a) - 1) = min (V.normalizedReductionOrder Ω γ (X.x - algebraMap Ω F a)) 0 := by
    intro γ h hs
    rw [K.reduceUnit γ _ c h] at hs ⊢
    have e := K.sub γ.1 _ 1 h.le (by simp)
    rw [K.one] at e
    have h0 : V.red γ.1 (c • (X.x - algebraMap Ω F a) - 1) ≠ 0 := fun h0 => by
      rw [sub_eq_zero.1 (e.symm.trans h0)] at hs
      exact hs (γ.2.order_one13 cl.existence3)
    have h1 := (hV.val_eq_one_iff_reduce_ne_zero (hV.val_sub_le_one2 h.le (by simp))).2 h0
    refine ⟨fun h => by simp [h] at h1, ?_⟩
    rw [K.reduceUnit γ _ 1 (by rwa [one_smul]), one_smul, e, sub_eq_add_neg,
      γ.2.order_add_of_ne cl (ne_zero_of_order_ne_zero2 hs) (by simp) (by rwa [γ.2.order_neg_one cl.existence3]),
      γ.2.order_neg_one cl.existence3]
  obtain ⟨hTraceCong, hKeySnd⟩ := key β hc (hSlashHolo β g1)
  have hKAddTwo := (key β' hc' (hSlashHolo β' g2)).2
  have hLocalOrderNonneg := localOrder_nonneg cl (V.Compatibility2 b f β) hTraceCong fun y hy => y.bounded_sub8 cl.existence3 cl.dualSpan
    (Or.inr (by rw [Algebra.smul_def, y.order_const_mul cl.existence3 cl.valZero hc0, hNoneLeft y hy]))
    (Or.inr (y.order_one13 cl.existence3).ge)
  rw [slope _ hTraceCong, Finset.sum_pair hBetaNe.symm, hKeySnd, hKAddTwo] at hLocalOrderNonneg
  have := hSlashHolo β g1
  omega

end ArithmeticCore.ValuedFunctionFields.GluingAndGenusBound
