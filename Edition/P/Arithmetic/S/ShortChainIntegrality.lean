/- Reading edition
Shows that nodes sharing a component of valence at most two are partners of a node or its
sibling, then derives integrality across such short chains
-/

import P.Arithmetic.C.ContractionOfRationalSubcomponents
import P.Arithmetic.R.ResidueOrdersAndOrderSums

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.SemistableReduction2

open Module
open scoped NNReal Classical

theorem branch_eq_partner_or_successor_partner (hK : SkeletonAxioms) {L : Type} [Field L] {S : NodalConfiguration L} {β : S.ComponentPlace} (hβ : β ∈ S.nodeSupport2)
    (h : S.val (S.other4 β).1 ≤ 2) {γ : S.ComponentPlace} (hγ : γ ∈ S.nodeSupport2) (e : γ.1 = (S.other4 β).1) :
    γ = S.other4 β ∨ γ = S.other4 (S.proximity2 β) := by
  rcases h.eq_or_lt with h | h
  · exact (((hK L S).2.2.2.1 β hβ h).2.2.2 γ hγ).mp e
  · exact .inl (Finset.card_le_one.mp (Nat.le_of_lt_succ h) _ (Finset.mem_filter.mpr ⟨hγ, e⟩) _
      (Finset.mem_filter.mpr ⟨S.swap_mem_branches_iff.mpr hβ, rfl⟩))

theorem short_chain_integrality_holds : ShortChainIntegralityStep := by
  intro G K L Ω F _ _ _ _ _ _ t hB X b S M hM β hβ h2
  have hC := G.saturated_of_lift_base
  have hV := hM.toIsReductionModel
  have hM' := K.fill L Ω F t hB X b S M hM
  have A : ∀ a, (∀ x, M.SpecializesToComponent (S.other4 β).1 x → x.OrderAtLeast3 0 a) → M.v β.1 a ≤ 1 → M.v (S.proximity2 β).1 a ≤ 1 →
      M.v (S.other4 β).1 a ≤ 1 → ∀ γ : S.ComponentPlace, γ.1 = (S.other4 β).1 → a ∈ M.CoordPolynomial γ := by
    intro a h1 h3 h4 h5 γ e
    refine ⟨fun x hx => h1 x ⟨γ, e, hx⟩, e ▸ h5, ?_⟩
    by_cases hγ : γ ∈ S.nodeSupport2
    · rcases branch_eq_partner_or_successor_partner K.skel hβ h2 hγ e with rfl | rfl <;> rwa [S.mapEq]
    · rwa [S.not_mem_branches_iff.mp hγ, e]
  intro a h1 h3 h4
  refine A a h1 h3 h4 (not_lt.mp fun h => ?_)
  obtain ⟨c, -, hc⟩ := hM'.exists_scale_valuation_one (S.other4 β).1 (a := a) fun e => by simp [e] at h
  have c1 : b.1 c < 1 := not_le.mp fun h' => (one_lt_mul_of_le_of_lt h' h).ne' (hV.val_smul3 _ c a ▸ hc)
  have lt : ∀ i, M.v i a ≤ 1 → M.v i (c • a) < 1 := fun i h => hV.val_smul3 i c a ▸ mul_lt_one_of_lt_of_le c1 h
  have B := A (c • a) (fun x hx => Algebra.smul_def c a ▸ x.bounded_mul67 hC.existence3 (x.ordGe_zero_algebraMap hC.valZero c) (h1 x hx))
    (lt _ h3).le (lt _ h4).le hc.le
  obtain ⟨l, hl⟩ := hC.liftBound2 L _ (M.red (S.other4 β).1 (c • a)) fun P => (hM'.value ⟨_, P⟩ _ (B _ rfl)).1
  have v := hM'.node_values_agree b.2.1 (M.local_ring_swap_eq β ▸ B _ rfl)
  rw [(hV.regularMem _ _ (lt _ h3).le).mpr (lt _ h3), (β.2.val_eq_zero_iff hC (.inl rfl)).mpr (.inl rfl), hl,
    Place5.valuation_algebraMap_eq_one3 _ hC.existence3 hC.dualSpan hC.valZero hC.valMul] at v
  exact (hV.val_eq_one_iff_reduce_ne_zero hc.le).mp hc (by rw [hl, ← v, map_zero])

end ArithmeticCore.ValuedFunctionFields.SemistableReduction2
