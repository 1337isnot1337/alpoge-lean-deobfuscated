/- Reading edition
Builds valuation subrings from closure conditions and characterizes component and point
valuation rings, proving that elements with nonzero evaluation are invertible in branch
local rings.
-/

import P.SurfaceInequalities.V.ValuationAndCurveModelConsequences
import P.SurfaceInequalities.P.ProjectiveLineToolkitInterfaces

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.ExistsParameterWitness

open Module ValuedFunctionFields IntermediateField
open scoped NNReal Classical Matrix

namespace local_rings_facts

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]

theorem exists_valuationSubring_of_set (s : Set F) (h0 : (0 : F) ∈ s) (h1 : (1 : F) ∈ s)
    (hAddMem9 : ∀ a a', a ∈ s → a' ∈ s → a + a' ∈ s) (hmul : ∀ a a', a ∈ s → a' ∈ s → a * a' ∈ s)
    (hneg : ∀ a, a ∈ s → -a ∈ s) (hinv : ∀ a, a ∈ s ∨ a⁻¹ ∈ s) :
    ∃ V : ValuationSubring F, ∀ f, f ∈ V ↔ f ∈ s :=
  ⟨{ carrier := s, zero_mem' := h0, one_mem' := h1, add_mem' := fun ha hb => hAddMem9 _ _ ha hb,
     mul_mem' := fun ha hb => hmul _ _ ha hb, neg_mem' := fun ha => hneg _ ha,
     mem_or_inv_mem' := hinv }, fun _ => Iff.rfl⟩

theorem eval_ne_zero_of_regular_inv (hC : FunctionFieldInputs) {b : Valuation Ω ℝ≥0} {S : NodalConfiguration L} {M : ReductionData5 F S}
    (hV : IsReductionModel b M) {β : S.ComponentPlace} {a : F} (ha0 : a ≠ 0) (hWitness : M.v β.1 a ≤ 1)
    (hr : β.2.OrderAtLeast3 0 (M.red β.1 a)) (hv' : M.v β.1 a⁻¹ ≤ 1) (hr' : β.2.OrderAtLeast3 0 (M.red β.1 a⁻¹)) :
    M.ev β a ≠ 0 := by
  have hpos : 0 < M.v β.1 a := pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff _).mpr ha0)
  rw [map_inv₀] at hv'
  have e1 : M.v β.1 a = 1 := le_antisymm hWitness ((inv_le_one₀ hpos).mp hv')
  have hr0 : M.red β.1 a ≠ 0 := (hV.val_eq_one_iff_reduce_ne_zero hWitness).mp e1
  rw [hV.red_inv e1] at hr'
  have h1 := (β.2.upperTail_iff_of_ne_zero hr0).mp hr
  have h2 := (β.2.upperTail_iff_of_ne_zero (inv_ne_zero hr0)).mp hr'
  rw [β.2.valuation_order_inv hC.existence3 hr0] at h2
  unfold ReductionData5.ev
  exact (β.2.val_ne_zero_iff2 hC hr0 hr).mpr (by omega)

theorem mem_componentValuationSubring_iff (hC : FunctionFieldInputs) {b : Valuation Ω ℝ≥0} {S : NodalConfiguration L} {M : GaussianRayAgreement Ω F S}
    (hV : IsReductionModel b M.toReductionData5) (β : S.ComponentPlace) :
    ∀ f, f ∈ componentPlaceValuationSubring M β ↔ M.v β.1 f ≤ 1 ∧ β.2.OrderAtLeast3 0 (M.red β.1 f) := by
  obtain ⟨i, P⟩ := β
  have hex : ∃ V : ValuationSubring F, ∀ f, f ∈ V ↔ M.v i f ≤ 1 ∧ P.OrderAtLeast3 0 (M.red i f) := by
    refine exists_valuationSubring_of_set {f | M.v i f ≤ 1 ∧ P.OrderAtLeast3 0 (M.red i f)}
      ⟨by simp, by rw [hV.reduce_zero5]; exact Or.inl rfl⟩
      ⟨by simp, by rw [hV.red_one]; simpa using P.ordGe_zero_algebraMap hC.valZero (1 : L)⟩ ?_ ?_ ?_ ?_
    · rintro a a' ⟨h1, h2⟩ ⟨hHigher, h2'⟩
      exact ⟨hV.val_add_le_one2 h1 hHigher, by
        rw [hV.mulLe i a a' h1 hHigher]; exact hC.dualSpan L (S.K i) P 0 _ _ h2 h2'⟩
    · rintro a a' ⟨h1, h2⟩ ⟨hHigher, h2'⟩
      exact ⟨hV.val_mul_le_one2 h1 hHigher, by
        rw [hV.addLe i a a' h1 hHigher]; simpa using P.bounded_mul67 hC.existence3 h2 h2'⟩
    · rintro a ⟨h1, h2⟩
      exact ⟨by rwa [Valuation.map_neg], by rw [hV.reduce_neg2 h1]; exact P.bounded_neg7 hC.existence3 h2⟩
    · intro f
      by_cases hfZero16 : f = 0
      · left
        rw [hfZero16]
        exact ⟨by simp, by rw [hV.reduce_zero5]; exact Or.inl rfl⟩
      rcases lt_trichotomy (M.v i f) 1 with hlt | heq | hgt
      · left
        exact ⟨hlt.le, Or.inl ((hV.regularMem i f hlt.le).mpr hlt)⟩
      · have hr0 : M.red i f ≠ 0 := (hV.val_eq_one_iff_reduce_ne_zero heq.le).mp heq
        have hinv : M.v i f⁻¹ = 1 := by rw [map_inv₀, heq, inv_one]
        rcases le_or_gt 0 (P.order3 (M.red i f)) with hp | hp
        · left
          exact ⟨heq.le, Or.inr hp⟩
        · right
          refine ⟨hinv.le, Or.inr ?_⟩
          rw [hV.red_inv heq, P.valuation_order_inv hC.existence3 hr0]
          omega
      · right
        have hl : M.v i f⁻¹ < 1 := by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hgt
        exact ⟨hl.le, Or.inl ((hV.regularMem i _ hl.le).mpr hl)⟩
  unfold componentPlaceValuationSubring
  exact Classical.epsilon_spec hex

variable [IsCurveFunctionField Ω F]

theorem mem_place_valuation_subring_iff (hC : FunctionFieldInputs) (x : Place5 Ω F) (b : Valuation Ω ℝ≥0) :
    ∀ f, f ∈ placeValuationSubring x b ↔ x.OrderAtLeast3 0 f ∧ b (x.val f) ≤ 1 := by
  have hM := hC.existence3
  have hA := hC.dualSpan
  have hK := hC.valZero
  have hS := hC.valMul
  have h0 : x.val (0 : F) = 0 := (x.val_eq_zero_iff hC (Or.inl rfl)).mpr (Or.inl rfl)
  have hex : ∃ V : ValuationSubring F, ∀ f, f ∈ V ↔ x.OrderAtLeast3 0 f ∧ b (x.val f) ≤ 1 := by
    refine exists_valuationSubring_of_set {f | x.OrderAtLeast3 0 f ∧ b (x.val f) ≤ 1} ⟨Or.inl rfl, by simp [h0]⟩
      ⟨by simpa using x.ordGe_zero_algebraMap hK (1 : Ω), by simp [x.val_one2 hC]⟩ ?_ ?_ ?_ ?_
    · rintro a a' ⟨h1, h2⟩ ⟨hHigher, h2'⟩
      refine ⟨hA Ω F x 0 _ _ h1 hHigher, ?_⟩
      rw [x.val_add16 hM hA hK hS h1 hHigher]
      exact (Valuation.map_add _ _ _).trans (max_le h2 h2')
    · rintro a a' ⟨h1, h2⟩ ⟨hHigher, h2'⟩
      refine ⟨by simpa using x.bounded_mul67 hM h1 hHigher, ?_⟩
      rw [x.val_mul50 hM hA hK hS h1 hHigher, map_mul]
      exact mul_le_one' h2 h2'
    · rintro a ⟨h1, h2⟩
      exact ⟨x.bounded_neg7 hM h1, by rwa [x.val_neg2 hC h1, Valuation.map_neg]⟩
    · intro f
      by_cases hfZero16 : f = 0
      · left
        rw [hfZero16]
        exact ⟨Or.inl rfl, by simp [h0]⟩
      have key : ∀ g : F, 0 < x.order3 g → x.OrderAtLeast3 0 g ∧ b (x.val g) ≤ 1 := fun g hp =>
        ⟨Or.inr hp.le, by rw [(x.val_eq_zero_iff hC (Or.inr hp.le)).mpr (Or.inr (by omega))]; simp⟩
      rcases lt_trichotomy (x.order3 f) 0 with hn | hz | hp
      · right
        apply key
        rw [x.valuation_order_inv hM hfZero16]
        omega
      · have hfVal : x.val f ≠ 0 := (x.val_ne_zero_iff2 hC hfZero16 (Or.inr hz.ge)).mpr hz
        rcases le_or_gt (b (x.val f)) 1 with hb1 | hb1
        · left
          exact ⟨Or.inr hz.ge, hb1⟩
        · right
          refine ⟨x.inv_upperTail_zero hC hfZero16 hz, ?_⟩
          rw [x.val_inv23 hC hfZero16 hz, map_inv₀]
          exact (inv_lt_one_of_one_lt₀ hb1).le
      · left
        exact key f hp
  unfold placeValuationSubring
  exact Classical.epsilon_spec hex

theorem ne_zero_and_inv_mem_of_eval_ne_zero (hC : FunctionFieldInputs) {X : Frame Ω F} {b : Valuation Ω ℝ≥0} {S : NodalConfiguration L}
    {M : GaussianRayAgreement Ω F S} (h : IsAdaptedModel X b M) (hb : ∀ c : L, c ≠ 0 → b (algebraMap L Ω c) = 1)
    {β : S.ComponentPlace} {a : F} (ha : a ∈ M.CoordPolynomial β) (he : M.ev β a ≠ 0) : a ≠ 0 ∧ a⁻¹ ∈ M.CoordPolynomial β := by
  have hV := h.toIsReductionModel
  have hv1 : ∀ γ : S.ComponentPlace, M.v γ.1 a ≤ 1 → M.ev γ a ≠ 0 → M.v γ.1 a = 1 := by
    intro γ hγ hNe
    refine (hV.val_eq_one_iff_reduce_ne_zero hγ).mpr fun h0 => hNe ?_
    unfold ReductionData5.ev
    rw [h0]
    exact (γ.2.val_eq_zero_iff hC (Or.inl rfl)).mpr (Or.inl rfl)
  have e1 := hv1 β ha.2.1 he
  have hEvNe : M.ev (S.other4 β) a ≠ 0 := by
    have := h.node_values_agree hb ha
    unfold ReductionData5.ev at he ⊢
    rwa [← this]
  have e2 := hv1 (S.other4 β) ha.2.2 hEvNe
  have ha0 : a ≠ 0 := by
    rintro rfl
    simp at e1
  refine ⟨ha0, fun x hx => ?_, ?_, ?_⟩
  · have hx0 := ha.1 x hx
    have hValueSpec3 := (h.value β a ha).2 x hx
    have hb1 : b (algebraMap L Ω (β.2.val (M.red β.1 a))) = 1 := hb _ he
    have hxv : b (x.val a) = 1 := by
      rw [← hb1]
      exact Valuation.map_eq_of_sub_lt b (by rw [hb1]; exact hValueSpec3)
    have haVal : x.val a ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hxv
      exact zero_ne_one hxv
    exact x.inv_upperTail_zero hC ha0 ((x.val_ne_zero_iff2 hC ha0 hx0).mp haVal)
  · rw [map_inv₀, e1, inv_one]
  · rw [map_inv₀, e2, inv_one]

end local_rings_facts

theorem local_rings_facts : LocalRingsReduction := by
  intro k L Ω F _ _ _ _ _ _ t hB X b S M hM
  have hC : FunctionFieldInputs := k.saturated_of_lift_base
  have h := k.frame_property_of_model hB X hM
  have hV := h.toIsReductionModel
  have hb : ∀ c : L, c ≠ 0 → b.1 (algebraMap L Ω c) = 1 := fun c hc => b.2.1 c hc
  refine ⟨fun x => ⟨local_rings_facts.mem_place_valuation_subring_iff hC x b.1, ?_, fun c _ => x.algebraMapMem c, ?_⟩,
    fun β => ⟨local_rings_facts.mem_componentValuationSubring_iff hC hV β, ?_, ?_, ?_⟩⟩
  · intro c hc
    rw [local_rings_facts.mem_place_valuation_subring_iff hC x b.1]
    exact ⟨x.ordGe_zero_algebraMap hC.valZero c,
      by rwa [x.valuation_algebraMap_eq_one3 hC.existence3 hC.dualSpan hC.valZero hC.valMul]⟩
  · intro β hx a ha
    have hx0 := ha.1 x hx
    refine ⟨(local_rings_facts.mem_place_valuation_subring_iff hC x b.1 a).mpr ⟨hx0, ?_⟩, (hC.hMemIff Ω F x a).mpr hx0⟩
    have hValueSpec3 := (h.value β a ha).2 x hx
    have hcst : b.1 (algebraMap L Ω (β.2.val (M.red β.1 a))) ≤ 1 := b.valuation_algebra_map_le_one12 _
    calc b.1 (x.val a)
        = b.1 ((x.val a - algebraMap L Ω (β.2.val (M.red β.1 a))) +
            algebraMap L Ω (β.2.val (M.red β.1 a))) := by rw [sub_add_cancel]
      _ ≤ max (b.1 (x.val a - algebraMap L Ω (β.2.val (M.red β.1 a))))
            (b.1 (algebraMap L Ω (β.2.val (M.red β.1 a)))) := Valuation.map_add _ _ _
      _ ≤ 1 := max_le hValueSpec3.le hcst
  · intro c hc
    rw [local_rings_facts.mem_componentValuationSubring_iff hC hV β]
    have hO := M.algebraMap_mem_ring_of_le_one hC hV β hc
    exact ⟨hO.2.1, (h.value β _ hO).1⟩
  · intro a
    constructor
    · intro ha V _ hV'
      exact hV' a ha
    · intro hForall
      refine ⟨fun x hx => (hC.hMemIff Ω F x a).mp (hForall x.R (fun c _ => x.algebraMapMem c)
        fun a' ha' => (hC.hMemIff Ω F x a').mpr (ha'.1 x hx)), ?_, ?_⟩
      · have := hForall (M.v β.1).valuationSubring
          (fun c hc => by rw [Valuation.mem_valuationSubring_iff, hV.ext]; exact hc)
          (fun a' ha' => (Valuation.mem_valuationSubring_iff _ _).mpr ha'.2.1)
        exact (Valuation.mem_valuationSubring_iff _ _).mp this
      · have := hForall (M.v (S.other4 β).1).valuationSubring
          (fun c hc => by rw [Valuation.mem_valuationSubring_iff, hV.ext]; exact hc)
          (fun a' ha' => (Valuation.mem_valuationSubring_iff _ _).mpr ha'.2.2)
        exact (Valuation.mem_valuationSubring_iff _ _).mp this
  · intro a ha
    have hSubset : ∀ a' ∈ M.CoordPolynomial β, a' ∈ componentPlaceValuationSubring M β := fun a' ha' =>
      (local_rings_facts.mem_componentValuationSubring_iff hC hV β a').mpr ⟨ha'.2.1, (h.value β a' ha').1⟩
    refine ⟨hSubset a ha, ?_, ?_, ?_⟩
    · unfold ReductionData5.ev
      exact (h.node_values_agree hb ha).symm
    · intro hinv
      by_cases ha0 : a = 0
      · rw [ha0, inv_zero]
        exact (M.ring hC β).zero_mem
      · obtain ⟨hi1, hInvSpec⟩ := (local_rings_facts.mem_componentValuationSubring_iff hC hV β _).mp hinv
        exact (local_rings_facts.ne_zero_and_inv_mem_of_eval_ne_zero hC h hb ha
          (local_rings_facts.eval_ne_zero_of_regular_inv hC hV ha0 ha.2.1 (h.value β a ha).1 hi1 hInvSpec)).2
    · constructor
      · exact local_rings_facts.ne_zero_and_inv_mem_of_eval_ne_zero hC h hb ha
      · rintro ⟨ha0, hinv⟩
        exact local_rings_facts.eval_ne_zero_of_regular_inv hC hV ha0 ha.2.1 (h.value β a ha).1 hinv.2.1 (h.value β _ hinv).1

end ArithmeticCore.BogomolovMiyaokaYauTheory.ExistsParameterWitness
