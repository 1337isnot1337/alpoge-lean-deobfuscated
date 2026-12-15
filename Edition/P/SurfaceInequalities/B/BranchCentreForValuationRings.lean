/- Reading edition
Shows that for each valuation ring in the scaled class of b, some branch point has its
local ring inside that ring, using a dominated branch valuation or a point tail condition.
-/

import P.SurfaceInequalities.V.ValuationAndCurveModelConsequences
import P.SurfaceInequalities.P.ProjectiveLineToolkitInterfaces

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.ExistsParameterWitness

open Module ValuedFunctionFields IntermediateField
open scoped NNReal Classical Matrix

namespace branch_centre_exists

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]

def saturatedSubring (b : Valuation Ω ℝ≥0) (V : ValuationSubring F) (hV : IsUnitBounded b V) :
    ValuationSubring F where
  carrier := {f | ∃ c : Ω, c ≠ 0 ∧ algebraMap Ω F c * f ∈ V}
  mul_mem' := by
    rintro f g ⟨c, hc, hf⟩ ⟨c', hc', hg⟩
    refine ⟨c * c', mul_ne_zero hc hc', ?_⟩
    have e : algebraMap Ω F (c * c') * (f * g) =
        (algebraMap Ω F c * f) * (algebraMap Ω F c' * g) := by
      rw [map_mul]; ring
    rw [e]
    exact mul_mem hf hg
  one_mem' := ⟨1, one_ne_zero, by simp⟩
  add_mem' := by
    have key : ∀ (f g : F) (c c' : Ω), c ≠ 0 → c' ≠ 0 → b c ≤ b c' →
        algebraMap Ω F c * f ∈ V → algebraMap Ω F c' * g ∈ V →
          algebraMap Ω F c * (f + g) ∈ V := by
      intro f g c c' hc hc' hle hf hg
      have hq : algebraMap Ω F (c / c') ∈ V := hV _ (by
        rw [map_div₀]
        exact div_le_one_of_le₀ hle (by positivity))
      have e : algebraMap Ω F (c / c') * algebraMap Ω F c' = algebraMap Ω F c := by
        rw [← map_mul, div_mul_cancel₀ c hc']
      have hg' : algebraMap Ω F c * g ∈ V := by
        rw [← e, mul_assoc]
        exact mul_mem hq hg
      rw [mul_add]
      exact add_mem hf hg'
    rintro f g ⟨c, hc, hf⟩ ⟨c', hc', hg⟩
    rcases le_total (b c) (b c') with hle | hle
    · exact ⟨c, hc, key f g c c' hc hc' hle hf hg⟩
    · refine ⟨c', hc', ?_⟩
      rw [add_comm]
      exact key g f c' c hc' hc hle hg hf
  zero_mem' := ⟨1, one_ne_zero, by simp⟩
  neg_mem' := by
    rintro f ⟨c, hc, hf⟩
    exact ⟨c, hc, by rw [mul_neg]; exact neg_mem hf⟩
  mem_or_inv_mem' := by
    intro f
    rcases V.mem_or_inv_mem f with h | h
    · exact Or.inl ⟨1, one_ne_zero, by simpa using h⟩
    · exact Or.inr ⟨1, one_ne_zero, by simpa using h⟩

def residueValuationSubring {S : NodalConfiguration L} (M : GaussianRayAgreement Ω F S) (i : S.ι) (b : Valuation Ω ℝ≥0)
    (hM : IsReductionModel b M.toReductionData5) (V : ValuationSubring F) (hle : ∀ f ∈ V, M.v i f ≤ 1) :
    ValuationSubring (S.K i) where
  carrier := M.red i '' (V : Set F)
  mul_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨f * g, mul_mem hf hg, hM.addLe i f g (hle f hf) (hle g hg)⟩
  one_mem' := ⟨1, V.one_mem, hM.red_one i⟩
  add_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨f + g, add_mem hf hg, hM.mulLe i f g (hle f hf) (hle g hg)⟩
  zero_mem' := ⟨0, V.zero_mem, hM.reduce_zero5 i⟩
  neg_mem' := by
    rintro _ ⟨f, hf, rfl⟩
    exact ⟨-f, neg_mem hf, hM.reduce_neg2 (hle f hf)⟩
  mem_or_inv_mem' := by
    intro y
    obtain ⟨f, hf1, rfl⟩ := hM.evaluate3 i y
    by_cases h0 : M.red i f = 0
    · exact Or.inl ⟨0, V.zero_mem, by rw [hM.reduce_zero5 i, h0]⟩
    have hWitness : M.v i f = 1 := (hM.val_eq_one_iff_reduce_ne_zero hf1).2 h0
    rcases V.mem_or_inv_mem f with h | h
    · exact Or.inl ⟨f, h, rfl⟩
    · exact Or.inr ⟨f⁻¹, h, hM.red_inv hWitness⟩

variable [IsCurveFunctionField Ω F] {t : Ω}

theorem local_ring_le_of_point_tail (k : GaloisBasis) (h : FunctionFieldBase L t) (X : Frame Ω F) {b : NormalizedPlace L t} {S : NodalConfiguration L}
    {M : GaussianRayAgreement Ω F S} (hM : IsPreModel b.1 M) {V : ValuationSubring F} (hV : IsUnitBounded b.1 V)
    (x : Place5 Ω F) (hx : ∀ g, x.OrderAtLeast3 1 g → g ∈ V) : ∀ a ∈ M.CoordPolynomial (M.sp x), a ∈ V := by
  intro a ha
  have hx0 : x.OrderAtLeast3 0 a := ha.1 x (M.over_sp x)
  have h1 := x.sub_val_upperTail_one k.saturated_of_lift_base hx0
  have hWitness := ((k.frame_property_of_model h X hM).value (M.sp x) a ha).2 x (M.over_sp x)
  have hb : b.1 (x.val a) ≤ 1 := (k.valuation_property_of_scaled_point h b).le_one_of_sub_algebra_map_lt_one hWitness
  have e : a = (a - algebraMap Ω F (x.val a)) + algebraMap Ω F (x.val a) := by ring
  rw [e]
  exact add_mem (hx _ h1) (hV _ hb)

theorem exists_branch_of_dominated_valuation (k : GaloisBasis) (h : FunctionFieldBase L t) (X : Frame Ω F) {b : NormalizedPlace L t} {S : NodalConfiguration L}
    {M : GaussianRayAgreement Ω F S} (hM : IsPreModel b.1 M) {V : ValuationSubring F} (hV : IsUnitBounded b.1 V) (i : S.ι)
    (hle : ∀ f ∈ V, M.v i f ≤ 1) (hlt : ∀ f, M.v i f < 1 → f ∈ V) :
    ∃ β, ∀ a ∈ M.CoordPolynomial β, a ∈ V := by
  have hTow := hM.toIsReductionModel
  have key : ∀ a, M.v i a ≤ 1 → M.red i a ∈ residueValuationSubring M i b.1 hTow V hle → a ∈ V := by
    rintro a ha ⟨f, hf, hfEq⟩
    have hlt' : M.v i (a - f) < 1 := (hTow.red_eq_red_iff ha (hle f hf)).1 hfEq.symm
    have := add_mem (hlt _ hlt') hf
    simpa using this
  by_cases hT : residueValuationSubring M i b.1 hTow V hle = ⊤
  · obtain ⟨P⟩ : Nonempty (Place5 L (S.K i)) := by
      have := k.saturated_of_lift_base.liftExt L (S.K i)
      exact inferInstance
    refine ⟨⟨i, P⟩, fun a ha => key a ha.2.1 ?_⟩
    rw [hT]
    exact ValuationSubring.mem_top _
  · let P : Place5 L (S.K i) := ⟨residueValuationSubring M i b.1 hTow V hle,
      fun c => ⟨_, hV _ ((k.valuation_property_of_scaled_point h b).algebra_map_le_one c), hTow.chartRegular i c⟩, hT⟩
    refine ⟨⟨i, P⟩, fun a ha => key a ha.2.1 ?_⟩
    have h0 := ((k.frame_property_of_model h X hM).value ⟨i, P⟩ a ha).1
    exact (k.saturated_of_lift_base.hMemIff L (S.K i) P _).2 h0

end branch_centre_exists

theorem branch_centre_exists : BranchCentreReduction := by
  intro k hU hR _ L Ω F _ _ _ _ _ _ t h X b S M hM V hV
  by_cases hAlgMem10 : ∀ a : Ω, algebraMap Ω F a ∈ V
  · by_cases hT : V = ⊤
    · obtain ⟨i⟩ := S.pos
      obtain ⟨P⟩ : Nonempty (Place5 L (S.K i)) := by
        have := k.saturated_of_lift_base.liftExt L (S.K i)
        exact inferInstance
      exact ⟨⟨i, P⟩, fun a _ => hT ▸ ValuationSubring.mem_top a⟩
    · let x : Place5 Ω F := ⟨V, hAlgMem10, hT⟩
      refine ⟨M.sp x, branch_centre_exists.local_ring_le_of_point_tail k h X hM hV x fun g hg => ?_⟩
      exact (k.saturated_of_lift_base.hMemIff Ω F x g).2 (x.bounded_mono232 (by norm_num) hg)
  have hiff : ∀ a, algebraMap Ω F a ∈ V ↔ b.1 a ≤ 1 :=
    ((hU L Ω t h F V).2 b hV).resolve_left hAlgMem10
  by_cases hW : branch_centre_exists.saturatedSubring b.1 V hV = ⊤
  · have hExistsSmulMem : ∀ f : F, ∃ c : Ω, c ≠ 0 ∧ c • f ∈ V := fun f => by
      have hf : f ∈ branch_centre_exists.saturatedSubring b.1 V hV := hW ▸ ValuationSubring.mem_top f
      obtain ⟨c, hc, hcf⟩ := hf
      exact ⟨c, hc, by rwa [Algebra.smul_def]⟩
    obtain ⟨w, hw1, hw⟩ := hR L Ω F b.1 (k.valuation_property_of_scaled_point h b) V hiff hExistsSmulMem
    obtain ⟨β, hβ⟩ := hM.centre w hw1
    rcases k.loc.inside L Ω F t h X b S M hM β w hw1 hβ with hw' | hw' | ⟨h1, h2⟩
    · rw [hw'] at hw
      exact branch_centre_exists.exists_branch_of_dominated_valuation k h X hM hV β.1 (fun f hf => (hw f).2 hf) (fun f hf => (hw f).1 hf)
    · rw [hw'] at hw
      exact branch_centre_exists.exists_branch_of_dominated_valuation k h X hM hV (S.other4 β).1 (fun f hf => (hw f).2 hf)
        (fun f hf => (hw f).1 hf)
    · refine ⟨β, fun a ha => ?_⟩
      obtain ⟨e, he, a', ha', a'', ha'', rfl⟩ := (k.loc.split L Ω F t h X b S M hM β).2 a ha
      refine add_mem (add_mem (hV e he) ?_) ?_
      · apply (hw _).1
        rw [map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right' (hβ a' ha')) h1
      · apply (hw _).1
        rw [map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right' (hβ a'' ha'')) h2
  · have hConstantsMem : ∀ c : Ω, algebraMap Ω F c ∈ branch_centre_exists.saturatedSubring b.1 V hV := by
      intro c
      by_cases hc : c = 0
      · rw [hc, map_zero]
        exact (branch_centre_exists.saturatedSubring b.1 V hV).zero_mem
      · refine ⟨c⁻¹, inv_ne_zero hc, ?_⟩
        rw [← map_mul, inv_mul_cancel₀ hc, map_one]
        exact V.one_mem
    let x : Place5 Ω F := ⟨branch_centre_exists.saturatedSubring b.1 V hV, hConstantsMem, hW⟩
    refine ⟨M.sp x, branch_centre_exists.local_ring_le_of_point_tail k h X hM hV x fun g hg => ?_⟩
    by_contra hg'
    have hg0 : g ≠ 0 := fun e => hg' (e ▸ V.zero_mem)
    have hinv : g⁻¹ ∈ V := (V.mem_or_inv_mem g).resolve_left hg'
    have hx : x.OrderAtLeast3 0 g⁻¹ := (k.saturated_of_lift_base.hMemIff Ω F x _).1 ⟨1, one_ne_zero, by simpa using hinv⟩
    rw [x.upperTail_iff_of_ne_zero (inv_ne_zero hg0), x.valuation_order_inv k.saturated_of_lift_base.existence3 hg0] at hx
    rw [x.upperTail_iff_of_ne_zero hg0] at hg
    omega

end ArithmeticCore.BogomolovMiyaokaYauTheory.ExistsParameterWitness
