/- Reading edition
Characterizes order conditions at places through vanishing and uniformizers, then shows
these conditions, values, and canonical-divisor vanishing are uniformly definable across
families of curves under assumed definability axioms.
-/

import P.Vojta.P.PlaceOrderArithmetic
noncomputable section
namespace ArithmeticCore.Vojta.ZeroDivisorSums
open ValuedFunctionFields
set_option linter.unusedSectionVars false

theorem two_mul_add_one_shiftChain {P : Type} [HasSize P] {g : P → ℕ} (tg : ShiftChainCondition g) : ShiftChainCondition fun π => 2 * g π + 1 :=
  ((ShiftChainCondition.const 2).mul tg).add (.const 1)

theorem definable_exists_place (pb : DefinablePlaces) {Γ : GaussianRayAgreement} {C : ∀ π, Γ.X π → PlaneCurveField}
    {R : ∀ π x, Place5 ℂ (C π x).K → Prop} (hc : UniformlyFilteredDefinable Γ C)
    (hR : ∀ (Γ' : GaussianRayAgreement) (ρ : Hom Γ' Γ) Q, definablePlaceFamily Γ' (ρ.pullback5 C) Q →
      UniformlyDefinable Γ' fun π x => R (ρ.par π) (ρ.pt x) (Q π x)) : UniformlyDefinable Γ fun π x => ∃ Q, R π x Q := by
  refine UniformlyDefinable.congr (pb.ex (W := fun _ => Unit) (R := fun π x Q => R π x (Q ())) hc (IsAdmissible8.const Unit)
    fun Γ' ρ Q hQ => hR Γ' ρ _ (hQ.pullback4 (Hom.identity4 Γ') fun _ => ())) fun π x => ?_
  exact ⟨fun ⟨Q, h⟩ => ⟨fun _ => Q, h⟩, fun ⟨Q, h⟩ => ⟨_, h⟩⟩

theorem definable_forall_place (dl : DefinableLogic) (pb : DefinablePlaces) {Γ : GaussianRayAgreement} {C : ∀ π, Γ.X π → PlaneCurveField}
    {R : ∀ π x, Place5 ℂ (C π x).K → Prop} (hc : UniformlyFilteredDefinable Γ C)
    (hR : ∀ (Γ' : GaussianRayAgreement) (ρ : Hom Γ' Γ) Q, definablePlaceFamily Γ' (ρ.pullback5 C) Q →
      UniformlyDefinable Γ' fun π x => R (ρ.par π) (ρ.pt x) (Q π x)) : UniformlyDefinable Γ fun π x => ∀ Q, R π x Q :=
  UniformlyDefinable.congr (dl.not (definable_exists_place pb (R := fun π x Q => ¬R π x Q) hc fun Γ' ρ Q hQ => dl.not (hR Γ' ρ Q hQ)))
    fun _ _ => not_exists_not.symm

theorem definable_place_eq (fd : frameDifferentialAxiomsHold) (dl : DefinableLogic) (kl : DefinableFieldArithmetic) (pb : DefinablePlaces) {Γ : GaussianRayAgreement}
    {C : ∀ π, Γ.X π → PlaneCurveField} {Q Q' : ∀ π x, Place5 ℂ (C π x).K} (hc : UniformlyFilteredDefinable Γ C) (hQ : definablePlaceFamily Γ C Q)
    (hQ' : definablePlaceFamily Γ C Q') : UniformlyDefinable Γ fun π x => Q π x = Q' π x := by
  obtain ⟨g, tg, hg⟩ := kl.inverse4 hc
  refine UniformlyDefinable.congr (kl.existsScalar (R := fun π x f => (Q π x).OrderAtLeast3 1 f → (Q' π x).OrderAtLeast3 1 f) (fun π => g π + 1) hc
    (tg.add (.const 1)) ?_ fun Γ' ρ f hf => dl.imp (pb.zero (hc.pull ρ) (hQ.pull ρ) hf)
      (pb.zero (hc.pull ρ) (hQ'.pull ρ) hf)) fun π x => ?_
  · intro π x h
    obtain ⟨hQMem24, hSingleAux, hUnique10⟩ := (fd ℂ (C π x).K).single (Q π x)
    have e : Q' π x = Q π x :=
      (hUnique10 _).1 (h hQMem24 (hSingleAux.trans (Nat.add_le_add_right (hg π x) 1)) ((hUnique10 _).2 rfl))
    exact fun f hf => e ▸ hf
  · constructor
    · intro e f hf
      exact e ▸ hf
    · intro h
      obtain ⟨hQMem24, -, hUnique10⟩ := (fd ℂ (C π x).K).single (Q π x)
      exact ((hUnique10 _).1 (h hQMem24 ((hUnique10 _).2 rfl))).symm

section
variable {K : Type} [Field K] [Algebra ℂ K] [IsCurveFunctionField ℂ K]

theorem ge_zero_iff_exists_const_sub_ge_one (L : FunctionFieldInputs) (P : Place5 ℂ K) (f : K) :
    P.OrderAtLeast3 0 f ↔ ∃ c : ℂ, P.OrderAtLeast3 1 (f - algebraMap ℂ K c) := by
  constructor
  · intro h
    exact ⟨_, L.valMul ℂ K P f h⟩
  · rintro ⟨c, hc⟩
    have h1 : P.OrderAtLeast3 0 (algebraMap ℂ K c) := by
      by_cases c0 : c = 0
      · left
        simp [c0]
      · exact Or.inr (order_algebra_map2 L P c0).ge
    have := bounded_add8 L P (upper_tail_of_le P (by norm_num) hc) h1
    rwa [sub_add_cancel] at this

theorem eq_val_iff_upper_tail_or_pole (L : FunctionFieldInputs) (P : Place5 ℂ K) (f : K) (a : ℂ) :
    a = P.val f ↔ P.OrderAtLeast3 1 (f - algebraMap ℂ K a) ∨ (¬P.OrderAtLeast3 0 f ∧ a = 0) := by
  constructor
  · rintro rfl
    by_cases h : P.OrderAtLeast3 0 f
    · exact Or.inl (L.valMul ℂ K P f h)
    · refine Or.inr ⟨h, ?_⟩
      unfold Place5.val
      rw [dif_neg]
      exact fun hc => h ((ge_zero_iff_exists_const_sub_ge_one L P f).2 hc)
  · rintro (h | ⟨h, rfl⟩)
    · have h0 : P.OrderAtLeast3 0 f := (ge_zero_iff_exists_const_sub_ge_one L P f).2 ⟨a, h⟩
      have hLProp := L.valMul ℂ K P f h0
      have := upper_tail_sub L P hLProp h
      rw [sub_sub_sub_cancel_left, ← map_sub] at this
      by_contra hNonzero
      exact not_ge_one_algebraMap L P (sub_ne_zero.2 hNonzero) this
    · unfold Place5.val
      rw [dif_neg]
      exact fun hc => h ((ge_zero_iff_exists_const_sub_ge_one L P f).2 hc)

theorem order_le_one_of_divides (L : FunctionFieldInputs) (P : Place5 ℂ K) {u t : K} (hu : u ≠ 0) (ht : P.order3 t = 1)
    (h : P.OrderAtLeast3 1 t → P.OrderAtLeast3 0 (t / u)) : P.order3 u ≤ 1 := by
  have hNeZero77 := ne_zero_of_order_eq_one2 P ht
  have h1 := h (Or.inr ht.ge)
  rw [upper_tail_iff_le_order P (div_ne_zero hNeZero77 hu), order_div8 L P hNeZero77 hu, ht] at h1
  omega

theorem ge_zero_div_of_order_le_one (L : FunctionFieldInputs) (P : Place5 ℂ K) {u : K} (hu : u ≠ 0) (h : P.order3 u ≤ 1) (f : K)
    (hf : P.OrderAtLeast3 1 f) : P.OrderAtLeast3 0 (f / u) := by
  by_cases hQMem24 : f = 0
  · left
    simp [hQMem24]
  · rw [upper_tail_iff_le_order P hQMem24] at hf
    rw [upper_tail_iff_le_order P (div_ne_zero hQMem24 hu), order_div8 L P hQMem24 hu]
    omega

theorem order_eq_one_iff2 (L : FunctionFieldInputs) (P : Place5 ℂ K) (u : K) :
    P.order3 u = 1 ↔ u ≠ 0 ∧ P.OrderAtLeast3 1 u ∧ ∀ f, P.OrderAtLeast3 1 f → P.OrderAtLeast3 0 (f / u) := by
  constructor
  · intro h
    have hu := ne_zero_of_order_eq_one2 P h
    exact ⟨hu, Or.inr h.ge, ge_zero_div_of_order_le_one L P hu h.le⟩
  · rintro ⟨hu, h1, h2⟩
    obtain ⟨t, ht⟩ := L.valNeZero ℂ K P
    have := order_le_one_of_divides L P hu ht (h2 t)
    rw [upper_tail_iff_le_order P hu] at h1
    omega

theorem ge_iff_div_uniformizer_pow (L : FunctionFieldInputs) (P : Place5 ℂ K) {t : K} (ht : P.order3 t = 1) (n : ℤ) (f : K) :
    P.OrderAtLeast3 n f ↔ P.OrderAtLeast3 0 (f / t ^ n) := by
  have hNeZero77 := ne_zero_of_order_eq_one2 P ht
  by_cases hQMem24 : f = 0
  · simp [hQMem24, Place5.OrderAtLeast3]
  · have hp : t ^ n ≠ 0 := zpow_ne_zero _ hNeZero77
    rw [upper_tail_iff_le_order P hQMem24, upper_tail_iff_le_order P (div_ne_zero hQMem24 hp), order_div8 L P hQMem24 hp, order_zpow2 L P hNeZero77, ht]
    omega

theorem upper_tail_iff_exists_uniformizer (L : FunctionFieldInputs) (P : Place5 ℂ K) (n : ℤ) (f : K) :
    P.OrderAtLeast3 n f ↔ ∃ t, P.order3 t = 1 ∧ P.OrderAtLeast3 0 (f / t ^ n) := by
  constructor
  · intro h
    obtain ⟨t, ht⟩ := L.valNeZero ℂ K P
    exact ⟨t, ht, (ge_iff_div_uniformizer_pow L P ht n f).1 h⟩
  · rintro ⟨t, ht, h⟩
    exact (ge_iff_div_uniformizer_pow L P ht n f).2 h

theorem order_eq_zero_iff (P : Place5 ℂ K) (f : K) : P.order3 f = 0 ↔ f = 0 ∨ (P.OrderAtLeast3 0 f ∧ ¬P.OrderAtLeast3 1 f) := by
  by_cases hQMem24 : f = 0
  · simp [hQMem24, order_zero7]
  · rw [upper_tail_iff_le_order P hQMem24, upper_tail_iff_le_order P hQMem24]
    simp only [hQMem24, false_or]
    constructor <;> intro h <;> omega

theorem frame_K_eq_zero_iff (L : FunctionFieldInputs) (X : Frame ℂ K) (P : Place5 ℂ K) :
    X.K P = 0 ↔ ∃ u, P.order3 u = 1 ∧ P.order3 (X.D u) = 0 := by
  constructor
  · intro h
    obtain ⟨u, hu⟩ := L.valNeZero ℂ K P
    have := L.valSub2 ℂ K X P u hu
    exact ⟨u, hu, by omega⟩
  · rintro ⟨u, hu, h⟩
    rw [L.valSub2 ℂ K X P u hu, h, neg_zero]

end

variable {Γ : GaussianRayAgreement} {C : ∀ π, Γ.X π → PlaneCurveField} {Q : ∀ π x, Place5 ℂ (C π x).K} {φ : ∀ π x, (C π x).K}

theorem definable_ge_zero (L : FunctionFieldInputs) (dl : DefinableLogic) (kl : DefinableFieldArithmetic) (pb : DefinablePlaces) (hc : UniformlyFilteredDefinable Γ C) (hQ : definablePlaceFamily Γ C Q) (hφ : definableFunctionFamily Γ C φ) :
    UniformlyDefinable Γ fun π x => (Q π x).OrderAtLeast3 0 (φ π x) := by
  refine UniformlyDefinable.congr ?_ fun π x => ge_zero_iff_exists_const_sub_ge_one L (Q π x) (φ π x)
  exact dl.forallScalar fun Γ' ρ a ha => pb.zero (hc.pull ρ) (hQ.pull ρ)
    (kl.sub (hc.pull ρ) (hφ.pull ρ) (kl.const (hc.pull ρ) ha))

theorem definable_val (L : FunctionFieldInputs) (dl : DefinableLogic) (complexFns : DefinableComplexFunctions) (kl : DefinableFieldArithmetic) (pb : DefinablePlaces) (hc : UniformlyFilteredDefinable Γ C) (hQ : definablePlaceFamily Γ C Q) (hφ : definableFunctionFamily Γ C φ) :
    IsDefinableValue Γ fun π x => (Q π x).val (φ π x) := by
  refine complexFns.graph fun Γ' ρ a ha => ?_
  have hc' := hc.pull ρ
  refine UniformlyDefinable.congr ?_ fun π x => eq_val_iff_upper_tail_or_pole L _ _ _
  exact dl.or (pb.zero hc' (hQ.pull ρ) (kl.sub hc' (hφ.pull ρ) (kl.const hc' ha)))
    (dl.and (dl.not (definable_ge_zero L dl kl pb hc' (hQ.pull ρ) (hφ.pull ρ))) (complexFns.eq ha complexFns.zero))

theorem definable_order_eq_one (L : FunctionFieldInputs) (dl : DefinableLogic) (fd : frameDifferentialAxiomsHold) (kl : DefinableFieldArithmetic) (pb : DefinablePlaces) (hc : UniformlyFilteredDefinable Γ C) (hQ : definablePlaceFamily Γ C Q) (hφ : definableFunctionFamily Γ C φ) :
    UniformlyDefinable Γ fun π x => (Q π x).order3 (φ π x) = 1 := by
  obtain ⟨g, tg, hg⟩ := kl.inverse4 hc
  refine UniformlyDefinable.congr ?_ fun π x => order_eq_one_iff2 L (Q π x) (φ π x)
  refine dl.and (dl.not (kl.eq hc hφ (kl.zero hc))) (dl.and (pb.zero hc hQ hφ) ?_)
  refine kl.existsScalar (fun π => 2 * g π + 1) hc (two_mul_add_one_shiftChain tg) ?_ fun Γ' ρ f hf =>
    dl.imp (pb.zero (hc.pull ρ) (hQ.pull ρ) hf)
      (definable_ge_zero L dl kl pb (hc.pull ρ) (hQ.pull ρ) (kl.div (hc.pull ρ) hf (hφ.pull ρ)))
  intro π x h
  by_cases hu : φ π x = 0
  · intro f _
    rw [hu, div_zero]
    exact upper_tail_zero _ _
  · obtain ⟨t, htd, ht⟩ := (fd ℂ (C π x).K).param (Q π x)
    exact ge_zero_div_of_order_le_one L _ hu (order_le_one_of_divides L _ hu ht (h t (htd.trans (by have := hg π x; omega))))

theorem definable_ge_family (L : FunctionFieldInputs) (dl : DefinableLogic) (fd : frameDifferentialAxiomsHold) (kl : DefinableFieldArithmetic) (pb : DefinablePlaces) {n : Γ.P → ℤ} (hc : UniformlyFilteredDefinable Γ C) (hExpIntegral : ShiftChainCondition n) (hQ : definablePlaceFamily Γ C Q) (hφ : definableFunctionFamily Γ C φ) :
    UniformlyDefinable Γ fun π x => (Q π x).OrderAtLeast3 (n π) (φ π x) := by
  obtain ⟨g, tg, hg⟩ := kl.inverse4 hc
  refine UniformlyDefinable.congr ?_ fun π x => upper_tail_iff_exists_uniformizer L (Q π x) (n π) (φ π x)
  refine kl.forallScalar (fun π => 2 * g π + 1) hc (two_mul_add_one_shiftChain tg) ?_ fun Γ' ρ t ht =>
    dl.and (definable_order_eq_one L dl fd kl pb (hc.pull ρ) (hQ.pull ρ) ht)
      (definable_ge_zero L dl kl pb (hc.pull ρ) (hQ.pull ρ)
        (kl.div (hc.pull ρ) (hφ.pull ρ) (kl.zpow (hc.pull ρ) ht (hExpIntegral.comp ρ.components2))))
  rintro π x t ⟨ht, h⟩
  obtain ⟨t', htd, ht'⟩ := (fd ℂ (C π x).K).param (Q π x)
  exact ⟨t', htd.trans (by have := hg π x; omega), ht', (ge_iff_div_uniformizer_pow L _ ht' _ _).1 ((ge_iff_div_uniformizer_pow L _ ht _ _).2 h)⟩

theorem definable_order_eq_zero (L : FunctionFieldInputs) (dl : DefinableLogic) (kl : DefinableFieldArithmetic) (pb : DefinablePlaces) (hc : UniformlyFilteredDefinable Γ C) (hQ : definablePlaceFamily Γ C Q) (hφ : definableFunctionFamily Γ C φ) :
    UniformlyDefinable Γ fun π x => (Q π x).order3 (φ π x) = 0 := by
  refine UniformlyDefinable.congr ?_ fun π x => order_eq_zero_iff (Q π x) (φ π x)
  exact dl.or (kl.eq hc hφ (kl.zero hc))
    (dl.and (definable_ge_zero L dl kl pb hc hQ hφ) (dl.not (pb.zero hc hQ hφ)))

theorem definable_frame_K_eq_zero (L : FunctionFieldInputs) (dl : DefinableLogic) (fd : frameDifferentialAxiomsHold) (kl : DefinableFieldArithmetic) (pb : DefinablePlaces) {X : ∀ π x, Frame ℂ (C π x).K} (hc : UniformlyFilteredDefinable Γ C) (hX : definableFunctionFamily Γ C fun π x => (X π x).x)
    (hQ : definablePlaceFamily Γ C Q) : UniformlyDefinable Γ fun π x => (X π x).K (Q π x) = 0 := by
  obtain ⟨g, tg, hg⟩ := kl.inverse4 hc
  refine UniformlyDefinable.congr ?_ fun π x => frame_K_eq_zero_iff L (X π x) (Q π x)
  refine kl.forallScalar (fun π => 2 * g π + 1) hc (two_mul_add_one_shiftChain tg) ?_ fun Γ' ρ u hu =>
    dl.and (definable_order_eq_one L dl fd kl pb (hc.pull ρ) (hQ.pull ρ) hu)
      (definable_order_eq_zero L dl kl pb (hc.pull ρ) (hQ.pull ρ) (kl.exists_dualising_nodal_derivation2 (hc.pull ρ) (hX.pull ρ) hu))
  rintro π x u ⟨hu, h⟩
  obtain ⟨t, htd, ht⟩ := (fd ℂ (C π x).K).param (Q π x)
  have e1 := L.valSub2 ℂ _ (X π x) (Q π x) u hu
  have e2 := L.valSub2 ℂ _ (X π x) (Q π x) t ht
  exact ⟨t, htd.trans (by have := hg π x; omega), ht, by omega⟩

end ArithmeticCore.Vojta.ZeroDivisorSums
