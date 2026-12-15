/- Reading edition
Lifts finite sets of elements into intermediate subfields, compares ranges under
compatible embeddings, and combines these with the stated inputs to derive tangent frame
and related comparison statements scaled by field degrees.
-/

import P.SurfaceInequalities.I.IndependenceOfDivisorChoice

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.Inter

open Module ValuedFunctionFields IntermediateField
open scoped NNReal Classical Matrix

set_option linter.unusedSectionVars false

variable {L Ω K : Type} [Field L] [Field Ω] [Field K] [Algebra L Ω] [Algebra Ω K] {t : Ω} {x : K}

theorem Sub.lift (C : Sub Ω x) (T : Scheme2 K) (h : ∀ a ∈ T.1, ∃ a', algebraMap C.F K a' = a) :
    ∃ s : T.1 → C.F, (∀ e, algebraMap C.F K (s e) = e) ∧ Finset.univ.image (algebraMap C.F K ∘ s) = T.1 ∧ s ≠ 0 ∧
      localSelection (algebraMap C.F K ∘ s) = Finsupp.single T 1 := by
  choose s hs using h
  obtain ⟨a, ha, h0⟩ := T.2
  have h1 : Finset.univ.image (algebraMap C.F K ∘ fun e : T.1 => s e.1 e.2) = T.1 := by
    ext a
    simp [hs]
  have h2 : (fun e : T.1 => s e.1 e.2) ≠ 0 := Function.ne_iff.2 ⟨⟨a, ha⟩, fun h => h0 (by
    rw [← hs a ha, h]; simp)⟩
  obtain ⟨T', e1, e2⟩ := exists_weight_level_set_eq_single (comp_ring_hom_ne_zero (algebraMap C.F K) h2)
  exact ⟨_, fun e => hs e.1 e.2, h1, h2, by rw [e2, Subtype.ext (e1.trans h1)]⟩

theorem Sub.range_eq_of_image_eq {C C₁ C₂ : Sub Ω x} {j₁ : C₁.F →ₐ[Ω] C.F} {j₂ : C₂.F →ₐ[Ω] C.F}
    (h₁ : ∀ a, algebraMap C.F K (j₁ a) = algebraMap C₁.F K a) (h₂ : ∀ a, algebraMap C.F K (j₂ a) = algebraMap C₂.F K a)
    {ι κ : Type} [Fintype ι] [Fintype κ] {s₁ : ι → C₁.F} {s₂ : κ → C₂.F}
    (h : Finset.univ.image (algebraMap C₁.F K ∘ s₁) = Finset.univ.image (algebraMap C₂.F K ∘ s₂)) :
    Set.range (j₁ ∘ s₁) = Set.range (j₂ ∘ s₂) := by
  ext a
  have := Finset.ext_iff.1 h (algebraMap C.F K a)
  simpa [← h₁, ← h₂] using this

theorem TangentFrame.up (hP : FiniteHyperplaneAvoidance) (hG : GenericGrowthSectionAvoidance) (hI : Indep) (hE : IntersectionScalingUnderExtension) (ht : FunctionFieldBase L t) {C C' : Sub Ω x}
    (hy : Transcendental Ω C.y) {j : C.F →ₐ[Ω] C'.F} (hj : ∀ a, algebraMap C'.F K (j a) = algebraMap C.F K a)
    {ι κ : Type} [Fintype ι] [Fintype κ] {s : ι → C.F} {s' : κ → C.F} {Φ Φ' σ τ} (h1 : ContainsSectionRatios Φ s) (h2 : ContainsSectionRatios Φ s')
    (h3 : ContainsSectionRatios Φ' (j ∘ s)) (h4 : ContainsSectionRatios Φ' (j ∘ s')) (hσ : Good L t Φ s σ) (hτ : Good L t Φ' (j ∘ s) τ) :
    finrank Ω⟮C.y⟯ C.F * intersectionValue L t (j ∘ s') (j ∘ s) τ = finrank Ω⟮C'.y⟯ C'.F * intersectionValue L t s' s σ := by
  have := ht.infinite_base
  obtain ⟨Z, hZSpec, hZBound⟩ := hG L Ω _ t ht ι s h1.1 Φ ∅ h1
  obtain ⟨Z', hZPrimeSpec, hZPrimeBound⟩ := hG L Ω _ t ht ι _ h3.1 Φ' ∅ h3
  obtain ⟨l, hl⟩ := hP L ι (Z ∪ Z') (by simp [hZSpec, hZPrimeSpec])
  have a := (hZBound l fun z hz => hl z (Finset.mem_union_left _ hz)).1
  have a' := (hZPrimeBound l fun z hz => hl z (Finset.mem_union_right _ hz)).1
  obtain ⟨d, -, d1, d2⟩ := hE L Ω _ t ht _ j C.y hy
  rw [show j C.y = C'.y from (algebraMap C'.F K).injective (by rw [hj, C.hy, C'.hy])] at d1
  rw [(hI L Ω _ t ht ι s h1.1 κ s' Φ Φ σ _ h1 h2 h1 h2 hσ).2 a,
    (hI L Ω _ t ht ι _ h3.1 κ _ Φ' Φ' τ _ h3 h4 h3 h4 hτ).2 a',
    show constLinearCombination Ω (j ∘ s) l = j (constLinearCombination Ω s l) by simp [constLinearCombination], (d2 ι s h1.1).2 κ s' _ h2.1 a.1, d1]
  push_cast
  ring

theorem tangentFrame_of_inputs : TangentFrameStep := by
  intro hF hP hG hI hE hIndexJ L Ω K _ _ _ _ _ t x ht hx T' T
  obtain ⟨⟨C₁⟩, hBasis30, hRest25⟩ := hIndexJ Ω K x hx
  obtain ⟨C₀, -, -, hT, -⟩ := hRest25 C₁ C₁ (T.1 ∪ T'.1)
  obtain ⟨s₀, -, a1, a2, -⟩ := C₀.lift T fun a ha => hT a (Finset.mem_union_left _ ha)
  obtain ⟨s₀', -, hFirstLift2, hSecondLift, -⟩ := C₀.lift T' fun a ha => hT a (Finset.mem_union_right _ ha)
  obtain ⟨Φ₀, c1, c2⟩ := exists_common_padded_refinement a2 hSecondLift
  obtain ⟨σ₀, hSigmaSpec, -⟩ := exists_growth_section_avoiding hP hG ht c1 ∅
  refine ⟨intersectionValue L t s₀' s₀ σ₀ / finrank Ω⟮C₀.y⟯ C₀.F, fun C ι κ _ _ s s' Φ σ e e' h1 h2 hσ => ?_⟩
  obtain ⟨C', j₀, j, -, hjSpec, hj⟩ := hRest25 C₀ C ∅
  obtain ⟨Φ', h3, h4⟩ := exists_common_padded_refinement (comp_ring_hom_ne_zero (j : C.F →+* C'.F) h1.1) (comp_ring_hom_ne_zero (j : C.F →+* C'.F) h2.1)
  obtain ⟨τ, hτ, -⟩ := exists_growth_section_avoiding hP hG ht h3 ∅
  obtain ⟨p1, -, hp1Spec, hp1Bound⟩ := (hF L Ω _ t ht ι _ h3.1).2.2.2.2 _ (j₀ ∘ s₀) (Sub.range_eq_of_image_eq hjSpec hj (a1.trans e.symm))
  obtain ⟨poly2, hp2Spec, -, hp2Bound⟩ := (hF L Ω _ t ht κ _ h4.1).2.2.2.2 _ (j₀ ∘ s₀') (Sub.range_eq_of_image_eq hjSpec hj (hFirstLift2.trans e'.symm))
  have u := TangentFrame.up hP hG hI hE ht (hBasis30 C).1 hj h1 h2 h3 h4 hσ hτ
  have u₀ := TangentFrame.up hP hG hI hE ht (hBasis30 C₀).1 hjSpec c1 c2 ((hp1Bound _).1 h3) ((hp2Bound _).1 h4) hSigmaSpec ((hp1Bound _).2 _ hτ)
  have e : intersectionValue L t (j₀ ∘ s₀') (j₀ ∘ s₀) τ = intersectionValue L t (j ∘ s') (j ∘ s) τ := by
    simp only [intersectionValue, sectionDivisor, p1, hp1Spec, poly2, hp2Spec]
    rfl
  have n₀ : (finrank Ω⟮C₀.y⟯ C₀.F : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (hBasis30 C₀).2.ne'
  have n' : (finrank Ω⟮C'.y⟯ C'.F : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (hBasis30 C').2.ne'
  rw [e] at u₀
  rw [← mul_div_assoc, div_eq_iff n₀]
  apply mul_left_cancel₀ n'
  linear_combination (finrank Ω⟮C₀.y⟯ C₀.F : ℝ) * u - (finrank Ω⟮C.y⟯ C.F : ℝ) * u₀

theorem subfield_comparison_of_inputs : PairingSymmetryStep := by
  intro hP hG hI hIndexJ L Ω K _ _ _ _ _ t x ht hx B hB D D'
  obtain ⟨⟨C₁⟩, hBasis30, hRest25⟩ := hIndexJ Ω K x hx
  have key : B = B.flip := by
    ext T' T
    obtain ⟨C, -, -, hT, -⟩ := hRest25 C₁ C₁ (T.1 ∪ T'.1)
    obtain ⟨s, -, a1, a2, -⟩ := C.lift T fun a ha => hT a (Finset.mem_union_left _ ha)
    obtain ⟨s', -, hFirstLift2, hSecondLift, -⟩ := C.lift T' fun a ha => hT a (Finset.mem_union_right _ ha)
    obtain ⟨Φ, c1, c2⟩ := exists_common_padded_refinement a2 hSecondLift
    obtain ⟨σ, hσ, -⟩ := exists_growth_section_avoiding hP hG ht c1 ∅
    obtain ⟨σ', hσ', -⟩ := exists_growth_section_avoiding hP hG ht c2 ∅
    exact mul_left_cancel₀ (Nat.cast_ne_zero.2 (hBasis30 C).2.ne') ((hB T' T C _ _ s s' Φ σ a1 hFirstLift2 c1 c2 hσ).trans
      (((hI L Ω _ t ht _ s a2 _ s' Φ Φ σ σ' c1 c2 c1 c2 hσ).1 hσ').trans
        (hB T T' C _ _ s' s Φ σ' hFirstLift2 a1 c2 c1 hσ').symm))
  exact LinearMap.congr_fun (LinearMap.congr_fun key D) D'

theorem pair_generator_step : FiberDegreeStep := by
  intro k l hF hP hG L Ω K _ _ _ _ _ t x ht hx B hB C ι _ s hs
  have hC := k.saturated_of_lift_base
  have h0 : (![1, algebraMap Ω C.F t] : Fin 2 → C.F) ≠ 0 := Function.ne_iff.2 ⟨0, by simp⟩
  obtain ⟨Φ, c1, c2⟩ := exists_common_padded_refinement hs h0
  obtain ⟨σ, hσ, -⟩ := exists_growth_section_avoiding hP hG ht c1 ∅
  have e := hB.intersectionValue C c1 c2 hσ
  rw [show algebraMap C.F K ∘ ![1, algebraMap Ω C.F t] = ![1, algebraMap Ω K t] by
    ext i; fin_cases i <;> simp [← IsScalarTower.algebraMap_apply]] at e
  have f1 := (hF L Ω _ t ht _ _ h0).1
  have hl : ∀ P : Place5 Ω C.F, low ![1, algebraMap Ω C.F t] P = 0 := fun P => by
    obtain ⟨i, hi, h⟩ := (f1 P).2.2.1
    fin_cases i
    · exact h.symm.trans (P.order_one13 hC.existence3)
    · exact h.symm.trans (hC.valZero Ω _ P t (by simpa using hi))
  have hh : ∀ P : Place5 Ω C.F, negativeFirstMoment L ![1, algebraMap Ω C.F t] t P = 1 := fun P => by
    have : ∀ b : NormalizedPlace L t, localizationAt ![1, algebraMap Ω C.F t] P b.1 = max 1 (b.1 t) := fun b => by
      simp [localizationAt, hl, Finset.univ_fin2, P.val_one2 hC, P.valuation_algebraMap_eq_one3 hC.existence3 hC.dualSpan hC.valZero hC.valMul]
    simp only [negativeFirstMoment, this, (l.baseData15 L Ω t ht).2.1, neg_neg]
  have hz : poleDivisor Ω ![1, algebraMap Ω C.F t] = 0 := Finsupp.ext fun P => by simp [(f1 P).1, hl]
  rw [eval2, e, ← ((hF L Ω _ t ht ι s hs).2.2.2.1 σ hσ.1).1]
  simp [intersectionValue, hh, hz, Divisor2.indexWeight, Finsupp.sum]

end ArithmeticCore.BogomolovMiyaokaYauTheory.Inter
