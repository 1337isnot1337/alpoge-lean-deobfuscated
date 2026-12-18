/- Reading edition
Use the given correspondence between rational points and places to obtain local Laurent expansions in both
directions. Identify functions regular away from a point with the regular functions on its complement.
-/

import P.Curves.C.CurveArithmeticDependencyAssembly

noncomputable section

namespace ArithmeticCore.SmoothCurveData

open MilnorWood2

namespace LocalExpansionsExist

theorem valuation_subring_ne_top_of_mem {k K : Type} [Field k] [Field K] [Algebra k K] (h : IsOneVariableFunctionField k K)
    (P : ValuationSubring K) (hP : P ∈ rationalValuationRings k K) : P ≠ ⊤ := by
  obtain ⟨t, ht, -⟩ := h
  rintro rfl
  obtain ⟨c, hc⟩ := hP.2 t (ValuationSubring.mem_top t)
  have h0 : t - algebraMap k K c = 0 := by
    by_contra hNonzero
    have hu : IsUnit
        (⟨t - algebraMap k K c, ValuationSubring.mem_top _⟩ : (⊤ : ValuationSubring K)) :=
      isUnit_iff_exists_inv.2 ⟨⟨(t - algebraMap k K c)⁻¹, ValuationSubring.mem_top _⟩,
        Subtype.ext (mul_inv_cancel₀ hNonzero)⟩
    have h1 := ((⊤ : ValuationSubring K).valuation_eq_one_iff _).1 hu
    exact (ne_of_lt hc) h1
  rw [sub_eq_zero] at h0
  exact ht (h0 ▸ isAlgebraic_algebraMap c)

theorem eq_of_le_of_coatom_of_ne_top {K : Type} [Field K] (P Q : ValuationSubring K) (hQ : Q ≠ ⊤)
    (hP : P ≠ ⊤ → IsCoatom P) (hle : P ≤ Q) : P = Q := by
  by_cases htop : P = ⊤
  · rw [htop] at hle
    exact absurd (top_le_iff.1 hle) hQ
  · by_contra hNonzero
    exact hQ ((hP htop).2 Q (lt_of_le_of_ne hle hNonzero))

end LocalExpansionsExist

theorem rational_valuation_correspondence : CurveModelsOfIndependentSections := by
  intro hPl hPIn hSections hExtAux hEquivExists F _ _ C
  obtain ⟨e, he⟩ := hEquivExists F C
  obtain ⟨hExt, e', hEquivSpec⟩ := hExtAux F C
  obtain ⟨-, -, -, hW⟩ := hPl F C.field hExt
  have hNonzero : ∀ x : C.RationalPoint2, (e x).1 ≠ ⊤ := fun x => LocalExpansionsExist.valuation_subring_ne_top_of_mem hExt _ (e x).2
  have hMemIff : ∀ (x : C.RationalPoint2) (f : C.field), f ∈ (e x).1 ↔ f ∈ localRing2 x.centre2 := by
    intro x f
    rw [← he x, ValuationSubring.mem_toSubring]
  refine ⟨fun x => ?_, fun j hj => ?_, fun x => ?_⟩
  · obtain ⟨j, hj1, hj2⟩ := (hPIn F C.field).1 (e x).1 (e x).2 ((hW _ (e x).2.1).1 (hNonzero x)).1
    exact ⟨j, hj1, fun f => (hj2 f).trans (hMemIff x f)⟩
  · obtain ⟨P, hP, hj2⟩ := (hPIn F C.field).2 j
    refine ⟨e.symm ⟨P, hP⟩, hj, fun f => (hj2 f).trans ?_⟩
    have := hMemIff (e.symm ⟨P, hP⟩) f
    rwa [Equiv.apply_symm_apply] at this
  · set y := x.centre2 with hyDef2
    have hy : (e' y).1 = (e x).1 :=
      ValuationSubring.toSubring_injective ((hEquivSpec y).1.trans (he x).symm)
    obtain ⟨hclosed, hgen⟩ := (hEquivSpec y).2 (hy ▸ hNonzero x)
    let U : C.X.Opens := ⟨{y}ᶜ, hclosed.isOpen_compl⟩
    refine ⟨U, rfl, fun j hj => ?_⟩
    have hgU : genericPoint C.X ∈ U := by
      show genericPoint C.X ∈ ({y}ᶜ : Set C.X)
      exact fun h => hgen (Set.mem_singleton_iff.1 h).symm
    obtain ⟨hconst, hSecProp, -⟩ := hSections F C.X C.hom U hgU
    have hValRingProp : ∀ P : ValuationSubring C.field, (∀ a, algebraMap F C.field a ∈ P) →
        ((∃ w ∈ P, (j w).order < 0) ↔ P ≠ (e x).1) := by
      intro P hP
      constructor
      · rintro ⟨w, hw, hlt⟩ rfl
        exact absurd ((hj.2 w).2 ((hMemIff x w).1 hw)) (not_le.2 hlt)
      · intro hPx
        by_contra hno
        simp only [not_exists, not_and, not_lt] at hno
        refine hPx (LocalExpansionsExist.eq_of_le_of_coatom_of_ne_top P _ (hNonzero x) (fun h => ((hW P hP).1 h).2) ?_)
        intro w hw
        exact (hMemIff x w).2 ((hj.2 w).1 (hno w hw))
    have hcoe : ∀ f, f ∈ regularFunctions U ↔ ∀ P : ValuationSubring C.field,
        (∀ a, algebraMap F C.field a ∈ P) → (∃ w ∈ P, (j w).order < 0) → f ∈ P := by
      intro f
      rw [hSecProp]
      constructor
      · intro hf P hP hPCond
        have hz : e'.symm ⟨P, hP⟩ ∈ U := by
          show e'.symm ⟨P, hP⟩ ∈ ({y}ᶜ : Set C.X)
          intro h
          rw [Set.mem_singleton_iff] at h
          apply (hValRingProp P hP).1 hPCond
          have := congrArg (fun z => (e' z).1) h
          simpa [hy] using this
        have := hf _ hz
        rw [← (hEquivSpec (e'.symm ⟨P, hP⟩)).1, Equiv.apply_symm_apply] at this
        exact (ValuationSubring.mem_toSubring _ _).1 this
      · intro hf z hz
        rw [← (hEquivSpec z).1, ValuationSubring.mem_toSubring]
        refine hf _ (e' z).2 ((hValRingProp _ (e' z).2).2 ?_)
        intro h
        apply hz
        show z ∈ ({y} : Set C.X)
        rw [Set.mem_singleton_iff]
        exact e'.injective (Subtype.ext (h.trans hy.symm))
    let T : Subalgebra F C.field :=
      { carrier := regularFunctions U
        mul_mem' := fun {a b} ha hb =>
          (hSecProp _).2 fun z hz => mul_mem ((hSecProp a).1 ha z hz) ((hSecProp b).1 hb z hz)
        one_mem' := (hSecProp _).2 fun z _ => one_mem _
        add_mem' := fun {a b} ha hb =>
          (hSecProp _).2 fun z hz => add_mem ((hSecProp a).1 ha z hz) ((hSecProp b).1 hb z hz)
        zero_mem' := (hSecProp _).2 fun z _ => zero_mem _
        algebraMap_mem' := fun r => hconst r }
    have hSetEq : {f | ∀ P : ValuationSubring C.field, (∀ a, algebraMap F C.field a ∈ P) →
        (∃ y ∈ P, (j y).order < 0) → f ∈ P} = (T : Set C.field) :=
      Set.ext fun f => (hcoe f).symm
    unfold regularOff2
    rw [hSetEq, Algebra.adjoin_image, Algebra.adjoin_eq, Subalgebra.coe_map]
    rfl

end ArithmeticCore.SmoothCurveData
