/- Reading edition
Uses general position choices and a comparison inequality between pairing values to prove
that pairing values are independent of the chosen sections and refinement sets.
-/

import P.SurfaceInequalities.M.MeanValueClosureProperties

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.Inter

open Module ValuedFunctionFields IntermediateField
open scoped NNReal Classical Matrix

set_option linter.unusedSectionVars false

variable {L Ω F ι κ : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [IsCurveFunctionField Ω F] [Fintype ι]
  [Fintype κ] {t : Ω} {s : ι → F} {s' : κ → F} {Φ : Finset F}

theorem exists_growth_section_avoiding (hP : FiniteHyperplaneAvoidance) (hG : GenericGrowthSectionAvoidance) (ht : FunctionFieldBase L t) (hs : ContainsSectionRatios Φ s) (Y : Finset (Place5 Ω F)) :
    ∃ σ, Good L t Φ s σ ∧ ∀ y ∈ Y, sectionDivisor Ω s σ y = 0 := by
  have := ht.infinite_base
  obtain ⟨Z, h0, hZ⟩ := hG L Ω F t ht ι s hs.1 Φ Y hs
  obtain ⟨l, hl⟩ := hP L ι Z h0
  exact ⟨_, hZ l hl⟩

theorem Indep.le (k : GaloisBasis) (hA : SectionGaugeProperties) (hN : SectionGaugeAdmissibility) (hM : Quantitative2) (ht : FunctionFieldBase L t) (hs : ContainsSectionRatios Φ s)
    (hs' : ContainsSectionRatios Φ s') {σ φ : F} (hσ : Good L t Φ s σ) (h0 : φ ≠ 0) (hφ : φ ∈ riemannRochSpace2 Ω (poleDivisor Ω s'))
    (hd : ∀ x, sectionDivisor Ω s' φ x = 0 ∨ sectionDivisor Ω s σ x = 0) : intersectionValue L t s s' φ ≤ intersectionValue L t s' s σ := by
  choose c c1 c2 hcRepr using fun b => (((hA L Ω F t ht κ s' hs'.1 b).2 1).2 φ (by simpa using hφ)).1 h0
  have e := (hM L Ω F t ht ι s hs.1 Unit (fun _ => κ) (fun _ => s') (fun _ => 1) φ σ Φ (sectionDivisor Ω s' φ) c hs
    (fun _ => hs') hσ h0 (by simp [sectionDivisor]) hd (fun b => ⟨c1 b, fun V hV a ha => ?_⟩)
    (by simpa only [c2] using (mean_section_gauge_eq_coeff_degree k hN ht hs'.1 h0 hφ).1)).2
  · simpa [intersectionValue, vectorDegree, c2] using e
  · obtain ⟨i, u, hu, e⟩ := hcRepr b V hV
    rw [e, inv_smul_smul₀ (c1 b)]
    simpa [mul_div_assoc] using mul_mem hu ((ha ()).2 i)

theorem indep_step_holds : IndependenceOfInputs := by
  intro k _ hA hN hM hP hG L Ω F _ _ _ _ _ _ t ht ι _ s _ κ _ s' Φ Φ' σ σ' h1 h2 h3 h4 hσ
  have key : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] {s : ι → F} {s' : κ → F} {Φ Φ' σ σ'}, ContainsSectionRatios Φ s → ContainsSectionRatios Φ s' →
      ContainsSectionRatios Φ' s → ContainsSectionRatios Φ' s' → Good L t Φ s σ → Good L t Φ' s' σ' →
      (∀ y ∈ (sectionDivisor Ω s σ).support, sectionDivisor Ω s' σ' y = 0) → intersectionValue L t s' s σ = intersectionValue L t s s' σ' := by
    intro ι κ _ _ s s' Φ Φ' σ σ' h1 h2 h3 h4 hσ hσ' hd
    have hd' : ∀ x, sectionDivisor Ω s' σ' x = 0 ∨ sectionDivisor Ω s σ x = 0 := fun x =>
      or_iff_not_imp_right.2 fun h => hd x (Finsupp.mem_support_iff.2 h)
    exact le_antisymm (Indep.le k hA hN hM ht h4 h3 hσ' hσ.1 hσ.2.1 fun x => (hd' x).symm)
      (Indep.le k hA hN hM ht h1 h2 hσ hσ'.1 hσ'.2.1 hd')
  have two : ∀ σ', Good L t Φ' s σ' → intersectionValue L t s' s σ = intersectionValue L t s' s σ' := fun σ' hσ' => by
    obtain ⟨τ, hτ, hz⟩ := exists_growth_section_avoiding hP hG ht h2 ((sectionDivisor Ω s σ).support ∪ (sectionDivisor Ω s σ').support)
    exact (key h1 h2 h1 h2 hσ hτ fun y hy => hz y (Finset.mem_union_left _ hy)).trans
      (key h3 h4 h1 h2 hσ' hτ fun y hy => hz y (Finset.mem_union_right _ hy)).symm
  refine ⟨fun hσ' => ?_, two σ'⟩
  obtain ⟨τ, hτ, hz⟩ := exists_growth_section_avoiding hP hG ht h3 (sectionDivisor Ω s' σ').support
  exact (two τ hτ).trans (key h4 h3 h4 h3 hσ' hτ hz).symm

end ArithmeticCore.BogomolovMiyaokaYauTheory.Inter
