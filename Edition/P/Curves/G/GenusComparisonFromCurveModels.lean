/- Reading edition
Combines function field genus theory with curve model hypotheses and differential data to
establish the genus comparison.
-/

import P.Curves.C.CurveArithmeticDependencyAssembly

noncomputable section

namespace ArithmeticCore.SmoothCurveData

open MilnorWood2

theorem genus_comparison_of_model_inputs : GenusComparisonOfModelInputs := by
  intro formHeight2 hPeriod4 hEquivCriterion hBase34 hDensity hChainData F _ _ C
  obtain ⟨hff, hForms, -, -⟩ := hChainData F C
  obtain ⟨hfd, hH⟩ := (formHeight2 F C.field).2 hff
  refine ⟨hForms ▸ hfd, ?_, fun U V hUV => ?_⟩
  · obtain ⟨φ, hφ, -⟩ := hff.1
    obtain ⟨G⟩ := hBase34 F C.field φ hφ.ne_zero
    obtain ⟨C', -, -, ⟨e⟩, U', V', hU', hV', hcov⟩ := hDensity F C.field φ G hff hφ
    obtain ⟨i, -⟩ := (hEquivCriterion F C C').2 ⟨e.symm⟩
    open AlgebraicGeometry in
    refine ⟨i.hom ⁻¹ᵁ U', i.hom ⁻¹ᵁ V', hU'.preimage_of_isIso i.hom,
      hV'.preimage_of_isIso i.hom, ?_⟩
    open AlgebraicGeometry in
    rw [← Scheme.Hom.preimage_sup, hcov, Scheme.Hom.preimage_top]
  · obtain ⟨A, B, hAB, hA, hB, hAB'⟩ := hPeriod4 F C U V hUV
    obtain ⟨h1, h2⟩ := hH A B hAB
    unfold CechQuotient
    rw [hA, hB, hAB']
    refine ⟨h1, ?_⟩
    rw [h2, genus2, hForms]

end ArithmeticCore.SmoothCurveData
