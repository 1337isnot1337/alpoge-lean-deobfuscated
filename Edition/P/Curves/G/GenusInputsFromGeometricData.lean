/- Reading edition
Combines geometric hypotheses on reduced models, affine charts and degree bounds to supply
the required genus inputs.
-/

import P.Curves.C.CurveArithmeticDependencyAssembly

noncomputable section

namespace ArithmeticCore.SmoothCurveData

open MilnorWood2

theorem genus_inputs_of_geometric_data : GenusInputsOfGeometricData := open CategoryTheory AlgebraicGeometry in by
  intro hReduced hMLe4 hAtlas hMFBound hDEq hEquivCriterion hBase34 hG3 hGBound2 hGAux8 hChainData F _ _ C w O hO
  have : IsDiscreteValuationRing O := (hReduced F C.field w O ∅ C.genus2 hO).1.1
  have hgen : HasRiemannRochGenus F C.field C.genus2 := (hChainData F C).2.2.1
  constructor
  · rintro ⟨𝒳, t, i, hs, hp, hpb⟩
    obtain ⟨-, hint, e, he⟩ := hMFBound F C O 𝒳 t i hs hpb
    have := hint
    have := hp
    have : SmoothOfRelativeDimension 1 t := hDEq F C O 𝒳 t i hs hpb
    obtain ⟨𝒜, h𝒜⟩ := hAtlas O C.field 𝒳 t e (fun a => by rw [he a]; rfl)
    exact (hReduced F C.field w O 𝒜 C.genus2 hO).2 h𝒜 hgen
  · intro hw
    obtain ⟨φ, hφ, hOff2⟩ := hMLe4 F C.field w O C.genus2 hO hgen hw
    have hPhiNonneg : φ ≠ 0 := fun h => hφ (h ▸ isAlgebraic_zero)
    obtain ⟨G⟩ := hBase34 O C.field φ hPhiNonneg
    obtain ⟨hProp, hsmooth⟩ := hG3 O C.field φ G hPhiNonneg
    obtain ⟨G', i', hExtensionRel⟩ := hGBound2 F C.field O φ G hPhiNonneg
    obtain ⟨C', e, he, ⟨f⟩, -⟩ := hGAux8 F C.field φ G' (hChainData F C).1 hφ
    obtain ⟨e2, hESq⟩ := (hEquivCriterion F C C').2 ⟨f.symm⟩
    refine ⟨G.X, G.t, CategoryStruct.comp e2.hom (CategoryStruct.comp e.hom i'),
      hsmooth (fun ψ hψ => (hOff2 ψ hψ).1), hProp (fun ψ hψ => (hOff2 ψ hψ).2), ?_⟩
    have sq : IsPullback (CategoryStruct.comp e2.hom e.hom) C.hom G'.t (CategoryStruct.id _) :=
      IsPullback.of_horiz_isIso ⟨by rw [Category.comp_id, Category.assoc, he, hESq]⟩
    simpa using sq.paste_horiz hExtensionRel

end ArithmeticCore.SmoothCurveData
