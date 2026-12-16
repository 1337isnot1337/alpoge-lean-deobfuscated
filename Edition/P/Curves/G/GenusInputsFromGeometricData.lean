/- Reading edition
Uses affine atlases and integral closure models to compare the generic fiber with the given curve. Proves
the equivalence between good genus reduction and existence of a smooth proper model over the valuation ring.
-/

import P.Curves.C.CurveArithmeticDependencyAssembly

noncomputable section

namespace ArithmeticCore.SmoothCurveData

open MilnorWood2

theorem genus_inputs_of_geometric_data : GenusInputsOfGeometricData := open CategoryTheory AlgebraicGeometry in by
  intro hReduced hMLe hAtlas hMFBound hDEq hEquivCriterion hBase hG hGBound hGAux hChainData F _ _ C w O hO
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
    obtain ⟨φ, hφ, hPhiSpec⟩ := hMLe F C.field w O C.genus2 hO hgen hw
    have hPhiNe : φ ≠ 0 := fun h => hφ (h ▸ isAlgebraic_zero)
    obtain ⟨G⟩ := hBase O C.field φ hPhiNe
    obtain ⟨hEtale, hsmooth⟩ := hG O C.field φ G hPhiNe
    obtain ⟨G', i', hCover⟩ := hGBound F C.field O φ G hPhiNe
    obtain ⟨C', e, he, ⟨f⟩, -⟩ := hGAux F C.field φ G' (hChainData F C).1 hφ
    obtain ⟨e2, hEquiv⟩ := (hEquivCriterion F C C').2 ⟨f.symm⟩
    refine ⟨G.X, G.t, CategoryStruct.comp e2.hom (CategoryStruct.comp e.hom i'),
      hsmooth (fun ψ hψ => (hPhiSpec ψ hψ).1), hEtale (fun ψ hψ => (hPhiSpec ψ hψ).2), ?_⟩
    have sq : IsPullback (CategoryStruct.comp e2.hom e.hom) C.hom G'.t (CategoryStruct.id _) :=
      IsPullback.of_horiz_isIso ⟨by rw [Category.comp_id, Category.assoc, he, hEquiv]⟩
    simpa using sq.paste_horiz hCover

end ArithmeticCore.SmoothCurveData
