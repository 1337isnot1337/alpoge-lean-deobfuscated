/- Reading edition
Uses properties of an affine graph function to identify fibre points of a cover with
copied coordinate points, deriving a cover statement.
-/

import P.GeometricBounds.W.WeightedExtensionProofDependencies

noncomputable section

namespace ArithmeticCore.MilnorWood2.TensorValuationExtension

open Hyperbolic2 (leviFormCalculus holomorphicMeanValueAndMontel weakHormanderBasicEstimate weylLemmaDbar)

theorem hyperplane_fibre_identification : DeriveSliceTransfer := by
  intro hSetup n X _ U _ C a hp
  have hCopyFiber : ∀ (x : U.Ω) (η : Hyperbolic2.ComplexVec n), C.p x = affineGraph a η →
      (x : X) ∈ (U.slice a).Ω ∧ (U.slice a).p (x : X) = η := by
    intro x η hx
    have h : U.p (x : X) = affineGraph a η := by rw [← hp]; exact hx
    refine ⟨⟨x.2, ?_⟩, ?_⟩
    · rw [h]; simp [affineGraph]
    · show Fin.tail (U.p (x : X)) = η
      rw [h]; simp [affineGraph]
  refine ⟨fun f hf O σ hσ => ?_, fun g g' hg => ?_⟩
  · obtain ⟨hO, -, hc, hCopy⟩ := hσ
    have he : Continuous (affineGraph a) := ((hSetup n a).2.1).continuous
    have hs : (U.slice a).IsLocalSection (affineGraph a ⁻¹' O) (fun η => (σ (affineGraph a η) : X)) := by
      refine ⟨hO.preimage he, ?_, fun η hη => hCopyFiber _ η (hCopy _ hη)⟩
      exact continuous_subtype_val.comp_continuousOn
        (hc.comp he.continuousOn (fun η hη => hη))
    exact hf _ _ hs
  · unfold MeasuredChart.sliceMass BranchedDomain.mass2
    refine MeasureTheory.lintegral_mono fun η => ?_
    have hmem : ∀ x : C.p ⁻¹' {affineGraph a η}, ((x : U.Ω) : X) ∈ (U.slice a).stableLead η := by
      intro x
      obtain ⟨h1, h2⟩ := hCopyFiber (x : U.Ω) η x.2
      exact ⟨h1, h2⟩
    let i : C.p ⁻¹' {affineGraph a η} → (U.slice a).stableLead η := fun x => ⟨((x : U.Ω) : X), hmem x⟩
    have hi : Function.Injective i := by
      intro x y hxy
      simp only [i, Subtype.mk.injEq] at hxy
      exact Subtype.ext (Subtype.ext hxy)
    calc ∑' x : C.p ⁻¹' {affineGraph a η}, g x
        ≤ ∑' x : C.p ⁻¹' {affineGraph a η}, g' (i x : X) := ENNReal.tsum_le_tsum fun x => hg x
      _ ≤ ∑' y : (U.slice a).stableLead η, g' y :=
          ENNReal.tsum_comp_le_tsum_of_injective hi (fun y : (U.slice a).stableLead η => g' y)

end ArithmeticCore.MilnorWood2.TensorValuationExtension
