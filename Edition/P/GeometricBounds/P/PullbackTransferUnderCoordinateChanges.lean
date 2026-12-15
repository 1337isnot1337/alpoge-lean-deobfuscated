/- Reading edition
Transfers finite covering conditions and regular functions across coordinate changes,
compares pullback holomorphicity and establishes density of the restricted domains.
-/

import P.GeometricBounds.C.ConnectedNonzeroLociAndCoverPreimages
import P.GeometricBounds.R.RegularityTransferAndRootBounds

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace ArithmeticCore.MilnorWood2.ChartCover2
open Hyperbolic2 (ComplexVec normSq2)

namespace CoordinateChangePullbacks
variable {X X' : Type} [TopologicalSpace X] [TopologicalSpace X'] {n d : ℕ} {U V : BranchedDomain X n} {J : X → ℂ} {π : X' → X}

private theorem cover_of_coordinate_change (h : U.IsLeadingScaledAuto V J) (hπ : U.IsCoveringOfDegree π d) : V.IsCoveringOfDegree π d :=
  ⟨hπ.1.mono (omega_subset_of_scaled_auto h), fun x hx => hπ.2 x (omega_subset_of_scaled_auto h hx)⟩

private theorem regular_original_coordinate (h : U.IsLeadingScaledAuto V J) (j : Fin n) : V.IsRegularFunction fun x => U.p x j := by
  have := h.2.2.2.1 _ (regular_eval_proj (U := U) (MvPolynomial.X j))
  simpa only [MvPolynomial.eval_X] using this

theorem holomorphic_pull_iff_of_scaled_auto (sh : BranchedDomainBasicProperties) (co : CoverPullbackProperties) (hU : U.IsFiniteCover) (h : U.IsLeadingScaledAuto V J) (hπ : U.IsCoveringOfDegree π d)
    (f : X' → ℂ) : ((withDomain U V).pull π).IsRegularAlong f ↔ (V.pull π).IsRegularAlong f := by
  have hV := cover_of_coordinate_change h hπ
  have hc : ContinuousOn π (π ⁻¹' V.Ω) := hV.1.continuousOn
  have hs : (V.pull π).Ω ⊆ (U.pull π).Ω := preimage_mono (omega_subset_of_scaled_auto h)
  constructor
  · intro hf
    have hl : IsLocallySectioned (withDomain (U.pull π) (V.pull π)) := by
      refine isLocallySectioned_cutOut sh (co n X X' U π d hU hπ).1 hs fun z hz => ?_
      have hz' : ContinuousWithinAt π (π ⁻¹' U.Ω) z := hπ.1.continuousOn z (hs hz)
      exact hz'.tendsto_nhdsWithin (fun _ hy => hy) (autoDomain_mem_nhdsWithin sh hU h hz)
    exact holomorphic_of_holomorphic_coords hl rfl (fun j => holomorphic_pull hc (regular_original_coordinate h j).1) hf
  · intro hf
    exact holomorphic_of_holomorphic_coords (isLocallySectioned_of_finiteCover sh (co n X X' V π d h.1 hV).1) rfl
      (fun j => holomorphic_pull (W := withDomain U V) hc (holomorphic_auto_coord h j)) hf

theorem regular_pull_of_coordinate_change (sh : BranchedDomainBasicProperties) (co : CoverPullbackProperties) (hU : U.IsFiniteCover) (h : U.IsLeadingScaledAuto V J) (hπ : U.IsCoveringOfDegree π d)
    {f : X' → ℂ} (hf : (U.pull π).IsRegularFunction f) : (V.pull π).IsRegularFunction f := by
  have hV := cover_of_coordinate_change h hπ
  have hs : (V.pull π).Ω ⊆ (U.pull π).Ω := preimage_mono (omega_subset_of_scaled_auto h)
  have hm := (co n X X' V π d h.1 hV).2.2.2.1
  refine regular_restrict_of_inverse_regular hs (fun z hz => hU.2.1 _ (hs hz)) (fun j => hm _ (regular_original_coordinate h j))
    (hm _ (h.2.2.2.1 _ (regular_inv_discriminant hU.2.1))) hf ((holomorphic_pull_iff_of_scaled_auto sh co hU h hπ f).1 ?_)
  exact holomorphic_cutOut hs hf.1

end CoordinateChangePullbacks

theorem coordinate_change_transfer_reduction : CoordinateTransferFromCoverFacts := by
  intro _ hsDim sh co _ n X _ U V J hU h
  have hd := subset_closure_autoDomain sh hU h
  refine ⟨⟨h.1, h.2.1, ?_⟩, hd, fun X' _ π d hπ => ⟨CoordinateChangePullbacks.cover_of_coordinate_change h hπ,
    CoordinateChangePullbacks.preimage_subset_closure_preimage hπ.1 hd, CoordinateChangePullbacks.holomorphic_pull_iff_of_scaled_auto sh co hU.1 h hπ,
    fun _ hf => CoordinateChangePullbacks.regular_pull_of_coordinate_change sh co hU.1 h hπ hf⟩⟩
  obtain ⟨x, hx⟩ := h.2.1
  obtain ⟨g, hg, hgEq, -⟩ := h.2.2.1
  rw [hgEq] at hx ⊢
  exact CoordinateChangePullbacks.isPreconnected_holomorphic_ne_zero hsDim sh hU hg.1 ⟨x, hx⟩

end ArithmeticCore.MilnorWood2.ChartCover2
