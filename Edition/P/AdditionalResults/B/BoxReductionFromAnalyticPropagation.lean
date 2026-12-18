/- Reading edition
Derives the existence of reductions preserving a bounded box of coefficients from the
hypothesis that analytic relations propagate, by unpacking the box data and building the
reduction.
-/

import P.AdditionalResults.B.BoxFiltrationsAndUniformLogExponents
import P.AdditionalResults.P.PowerSeriesPlaceConstruction

set_option autoImplicit false
noncomputable section
namespace UniformBounds2.BoxReductionAssembly
open Set
theorem reduction_box_of_analytic_propagation (binomialMatrix : UniformBounds2.TaylorExpansionProperties) : UniformBounds2.exists_reduction_preserving_box := by
  intro k F K _ _ _ _ _ _ _ _ _ _ _ reducedPoly factorialBoundedForms _ U N ⟨σ, hOneLeITwo, hAlphaLe, z, D, τ, ω, γ₀, ty, hω, f, hf, a0, combinedGens⟩ β κ _ _ _ _ s y hParamBounded tb
  obtain ⟨Ω, L, S, hOmega, iL, frameMap, hFieldEq, hSep, hAlgClosed, hFinite, hEmbed, hWidthBound, hTwoMulDistLe, hFrameEq, hBigradedF, hBigradedQ, ternaryWeights, hScaleLe, O, φ, t, ξ, combined, j, h1, h2, h3, h4, h5, hValArchBounds, h7, hAuxBound, hGrowth, hAux, hEleven, h12, h13, hFour, hPowLe, hSixteenLe, hNumericalBound⟩ :=
    lead_coeff_mem_residue_image (fg_top_trans2 reducedPoly ty.fg) factorialBoundedForms ty.tb hParamBounded tb τ ty.const ((binomialMatrix.1 k F ty.fg σ z D ty.toTranscendenceBasisWithDualDerivations).2 τ ty) ω fun i => (hω i).1
  refine ⟨Ω, L, S, σ, hOmega, iL, frameMap, hOneLeITwo, hAlphaLe, hFieldEq, hSep, hAlgClosed, hFinite, hEmbed, hWidthBound, hTwoMulDistLe, hFrameEq, hBigradedF, hBigradedQ, ternaryWeights, hScaleLe, O, φ, t, z, ξ, combined, j, MvPowerSeries.coeff γ₀ f,
    h1, ty.tb, h2, h3, h4, ⟨h5, h7.2.1, hValArchBounds⟩, h7, hAuxBound, hGrowth, hAux, hEleven, h12, h13, hFour, hPowLe, hSixteenLe, a0, fun γ l => ?_⟩
  obtain ⟨δ, hδ⟩ : ∃ δ, γ₀ = Finsupp.equivFunOnFinite.symm γ + δ := exists_add_of_le fun i => (l i).trans_eq (hω i).2.symm
  obtain ⟨_, ⟨n, u, c, hU, rfl⟩, m⟩ := dropUnit ω (MvPowerSeries.coeff γ₀ f) (filteredSeriesSet τ U) (by
    rintro _ ⟨n, u, c, hU, rfl⟩ i
    refine ⟨_, ⟨n, u, fun l => D i (c l), hU, rfl⟩, fun α => ?_⟩
    simp only [filteredWindow, map_sum, MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_map, ty.shiftDerivation, map_mul, map_add, map_natCast, map_one, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _) δ (Finsupp.equivFunOnFinite.symm γ) ⟨f, hf, by
      rw [← hδ]
      exact ⟨⟨1, one_ne_zero, by rw [Nat.cast_one, one_mul]⟩, combinedGens⟩⟩
  exact hNumericalBound U _ _ n u c hU m
end UniformBounds2.BoxReductionAssembly
