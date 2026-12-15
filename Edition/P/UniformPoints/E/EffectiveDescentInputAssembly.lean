/- Reading edition
Combines the trace height bound with power, intermediate field and descent hypotheses and
effective polynomial relation estimates to establish the required uniform conclusion.
-/

import P.UniformPoints.E.EffectivePointBoundStatements
import P.UniformPoints.E.EffectiveFieldAndRelationDescent
import P.UniformPoints.H.HeightBoundsForBasisChange
import P.UniformPoints.G.GenericPointsInLargeFields
import P.UniformPoints.E.EffectiveIrreducibleComponentCovers
set_option autoImplicit false

noncomputable section
namespace UniformPoints2.EffectiveFieldDescent.Y
open MvPolynomial IntermediateField Set
open Coordinates4 (Qbar)

theorem effective_descent_of_trace_bound (subfield_param_main : UniformPoints2.Y.BoundedSubfieldGenerators) (height_basis_change_of_bounds : UniformPoints2.Y.BoundedGeneralTypePresentation) (pow : UniformBounds2.GenericCompositumExists) (sub : UniformBounds2.GeneralTypeStableUnderBaseChange) (down : UniformBounds2.GeneralTypeDescends) (right_base_of_compatible_forms : ImportedFramework.polynomialClosureProperties) (hExtension32 : ImportedFramework.equivalenceExtension)
    (hTupleBounds3 : ImportedFramework.tupleAndIdealClosureBounds) (ids : ImportedFramework.coordinateSizeAndIdealBounds) : UniformPoints2.Y.GeneralTypeSubfieldOfFiberPower := by
  intro hK wp
  obtain ⟨C₁, hCOnePos, subfield_param_main⟩ := subfield_param_main hK
  obtain ⟨C₂, hCTwoPos, height_basis_change_of_bounds⟩ := height_basis_change_of_bounds
  refine ⟨_, fun _ => le_rfl, fun s => ?_⟩
  intro K ι _ _ _ _ _ N T η n hT hEta hd
  obtain ⟨_, L, _, _, ξ, a', b', W, hξ, -, -, hW, nb, gt⟩ := hd
  have le : W ≤ adjoin K (range ξ) := hW.trans_le (adjoin_aeval_ratios_le ξ a' b')
  clear hW
  obtain ⟨a, ha, a0, rfl⟩ := subfield_param_main s K ι N T η n hT L ξ hξ W le gt
  obtain ⟨B, g, G, hB, hg, hG, hC⟩ := pow_bound_le_counting_bound EffectiveAlgebraicCharts.W.uniform_bound_le_ack_iterate (hCOnePos s)
  obtain ⟨Ω, F, _, _, _, _, _, _, _, _, cl, al, _, e, he, rfl⟩ := base_proof η
  obtain ⟨R, M, _, _, _, _, _, _, _, _, _, _, ρ, j, q, d, t, y, z, θ, ω, w, e', rfl, top, hX, interp, fr, tt, hePrimeChain, c1, c2, tb, analyticToolkit, hAdjoinTop,
    ⟨P, P0, hAvoidance, hParam3⟩, hw, eq, gt', nonzero2⟩ := pre right_base_of_compatible_forms hExtension32 hTupleBounds3 ids down F he hEta n hT hξ ha a0 gt nb hB hg hG
  obtain ⟨r, hrMem, h1, h2, -⟩ := HeightBasisChange.V.lead tb.1 P0 hAvoidance hParam3
  obtain ⟨D, d', u, θ', P', d0, hDegBound, hRealTransIff, hx, p0, hAevalZero, l⟩ := height_basis_change_of_bounds (ImportedFramework.U 3 G + 2) Qbar Ω R F M (Fin d) (Fin (N + 1) ⊕ ι) j q t y ω w e' cl al interp fr
    tt hePrimeChain ⟨c1, tb, analyticToolkit, θ, hAdjoinTop, r.1, fun z => hrMem (Subtype.ext z), HeightBasisChange.V.valuation_mul_height_le_iff.2 ⟨h1, Fin.forall_fin_one.2 h2⟩⟩ c2 hw eq gt' nonzero2
  obtain ⟨ζ, h3, h4, h5⟩ := fin pow sub (fun E _ _ _ => ValuationDerivation.Y.copyIndex Ω K E) he top interp D d0 hRealTransIff (ack_pos 8 _)
    fun L _ _ _ _ => exists_general_type_algebraic_cover wp interp tt hDegBound hRealTransIff hx p0 hAevalZero l L
  exact ⟨_, hC _ (hCTwoPos _), ζ, fun i => (hX _).1 (h3 i), fun x h => h4 x fun i => (hX _).2 (h i), h5⟩
end UniformPoints2.EffectiveFieldDescent.Y
