/- Reading edition
Combines three auxiliary results with point evaluation properties, Taylor and Hankel
identities and function arithmetic estimates to derive specialization bounds.
-/

module
public import P.Consequences.L.LocalBoundsPipelineStatements
public import P.Consequences.T.TracePairingAndDerivationVanishing
public import P.Consequences.C.CurvePointHeightAndCountingEstimates
public import P.Consequences.N.NonarchimedeanHankelCoefficientBounds

@[expose] public section

noncomputable section
namespace ArithmeticResults.Curves2

private theorem specialization_bounds_of_aux_inputs : IntegralityReductionAssembly := by
  intro hLiftStep hLiftAux21 hFlow hV _ G G' hLift2 hComparison2 F K _ _ _ _ 𝓑 P₀ y g H q P z hS hPl hN hE
  obtain ⟨S, hcard, hSSpec, hint⟩ :=
    hLiftAux21 hV (hLiftStep hV) G G' hLift2 hComparison2 F K 𝓑 P₀ y g H q hS hPl hN
  refine ⟨S, hcard, hSSpec, fun w L hw hUpperEstimate3 hL e he D β hD => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hint w hw hUpperEstimate3
  exact hFlow F K 𝓑 y H q P z w L hPl hN hE hw hL h1 h2 h3 h4 e he D β hD

theorem specialization_bounds_of_arithmetic : IntegralityReduction :=
  specialization_bounds_of_aux_inputs derivation_vanishing_of_point_properties point_bounds_of_function_arithmetic
    nonarch_hankel_coeff_le_one

end ArithmeticResults.Curves2
