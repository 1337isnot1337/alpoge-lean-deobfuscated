/- Reading edition
Assembles three component results into the theta form ideal bound statement.
-/

module
public import P.AbelianHeights.T.ThetaBoundAssembly
public import P.AbelianHeights.S.ScaledChartsAwayFromFinitePlaces
public import P.AbelianHeights.S.ScaledChartsAtEachPlace

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Neron2

public theorem theta_bound_assembly : thetaBoundAssembly :=
  thetaFormIdealBound.theta_bound_assembly_holds thetaFormIdealBound.scaled_charts_away_from_finite_holds thetaFormIdealBound.scaled_charts_at_each_place_holds

end ArithmeticCore.AbelianHeights2.Neron2
