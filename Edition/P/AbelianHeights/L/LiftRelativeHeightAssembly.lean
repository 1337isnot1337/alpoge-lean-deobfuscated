/- Reading edition
Combines a Gauss valuation estimate, a homogenization step and a third component to prove
the lifted relative height bound.
-/

module
public import P.AbelianHeights.R.RelativeHeightLiftAssembly
public import P.AbelianHeights.W.WeightedHomogenizationConstruction
public import P.AbelianHeights.B.BoundedDehomogenization

@[expose] public section

namespace ArithmeticCore.AbelianHeights2.VectorFiltrationSystem

public theorem liftRelativeHeightBound_holds : liftRelativeHeightBound :=
  liftRelativeHeightBound.of_homogenization_and_chart liftRelativeHeightBound.weighted_homogenization2 liftRelativeHeightBound.dehomogenize_bounded

end ArithmeticCore.AbelianHeights2.VectorFiltrationSystem
