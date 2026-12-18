/- Reading edition
Shows that a point recognised as rational with radius R and height bound B has norm from
zero at most R, given R is nonnegative. The height bound B plays no part in the conclusion.
-/

module

public import P.Zeta.G.GradedFamilyChartAveraging
public import P.PrimeCoordinates.B.BoundedFiltrationNormEstimates

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.DefectVanishesOn.UnselectedFactorBounds

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

theorem norm_from_zero_le_of_is_rat (w : ZeroEstimates.Setup2) {y : w.A.M.F} {R B : ℝ} (hR : 0 ≤ R) (hy : IsRat w.d y R B) :
    norm2 y ≤ R :=
  GenericFiberSampling.norm_le_of_bounded2 w.A.mass hR hy.range

end ZetaTheory.DefectVanishesOn.UnselectedFactorBounds
