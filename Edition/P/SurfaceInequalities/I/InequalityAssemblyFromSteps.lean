/- Reading edition
Combines the index, defect, filtration, slope, cover, plane height and scheme assembly
steps to conclude the final Miyaoka–Yau type inequality.
-/

import P.SurfaceInequalities.I.InequalityParameterPropositions

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.AuxiliaryCoordinates2

theorem combined_bound2 (i : IndexTheoremStatement) (w : IndexToDefectBound) (f : DefectBoundImpliesFiltration) (s : SlopeBoundReduction) (sp : FiberBoundReduction) (p : BogomolovReduction) (e : MainReduction2) :
    TopCharacteristicQuadraticBound :=
  e i (f (w i)) (s i (f (w i))) (p i (sp i))

end ArithmeticCore.BogomolovMiyaokaYauTheory.AuxiliaryCoordinates2
