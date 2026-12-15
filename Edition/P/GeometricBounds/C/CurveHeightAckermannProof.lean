/- Reading edition
Assembles grid extension and elimination, a universal translated evaluator, forms and cone
data to prove the curve reduction height bound with Ackermann-type constant.
-/

import P.GeometricBounds.M.MordellConeComparison
import P.GeometricBounds.E.ExplicitUniformConeHeightBound

namespace ArithmeticCore.MilnorWood2

theorem curve_height_ackermann_bound : Genus2.AckermannPointHeightBound :=
  (Genus2.grid_extension_and_elimination.2.2.2 ArithmeticModel.finite_place_facts Genus2.HasUniversalTranslatedEvaluator.Lemmas2 Genus2.grid_extension_and_elimination.1 Genus2.forms2 Cone.uniform_cone_height_bound_ack
    Genus2.grid_extension_and_elimination.2.1).1

end ArithmeticCore.MilnorWood2
