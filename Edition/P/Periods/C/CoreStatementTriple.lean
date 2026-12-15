/- Reading edition
Packages three previously established core statements into a single conjunction.
-/

import P.Periods.P.PeriodChartsAndGaloisDescent
import P.Periods.B.BoundedHeightTorsionSequence
import P.Periods.G.GenusOneThetaModelsFromDenseOrbits

namespace PeriodLatticeRealization

theorem core_triple_statement : ThetaUniformizationExistence ∧ OrbitCoordinatesWithQuadraticGrowth ∧ DimensionOneUniformizationExistence := ⟨exists_level_data_of_invariant_form, exists_torsion_multiple_height_sequence, exists_genus_one_theta_model⟩

end PeriodLatticeRealization
