/- Reading edition
Defines a complex coordinate chart sending the group identity to zero in which
multiplication is analytic at the origin.
-/

import P.AdditionalResults.A.AbelianVarietiesAndGeometricPoints

namespace AbelianVarietyArithmetic

open CategoryTheory AlgebraicGeometry MonObj

structure IsChart2 {G : Type} [CommGroup G] [TopologicalSpace G] {g : ℕ}
    (e : OpenPartialHomeomorph G (Fin g → ℂ)) : Prop where
  mem : 1 ∈ e.source
  zero : e 1 = 0
  law : AnalyticAt ℂ (fun x : (Fin g → ℂ) × (Fin g → ℂ) => e (e.symm x.1 * e.symm x.2)) 0

end AbelianVarietyArithmetic
