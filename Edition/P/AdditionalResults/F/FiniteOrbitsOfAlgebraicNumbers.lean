/- Reading edition
Shows that the orbit of an algebraic number is finite by placing it among the roots of its
minimal polynomial over ℚ.
-/

import P.AdditionalResults.L.LargeLibraryUmbrellaBundle
import P.AdditionalResults.C.ComplexMatrixRealizability
import P.AdditionalResults.C.ComputableFunctionAndPredicateRules
import P.AdditionalResults.F.FiniteGaloisRestrictionAndPowers
import P.AdditionalResults.A.AbelianVarietyPointsAndFinitePlaces

namespace AlgebraicDynamics.W.AlgebraicOrbits

open AbelianVarietyArithmetic Hypotheses Filter
variable {K : ComplexSubfield} {M X : Type} [AddCommGroup M] {F : Set AlgNumbers} {U V : Subgroup (absoluteGaloisGroup K)} {S : Finset AlgNumbers}
  {g g' h h' : absoluteGaloisGroup K}

theorem finite_orbit_of_algebraic (z : AlgNumbers) : (Set.range fun g : absoluteGaloisGroup K => g.1 z).Finite := by
  have hz : IsIntegral ℚ z := Algebra.IsIntegral.isIntegral z
  refine ((minpoly ℚ z).rootSet_finite AlgNumbers).subset ?_
  rintro _ ⟨g, rfl⟩
  rw [Polynomial.mem_rootSet_of_ne (minpoly.ne_zero hz)]
  have := Polynomial.aeval_algHom_apply (g.1 : AlgNumbers →+* AlgNumbers).toRatAlgHom z (minpoly ℚ z)
  rw [minpoly.aeval, map_zero] at this
  exact this

end AlgebraicDynamics.W.AlgebraicOrbits
