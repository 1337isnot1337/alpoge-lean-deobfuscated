/- Reading edition
Shows that an automorphism satisfying the inertia condition above a given prime threshold
also satisfies it above every smaller threshold.
-/

import P.AdditionalResults.A.AbelianVarietiesAndGeometricPoints
import P.AdditionalResults.C.ComputableFunctionAndPredicateRules
import P.AdditionalResults.A.AffineChartsAndValuationExtensions

namespace AbelianVarietyArithmetic

open NumberField
section
variable {F : ComplexSubfield} [NumberField F] {l : ℕ} [Fact l.Prime]

theorem inertiaAbove_of_le {m m' : ℕ} {g : RingAut AlgNumbers} (h : InertiaAbove m' g) (hm : m ≤ m') :
    InertiaAbove m g :=
  have ⟨p, hp, e, h1, h2⟩ := h
  ⟨p, hp, e, hm.trans_lt h1, h2⟩

end

end AbelianVarietyArithmetic
