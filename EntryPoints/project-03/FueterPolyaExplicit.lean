import Statements.FueterPolyaExplicit
import P.M12871

/-!
Apply the equality between the two injectivity predicates to the specific cutoff 421.

Source · project-03 · Statements.FueterPolyaExplicitProved · lines 1–12
-/

namespace ReadingEdition.FueterPolyaExplicitAdapter

open w439130.v648205.w308999 renaming
  w884596 → injectiveFromProof,
  w920831 → sourceInjectiveFrom

theorem definitions_eq :
    @FueterPolyaExplicit.Arithmetic.Deduction.RationalValues.InjectiveFrom = @sourceInjectiveFrom :=
  rfl

theorem target_eq : FueterPolyaExplicit.Statement = (type_of% @injectiveFromProof) :=
  congrFun definitions_eq 421

theorem explicitFueterPolya : FueterPolyaExplicit.Statement :=
  target_eq.mpr injectiveFromProof

end ReadingEdition.FueterPolyaExplicitAdapter
