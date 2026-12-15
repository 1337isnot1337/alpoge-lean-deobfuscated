/- Reading edition
Shows that boundedness of an algebraic number is equivalent to the same algebraic size
bound relative to an empty coordinate family.
-/

import P.AdditionalResults.I.ImportedNamespaceScaffolding
import P.AdditionalResults.E.EffectiveAlgebraicBoundStatements
import P.AdditionalResults.V.ValuationResiduesAndRootLifting
import P.AdditionalResults.G.GrowthAndAlgebraicSizeMonotonicity
import P.AdditionalResults.A.AlgebraicNumbersRationalFunctionCurve
import P.AdditionalResults.S.ShortWeierstrassChartsAndDerivations
set_option autoImplicit false
open ArithmeticBackground SupportingFramework SupplementaryContext EffectiveAlgebra.Vojta
open MvPolynomial (aeval)
open SupplementaryConsequences.B.Z (bounded_mono183 bounded_X7 bounded_C3 base_specialization b1 bounded_sub6 bounded_mul49 reductionDefect exceptional_mono3)
open SupplementaryContext.ShortWeierstrass (IsShortWeierstrassModel)
open scoped Classical
noncomputable section

namespace BoundConditions.ValuationModel
attribute [local irreducible] SupplementaryConsequences.T
section
end

section
end

section
section
end
end
theorem exceptional_number_iff_bounded_empty {g : ℕ} {a : AlgNumbers} : IsExceptionalNumber g a ↔ BoundedAlgebraicPresentation (Empty.elim : Empty → AlgNumbers) g a :=
  ⟨fun h => ⟨Nat.zero_le _, reductionDefect (f := fun _ : Unit => none) (fun _ _ _ => rfl) h le_rfl⟩, fun h => reductionDefect (f := fun _ : Option Empty => ())
    (by rintro (_ | ⟨⟨⟩⟩) (_ | ⟨⟨⟩⟩) -; rfl) ((congrArg (Exceptional2 g) (funext (by rintro (_ | ⟨⟨⟩⟩); rfl))).mp h.2) le_rfl⟩

section
end

end BoundConditions.ValuationModel
