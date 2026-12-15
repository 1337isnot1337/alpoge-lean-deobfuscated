/- Reading edition
States that if an abelian variety admits a normalized exponential map for one complex
embedding of the base field, it admits one for every other embedding.
-/

import P.AdditionalResults.N.NineteenModuleImportBundle
import P.AdditionalResults.A.AlgebraicPointMapPredicates
import P.AdditionalResults.C.CombinationTensorBaseChange
import P.AdditionalResults.C.CountableFieldEmbeddingLemmas
import P.AdditionalResults.C.CountableAlgClosedAmalgamation
import P.AdditionalResults.C.ComplexUniformizationAndTorsionStatements
import P.AdditionalResults.N.NormalizedComplexExponentialMap

namespace Hypotheses

open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain AbelianVarietyArithmetic
variable {K F : ComplexSubfield}

def ExponentialTransferAcrossEmbeddings : Prop :=
  ∀ (K : ComplexSubfield) (X : AbelianVariety3 K) (U : X.X.left.Opens) (t : Fin (dim X) → Γ(X.X.left, U))
    (σ τ : K →+* ℂ) (u : (Fin (dim X) → ℂ) →+ CoordinateFamily X σ), IsNormalizedExponential t u →
    ∃ v : (Fin (dim X) → ℂ) →+ CoordinateFamily X τ, IsNormalizedExponential t v

end Hypotheses
