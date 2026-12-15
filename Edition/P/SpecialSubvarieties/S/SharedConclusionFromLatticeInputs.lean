/- Reading edition
Combines special point, Frobenius prime, coordinate denominator, affine lifting, and
transfer hypotheses with a scheme and lattice environment to obtain the shared statement.
-/

import P.SpecialSubvarieties.S.SchemeExistenceAndZilberPinkConclusion
import P.PureShimura.M.MaximalAtypicalFinitenessAssembly

set_option autoImplicit false
namespace ZilberPinkReduction
open PureShimura2

def hMulLe17 : Prop := ∀ _ : Unit, maximalAtypicalFinite
theorem special_closure_of_analytic_curve (h : ZilberPinkStatement2.maximalAtypicalReduction) (hSpecialDensity2 : F.SpecialPointCountabilityAndDensity) (ch : E.BoundedFrobeniusPrime) (pl : PadicFrobeniusLift.CoordinateDenominatorBound) (en : Top.boundedAffineSubspaceLift) (hTransfer5 : hasTranslationInvariantSize.FrobeniusWeightCompatibility) (S : Scheme2) (env : LatticeModel.hasUniformReductionData S) : hMulLe17 :=
  fun _ => ZilberPinkStatement2.top h hSpecialDensity2 ch pl en hTransfer5 ⟨S, env⟩

end ZilberPinkReduction
