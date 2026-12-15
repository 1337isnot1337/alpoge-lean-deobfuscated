/- Reading edition
Proves the bounded predicates are monotone under injective reindexing and increasing
bound, by assembling the transfer lemmas for polynomial values, rational expressions and
algebraic witnesses.
-/

import P.UniformPoints.Q.QuantitativeReductionFramework
import P.UniformPoints.B.BoundedValueReindexingTransfer

set_option autoImplicit false
namespace UniformPoints2.LangFieldBounds
theorem grw (wd : SmoothHypersurfaces2.Vojta.WordPolynomialBounds) (sz : SmoothHypersurfaces2.Vojta.Sized2) : UniformPoints2.boundedPredicatesMonotone := by
  intro L _ _ ι _ y t
  exact ⟨fun _ _ _ s _ _ l e => ⟨val wd s.injective l e, bounded_rational_expression_mono wd s.injective l e, bounded_annihilator_mono wd s.injective l e, exists_extension_bounded_implicit_derivative wd s.injective l e⟩, eventually_bounded_expressions_of_adjoin wd sz⟩
end UniformPoints2.LangFieldBounds
