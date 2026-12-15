/- Reading edition
Derives the normal form for a nondegenerate Lie structure graded by a semisimple element
by combining existence of rational root vectors with a bound of two on root string
lengths.
-/

import Mathlib
import P.PureShimura.C.ChevalleyBasisRationalIntegralReduction
import P.PureShimura.R.RootStringLengthAtMostTwo
import P.PureShimura.R.RationalFormOfKillingLieAlgebra

set_option autoImplicit false
namespace PureShimura2.matrixSubring2

theorem semisimple_grading_normal_form_holds : semisimpleGradingNormalForm :=
  chevalley_of_rational_vectors_and_strings
    (by intro L _ _ _ _ H _; exact exists_rational_root_vectors H)
    (by intro L _ _ _ _ H _ h h3 hinj α β hα; exact chainLength_le_two h h3 hinj α β hα)

end PureShimura2.matrixSubring2
