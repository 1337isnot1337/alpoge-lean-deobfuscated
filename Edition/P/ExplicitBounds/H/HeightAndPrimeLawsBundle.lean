/- Reading edition
Bundles the height arithmetic laws, exceptional prime set laws, system construction and
good-system error bounds into one conjunction and proves it from the separately
established results.
-/

import P.ExplicitBounds.P.PowerHeightArithmetic
import P.ExplicitBounds.E.ExceptionalPrimeSetLaws
import P.ExplicitBounds.C.CombinationSystemSpecification
import P.ExplicitBounds.S.SystemConstructionAssembly
import P.ExplicitBounds.G.GoodSystemErrorEstimates

namespace ArithBounds

def HeightPrimeLaws : Prop :=
  HeightMono ∧ HeightMul ∧ HeightAdd ∧ HeightPow ∧ HeightSqrt ∧ HeightNatCast ∧
  HeightFinsetSum ∧ AllButFewMono ∧ AllButFewAnd ∧ AllButFewFinsetForall ∧ ExistsOfAllButFew ∧
  AllButFewZeroOfForall ∧ AllButFewOfWeightedSum ∧ AllButFewNotDvd ∧ ExistsSystemForSizes ∧
  GoodSystemErrorBounds

theorem height_prime_laws_hold : HeightPrimeLaws :=
  ⟨height_mono2, height_mul, height_add, height_pow, height_sqrt, height_natCast,
    height_finset_sum, all_but_few_mono, all_but_few_and, all_but_few_finset_forall, exists_of_all_but_few,
    all_but_few_zero_of_forall, all_but_few_of_weighted_sum, all_but_few_not_dvd, exists_system_for_sizes,
    good_system_error_bounds⟩

end ArithBounds
