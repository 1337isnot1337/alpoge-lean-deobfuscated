/- Reading edition
Packages coordinate restriction, exponent monotonicity, composition and arithmetic closure
of scaled height bounds into a uniform collection of rules.
-/

import P.UniformPoints.U.UniformFieldBoundStatements
import P.UniformPoints.S.ScaledHeightBoundCalculus

set_option autoImplicit false
namespace UniformPoints2.ScaledHeightBounds.W

theorem uniform_height_bound_rules : UniformPoints2.W.HeightDominationRules := by
  unfold UniformPoints2.W.HeightDominationRules UniformBounds2.ForAllFieldExtensions
  intro k K _ _ _ _ ι κ _ _ z x c c'
  exact ⟨height_bound_of_range_subset z x, fun h => ⟨height_bound_mono h, height_bound_coord h, fun μ _ w hw => height_bound_trans h hw⟩, height_bound_tuple_and_products, fun a b ha hb => height_bound_mul_div_sub_pow ha hb⟩

end UniformPoints2.ScaledHeightBounds.W
