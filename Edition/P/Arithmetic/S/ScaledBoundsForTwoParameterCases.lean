/- Reading edition
Combines two implications yielding bounds at parameters one and zero after multiplying
each of the three input functions by its first argument.
-/

import P.Arithmetic.A.AckermannExplicitHeightBound
import P.Arithmetic.E.ExplicitHeightBoundReductions

noncomputable section
namespace ArithmeticCore.EffectiveHeights

theorem scaled_bounds_one_and_zero : reductionToHeightBound := fun _ _ _ _ _ =>
  ⟨reductionToHeightBound.explicit_bound_of_copy_family, reductionToHeightBound.explicit_bound_of_uniform_coords⟩

end ArithmeticCore.EffectiveHeights
