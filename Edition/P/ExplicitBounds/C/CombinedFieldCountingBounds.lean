/- Reading edition
Bundles the unramified-outside count, fixed-discriminant count, nearly linear count,
Malle-type upper bound and class-group torsion bound into one predicate on a constant
function.
-/

import P.ExplicitBounds.U.UniformCountingConsequences

section

namespace ArithBounds.CountingFieldsBounds2
open CountingFields2 ArithBounds.CountingFieldsBounds2.UniformCountConsequences

def UniformFieldAndTorsionBounds (C : ℕ → ℕ) : Prop :=
    FieldsUnramifiedOutsideBound C ∧ DiscriminantMultiplicityBound C ∧ NearlyLinearFieldCountBound C ∧
  MalleFieldCountBound C ∧ ClassGroupTorsionBound C

theorem scaled_rpow_le {a b : ℕ} (h : a ≤ b) {x : ℝ} (hx : 0 ≤ x) (t : ℝ) : a * x ^ t ≤ b * x ^ t :=
  mul_le_mul_of_nonneg_right (by exact_mod_cast h) (Real.rpow_nonneg hx t)

end ArithBounds.CountingFieldsBounds2

end
