/- Reading edition
Defines the requirement that transforming a computable two-variable point bound by adding
a degree term and a finite sum preserves computability.
-/

module
public import P.Arithmetic.E.ExplicitArithmeticHeightInequalities
public import Mathlib.Computability.Partrec

@[expose] public section

namespace ArithmeticCore.UniformDegreeBound2.ExplicitInequalities2

def PointBoundTransformComputable : Prop := ∀ B : ℕ → ℕ → ℕ, Computable₂ B → Computable₂ (cumulativePreperiodicBound B)

end ArithmeticCore.UniformDegreeBound2.ExplicitInequalities2
