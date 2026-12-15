/- Reading edition
Proves that increasing the size bound preserves the size condition on a rational tangent
system by applying polynomial bound monotonicity.
-/

import P.Arithmetic.R.RecursiveTangentDescentHeightBounds

namespace ArithmeticCore.FixedDegree2
open ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses ArithmeticCore.V.Vojta

namespace TangentSystemSizeMonotone

theorem bounded_mono164 {τ : Type} {g g' : ℕ} (hg : g ≤ g') {P : MvPolynomial τ ℤ}
    (hP : Bounded2 g P) : Bounded2 g' P :=
  ⟨hP.1.trans hg, hP.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

end TangentSystemSizeMonotone

theorem rational_tangent_system_size_mono : TangentSystemSizeMonotone := by
  intro σ r 𝓛 g g' hg h
  exact ⟨h.1.trans hg, fun i => TangentSystemSizeMonotone.bounded_mono164 hg (h.2.1 i),
    fun i => TangentSystemSizeMonotone.bounded_mono164 hg (h.2.2 i)⟩

end ArithmeticCore.FixedDegree2
