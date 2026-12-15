/- Reading edition
Bounds the explicit depth index and explicit height error by an Ackermann function at any
level at least six, respectively sixteen, using monotonicity of Ackermann in its first
argument.
-/

import P.Arithmetic.E.ExplicitAckermannHeightAndDepthBoundsPart2
import P.AbelianHeights.A.AckermannHeightBoundAssembly

namespace ArithmeticCore.AbelianHeights2.AckermannBounds3

open ArithmeticCore.Effective.EffectiveHeightBounds3 ArithmeticCore.AbelianHeights2.FaltingsHeightBounds

theorem explicit_depth_le_ack_of_six_le {r : ℕ} (hr : 6 ≤ r) (g n : ℕ) :
    explicitDepthIndex g n ≤ shiftedAck r (g + n) :=
  (explicit_depth_le_ack_six g n).trans (ack_mono_left _ hr)

theorem explicit_height_error_le_ack_of_sixteen_le {r : ℕ} (hr : 16 ≤ r) (g n M d : ℕ) :
    explicitHeightError g n M d ≤ shiftedAck r (g + n + M + d) :=
  (explicit_height_error_le_ack_sixteen g n M d).trans (ack_mono_left _ hr)

end ArithmeticCore.AbelianHeights2.AckermannBounds3
