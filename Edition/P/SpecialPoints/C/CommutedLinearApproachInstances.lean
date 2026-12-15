/- Reading edition
Transfers linear approach instances from right multiplication and addition to the
corresponding left operations on natural and real numbers.
-/

import P.SpecialPoints.B.BoundedWitnessBlocksForData

set_option autoImplicit false
namespace PureShimuraBounds2.WeightedTensor.Control
variable [Sc] {S : KernelTestBounds} {i n : ℕ} {a : ℝ}
instance instNatMulLeft {b : ℕ → ℝ} [Control S (EndomorphismLevelData b fun X => X * n) i] : Control S (EndomorphismLevelData b (HMul.hMul n)) i := nat_poly_of_le (v := fun X => X * n) fun X => (mul_comm n X).le
instance instNatAddLeft {b : ℕ → ℝ} [Control S (EndomorphismLevelData b fun X => X + n) i] : Control S (EndomorphismLevelData b (HAdd.hAdd n)) i := nat_poly_of_le (v := fun X => X + n) fun X => (add_comm n X).le
instance instRealMulLeft {b : ℝ → ℝ} [Control S (Poly2 b fun X => X * a) i] : Control S (Poly2 b (HMul.hMul a)) i := poly_congr (g := fun X => X * a) fun X => mul_comm a X
instance instRealAddLeft {b : ℝ → ℝ} [Control S (Poly2 b fun X => X + a) i] : Control S (Poly2 b (HAdd.hAdd a)) i := poly_congr (g := fun X => X + a) fun X => add_comm a X
end PureShimuraBounds2.WeightedTensor.Control
