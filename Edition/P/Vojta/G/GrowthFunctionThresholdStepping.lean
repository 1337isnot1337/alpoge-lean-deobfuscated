/- Reading edition
Proves exponent-monotonicity and jump-advancement lemmas for predicates that hold
uniformly above iterated 99-powers of a growth function.
-/

import P.Vojta.G.GrowthIterateAndLiftBounds
import P.Vojta.S.SizedDerivationFrame
import P.Vojta.B.BlockSystemsAndGenericCoordinateModels
import P.Vojta.T.TransferCertificateCoreStatements

section

namespace ArithmeticCore.V.Vojta
variable {G : ℕ → ℕ} {P : (ℕ → ℕ) → Prop}

theorem HoldsAbove.at {i : ℕ} (h : HoldsAbove G^[99 ^ i] P) (hG : Good G) (j : ℕ) (hij : i ≤ j := by norm_num) :
    P G^[99 ^ j] :=
  h _ (hG.projective_bound_le_discr_factor hij)

theorem HoldsAbove.next {i : ℕ} (h : HoldsAbove G^[99 ^ i] P) (hG : Good G) (hi : i ≤ 99 := by norm_num) :
    HoldsAbove (jump2 G)^[99 ^ 0] P := fun _ h' => h _ fun b => (hG.iterate_le_of_le_ninety_nine hi b).trans (h' b)

end ArithmeticCore.V.Vojta
