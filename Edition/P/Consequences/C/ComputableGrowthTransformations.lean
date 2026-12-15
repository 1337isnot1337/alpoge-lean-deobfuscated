/- Reading edition
Shows that degree adjustment preserves computability and that iterating the growth jump
does likewise under the computable amplification hypothesis.
-/

module
public import P.Consequences.U.UniformProjectiveHeightHypotheses
public import Mathlib.Computability.Partrec

@[expose] public section

namespace ArithmeticResults.GeneratedCotangent2

theorem computable_iterate_jump5 (hIndexJ : ArithmeticCore.V.Vojta.GrowthAmplificationComputable) {G : ℕ → ℕ} (hG : Computable G)
    (i : ℕ) : Computable (ArithmeticCore.V.Vojta.jump2^[i] G) := by
  induction i with
  | zero => exact hG
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact hIndexJ _ ih

theorem computable_degreeAdjustedGrowth {G : ℕ → ℕ} (hG : Computable G) : Computable₂ (ArithmeticCore.V.Vojta.growthValue G) :=
  hG.comp Primrec.nat_add.to_comp

end ArithmeticResults.GeneratedCotangent2
