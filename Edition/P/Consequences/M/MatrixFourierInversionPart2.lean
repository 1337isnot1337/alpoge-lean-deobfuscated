/- Reading edition
Applying the additive-character Fourier transform on 2×2 matrices over 𝔽ₚ twice, with the
trace-adjugate pairing and normalization p⁻⁴, sends f to the function X ↦ f(−X).
-/

module
public import P.Consequences.M.MatrixTracePairingOrthogonalityPart2

@[expose] public section

namespace ArithmeticResults

open Matrix

variable {p : ℕ} [Fact p.Prime]

theorem double_fourier_transform_eq_neg (f : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ)
    (X : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    ((p : ℂ) ^ 4)⁻¹ * ∑ Y, ∑ Z,
        ZMod.stdAddChar (traceAdjugatePairing X Y) * ZMod.stdAddChar (traceAdjugatePairing Y Z) * f Z = f (-X) := by
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have key : ∀ Y Z, ZMod.stdAddChar (traceAdjugatePairing X Y) * ZMod.stdAddChar (traceAdjugatePairing Y Z) * f Z =
      ZMod.stdAddChar (traceAdjugatePairing Y (X + Z)) * f Z := by
    intro Y Z
    rw [trace_pairing_add_right, AddChar.map_add_eq_mul, trace_pairing_symm X Y]
  simp_rw [key]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, sum_char_trace_pairing, ite_mul, zero_mul, add_eq_zero_iff_neg_eq]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  exact inv_mul_cancel_left₀ (pow_ne_zero 4 hp) _

end ArithmeticResults
