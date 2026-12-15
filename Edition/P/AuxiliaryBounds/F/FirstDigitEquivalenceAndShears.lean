/- Reading edition
Identifies the lowest digit modulo p¹ with reduction modulo p and proves that digit
extraction and subtractive shears preserve nondegeneracy of pairs.
-/

module
public import P.AuxiliaryBounds.P.PrimeWeightingsAndDigitCones
public import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence
public import P.PrimeCoordinates.L.LocalConfigurationsAndEventProbabilities

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.PrimeCoordinates.Locality

def firstDigitEquiv (p : ℕ) [NeZero p] : ZMod (p ^ 1) ≃ ZMod p where
  toFun := slotCompression p 0
  invFun y := (y.val : ZMod (p ^ 1))
  left_inv x := by
    have hx : x.val < p := by simpa using ZMod.val_lt x
    show (((slotCompression p 0 x).val : ℕ) : ZMod (p ^ 1)) = x
    rw [show slotCompression p 0 x = (x.val : ZMod p) by simp [slotCompression], ZMod.val_natCast_of_lt hx, ZMod.natCast_zmod_val]
  right_inv y := by
    have hy : y.val < p ^ 1 := by simpa using ZMod.val_lt y
    show slotCompression p 0 ((y.val : ZMod (p ^ 1))) = y
    rw [show slotCompression p 0 ((y.val : ZMod (p ^ 1))) = (((y.val : ZMod (p ^ 1))).val : ZMod p) by simp [slotCompression],
      ZMod.val_natCast_of_lt hy, ZMod.natCast_zmod_val]

variable {p : ℕ} [NeZero p]

theorem slot_compression_zero_eq_cast2 (x : ZMod (p ^ 1)) : slotCompression p 0 x = (x.cast : ZMod p) := by
  simp [slotCompression, ZMod.natCast_val]

theorem slot_zero_sub_natCast_mul (a b : ZMod (p ^ 1)) (c : ℕ) :
    slotCompression p 0 (a - (c : ZMod (p ^ 1)) * b) = slotCompression p 0 a - (c : ZMod p) * slotCompression p 0 b := by
  have hd : p ∣ p ^ 1 := by simp
  rw [slot_compression_zero_eq_cast2, slot_compression_zero_eq_cast2, slot_compression_zero_eq_cast2, ZMod.cast_sub hd, ZMod.cast_mul hd,
    ZMod.cast_natCast hd]

theorem nondegenerate_slot_pair {E : SampleDomain → ZMod (p ^ 1)} (h : Uniform2 E) : Uniform2 (slotCompression p 0 ∘ E) :=
  nondegenerate_comp_equiv h (firstDigitEquiv p)

theorem nondegenerate_digit_comp2 {E E₀ : SampleDomain → ZMod (p ^ 1)} (h : Uniform2 (pair2 E E₀)) :
    Uniform2 (pair2 (slotCompression p 0 ∘ E) (slotCompression p 0 ∘ E₀)) :=
  nondegenerate_comp_equiv h ((firstDigitEquiv p).prodCongr (firstDigitEquiv p))

private def subMulShearEquiv (c : ZMod p) : ZMod p × ZMod p ≃ ZMod p × ZMod p where
  toFun x := (x.1 - c * x.2, x.2)
  invFun x := (x.1 + c * x.2, x.2)
  left_inv x := by simp
  right_inv x := by simp

theorem nondegenerate_update_unimodular {a b : SampleDomain → ZMod p} (h : Uniform2 (pair2 a b)) (c : ZMod p) :
    Uniform2 (pair2 (fun ω => a ω - c * b ω) b) :=
  nondegenerate_comp_equiv h (subMulShearEquiv c)

end ZeroEstimates
