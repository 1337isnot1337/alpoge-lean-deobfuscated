/- Reading edition
Defines prepending a digit to a residue modulo pⁿ, proves digit extraction and reduction
recover the parts, and shows nondegeneracy of residue pairs persists after splitting off
the top p-adic digit.
-/

module
public import P.AuxiliaryBounds.L.LayeredDigitSumGeometry
public import P.AuxiliaryBounds.N.NondegenerateDigitsAndResiduePartitions

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates.DigitSeparation
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

def consDigit (n : ℕ) (t : ZMod p) (r : ZMod (p ^ n)) : ZMod (p ^ (n + 1)) :=
  (t.val : ZMod (p ^ (n + 1))) + up p n r

theorem digit_zero_consDigit (t : ZMod p) (r : ZMod (p ^ n)) : slotCompression p 0 (consDigit n t r) = t := by
  unfold consDigit
  rw [(down_and_digit_zero_add_up n _ r).2]
  have ht : t.val < p ^ (n + 1) :=
    (ZMod.val_lt t).trans_le (Nat.le_self_pow (Nat.succ_ne_zero n) p)
  unfold slotCompression
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt ht, pow_zero, Nat.div_one, ZMod.natCast_zmod_val]

theorem down_consDigit (t : ZMod p) (r : ZMod (p ^ n)) : down3 p n (consDigit n t r) = r := by
  unfold consDigit
  rw [(down_and_digit_zero_add_up n _ r).1]
  have ht : t.val < p ^ (n + 1) :=
    (ZMod.val_lt t).trans_le (Nat.le_self_pow (Nat.succ_ne_zero n) p)
  unfold down3
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt ht, Nat.div_eq_of_lt (ZMod.val_lt t), Nat.cast_zero, zero_add]

theorem p_mul_eq_up_reduce (y : ZMod (p ^ (n + 1))) : (p : ZMod (p ^ (n + 1))) * y = up p n (reduce2 p n y) :=
  (up_reduce_eq_mul n y).symm

theorem digit_zero_unit_ne_zero (β : (ZMod (p ^ (n + 1)))ˣ) : slotCompression p 0 (β : ZMod (p ^ (n + 1))) ≠ 0 :=
  (isUnit_iff_digit_zero_ne_zero _).1 β.isUnit

theorem val_eq_reduce_add_top_digit (y : ZMod (p ^ (n + 1))) : y.val = (reduce2 p n y).val + p ^ n * (slotCompression p n y).val := by
  have hp : 0 < p ^ n := pow_pos (Fact.out : p.Prime).pos n
  have hlt : y.val / p ^ n < p := by
    rw [Nat.div_lt_iff_lt_mul hp, ← pow_succ']
    exact ZMod.val_lt y
  unfold reduce2 slotCompression
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.mod_add_div]

theorem ext_of_reduce_top_digit {y y' : ZMod (p ^ (n + 1))} (h : reduce2 p n y = reduce2 p n y') (h' : slotCompression p n y = slotCompression p n y') :
    y = y' := by
  apply ZMod.val_injective
  rw [val_eq_reduce_add_top_digit y, val_eq_reduce_add_top_digit y', h, h']

variable {E₁ E₂ : SampleDomain → ZMod (p ^ (n + 1))}

theorem nondegenerate_of_compress_decomp (hE : Uniform2 (pair2 E₁ E₂)) :
    Uniform2 (pair2 E₁ fun ω => consDigit n (slotCompression p n (E₂ ω)) (reduce2 p n (E₂ ω))) := by
  refine Uniform2.of_same_fibres hE fun ω ω' => ?_
  simp only [pair2, Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by rw [h2]⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ext_of_reduce_top_digit ?_ ?_⟩
    · simpa [down_consDigit] using congrArg (down3 p n) h2
    · simpa [digit_zero_consDigit] using congrArg (slotCompression p 0) h2

theorem nondeg_split_top_digit (hE : Uniform2 (pair2 E₁ E₂)) : Uniform2 (pair2 (pair2 E₁ (reduce2 p n ∘ E₂)) (slotCompression p n ∘ E₂)) := by
  have hb : Function.Bijective fun x : ZMod (p ^ (n + 1)) × ZMod (p ^ (n + 1)) =>
      ((x.1, reduce2 p n x.2), slotCompression p n x.2) := by
    refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun x y h => ?_, ?_⟩
    · simp only [Prod.mk.injEq] at h
      exact Prod.ext h.1.1 (ext_of_reduce_top_digit h.1.2 h.2)
    · simp only [Fintype.card_prod, ZMod.card]
      ring
  exact Locality.nondegenerate_comp_equiv hE (Equiv.ofBijective _ hb)

theorem nondeg_unit_combination_split (hE : Uniform2 (pair2 E₁ E₂)) (β κ : (ZMod (p ^ (n + 1)))ˣ) :
    Uniform2 (pair2 (pair2 (fun ω => (β : ZMod (p ^ (n + 1))) * E₁ ω +
      (κ : ZMod (p ^ (n + 1))) * consDigit n (slotCompression p n (E₂ ω)) (reduce2 p n (E₂ ω))) (slotCompression p n ∘ E₂)) (reduce2 p n ∘ E₂)) := by
  have hb : Function.Bijective fun x : ZMod (p ^ (n + 1)) × ZMod (p ^ (n + 1)) =>
      (((β : ZMod (p ^ (n + 1))) * x.1 + (κ : ZMod (p ^ (n + 1))) * consDigit n (slotCompression p n x.2) (reduce2 p n x.2),
        slotCompression p n x.2), reduce2 p n x.2) := by
    refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun x y h => ?_, ?_⟩
    · simp only [Prod.mk.injEq] at h
      have h2 : x.2 = y.2 := ext_of_reduce_top_digit h.2 h.1.2
      rw [h2, add_left_inj] at h
      exact Prod.ext ((Units.mul_right_inj β).1 h.1.1) h2
    · simp only [Fintype.card_prod, ZMod.card]
      ring
  exact Locality.nondegenerate_comp_equiv hE (Equiv.ofBijective _ hb)

theorem determined_by_low_part (β κ : ZMod (p ^ (n + 1))) :
    determinedBy (fun ω => β * E₁ ω + (p : ZMod (p ^ (n + 1))) * κ * E₂ ω) (pair2 E₁ (reduce2 p n ∘ E₂)) := by
  have hk : ∀ y : ZMod (p ^ (n + 1)), (p : ZMod (p ^ (n + 1))) * κ * y = κ * up p n (reduce2 p n y) := fun y => by
    rw [← p_mul_eq_up_reduce]
    ring
  intro ω ω' h
  simp only [pair2, Prod.mk.injEq, Function.comp_apply] at h
  simp only [hk, h.1, h.2]

end ZeroEstimates.DigitSeparation
