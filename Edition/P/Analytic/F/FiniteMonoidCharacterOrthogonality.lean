/- Reading edition
For a finite cancellative commutative monoid, shows every element is a unit, characters to
ℂˣ are finite in number equal to its size, have norm one, and satisfy column
orthogonality.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses

namespace Deduction2

namespace RayNormReciprocity

namespace ResidueRing

open NumberField NumberField.InfinitePlace Filter Topology

variable {Q : Type*} [CommMonoid Q] [Finite Q] [IsCancelMul Q]

private theorem exists_mul_eq_one (x : Q) : ∃ y, x * y = 1 := by
  have hinj : Function.Injective (fun y : Q => x * y) := fun a b h => mul_left_cancel h
  exact (Finite.injective_iff_surjective.mp hinj) 1

private theorem isUnit_of_finite_cancel (x : Q) : IsUnit x := by
  obtain ⟨y, hy⟩ := exists_mul_eq_one x
  exact ⟨⟨x, y, hy, by rw [mul_comm]; exact hy⟩, rfl⟩

private noncomputable def unitsEquivOfFiniteCancel (R : Type*) [CommMonoid R] [Finite R] [IsCancelMul R] :
    Rˣ ≃* R :=
  MulEquiv.ofBijective (Units.coeHom R)
    ⟨fun _ _ h => Units.ext h, fun x => ⟨(isUnit_of_finite_cancel x).unit, rfl⟩⟩

omit [IsCancelMul Q] in
private theorem finite_units : Finite Qˣ :=
  Finite.of_injective (fun u : Qˣ => (u : Q)) Units.val_injective

omit [IsCancelMul Q] in
private theorem hasEnoughRootsOfUnity_exponent : HasEnoughRootsOfUnity ℂ (Monoid.exponent Qˣ) := by
  have := finite_units (Q := Q)
  have : NeZero ((Monoid.exponent Qˣ : ℕ) : ℂ) :=
    ⟨Nat.cast_ne_zero.mpr Monoid.exponent_ne_zero_of_finite⟩
  infer_instance

private theorem card_units_eq_card : Nat.card Qˣ = Nat.card Q :=
  Nat.card_congr (unitsEquivOfFiniteCancel Q).toEquiv

theorem finite_complex_characters : Finite (Q →* ℂˣ) := by
  have := finite_units (Q := Q)
  have := hasEnoughRootsOfUnity_exponent (Q := Q)
  apply Nat.finite_of_card_ne_zero
  rw [Nat.card_congr ((unitsEquivOfFiniteCancel Q).monoidHomCongrLeft (N := ℂˣ)).symm.toEquiv,
    CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity, card_units_eq_card]
  exact Nat.card_pos.ne'

theorem card_complex_characters : Nat.card (Q →* ℂˣ) = Nat.card Q := by
  have := finite_units (Q := Q)
  have := hasEnoughRootsOfUnity_exponent (Q := Q)
  rw [Nat.card_congr ((unitsEquivOfFiniteCancel Q).monoidHomCongrLeft (N := ℂˣ)).symm.toEquiv,
    CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity, card_units_eq_card]

theorem norm_character_eq_one (χ : Q →* ℂˣ) (x : Q) : ‖(χ x : ℂ)‖ = 1 := by
  have := finite_units (Q := Q)
  have hu : (isUnit_of_finite_cancel x).unit ^ Nat.card Qˣ = 1 := pow_card_eq_one'
  have hx : x ^ Nat.card Q = 1 := by
    rw [← card_units_eq_card (Q := Q), ← (isUnit_of_finite_cancel x).unit_spec, ← Units.val_pow_eq_pow_val, hu,
      Units.val_one]
  have h2 : (χ x : ℂ) ^ Nat.card Q = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← map_pow, hx, map_one, Units.val_one]
  exact Complex.norm_eq_one_of_pow_eq_one h2 Nat.card_pos.ne'

open scoped Classical in
theorem sum_characters_eq2 (x : Q) :
    ∑ᶠ χ : Q →* ℂˣ, (χ x : ℂ) = if x = 1 then (Nat.card Q : ℂ) else 0 := by
  have := finite_units (Q := Q)
  have := hasEnoughRootsOfUnity_exponent (Q := Q)
  have := finite_complex_characters (Q := Q)
  have : Fintype (Q →* ℂˣ) := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype]
  split_ifs with hx
  · subst hx
    simp only [map_one, Units.val_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    rw [← Nat.card_eq_fintype_card, card_complex_characters]
  · set u := (isUnit_of_finite_cancel x).unit with huDef
    have huEqX : (u : Q) = x := (isUnit_of_finite_cancel x).unit_spec
    have hu : u ≠ 1 := by
      intro h
      apply hx
      rw [← huEqX, h, Units.val_one]
    obtain ⟨φ, hφ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity Qˣ ℂ hu
    set ψ : Q →* ℂˣ := φ.comp (unitsEquivOfFiniteCancel Q).symm.toMonoidHom with hPsiDef
    have hsymm : (unitsEquivOfFiniteCancel Q).symm x = u := by
      rw [MulEquiv.symm_apply_eq]
      exact huEqX.symm
    have hψ : ψ x ≠ 1 := by
      simp only [hPsiDef, MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom, Function.comp_apply, hsymm]
      exact hφ
    have key : (ψ x : ℂ) * ∑ χ : Q →* ℂˣ, (χ x : ℂ) = ∑ χ : Q →* ℂˣ, (χ x : ℂ) := by
      rw [Finset.mul_sum]
      exact Fintype.sum_equiv (Equiv.mulLeft ψ) _ _
        (fun χ => by simp [MonoidHom.mul_apply, Units.val_mul])
    have h0 : ((ψ x : ℂ) - 1) * ∑ χ : Q →* ℂˣ, (χ x : ℂ) = 0 := by
      rw [sub_mul, key, one_mul, sub_self]
    rcases mul_eq_zero.mp h0 with h | h
    · exact absurd (Units.val_eq_one.mp (sub_eq_zero.mp h)) hψ
    · exact h

end ResidueRing

end RayNormReciprocity

end Deduction2
