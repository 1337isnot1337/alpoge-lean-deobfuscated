/- Reading edition
Defines a field function extending a Hecke element character on integers divided by its
value at J, and proves sign-twisted unit invariance, periodicity modulo modulus·J, and a
norm bound.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.H.HeckeThetaAndTraceDualDefinitions
import P.Analytic.H.HeckeElementCharacterPeriodicity

namespace Deduction2

namespace HeckeAnalysis

open NumberField NumberField.InfinitePlace Complex

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

open Classical in
noncomputable def scaledElementChar (c : HeckeCharacter K) (J : Ideal (𝓞 K)) (x : K) : ℂ :=
  if h : ∃ a : 𝓞 K, (a : K) = x then elementCharacter c h.choose / c.toFun J else 0

theorem scaledElementChar_coe (c : HeckeCharacter K) (J : Ideal (𝓞 K)) (a : 𝓞 K) :
    scaledElementChar c J (a : K) = elementCharacter c a / c.toFun J := by
  have h : ∃ b : 𝓞 K, (b : K) = (a : K) := ⟨a, rfl⟩
  have hb : h.choose = a := RingOfIntegers.ext h.choose_spec
  unfold scaledElementChar
  rw [dite_eq_left h, hb]

theorem scaledElementChar_unit_mul (c : HeckeCharacter K) (J : Ideal (𝓞 K)) (ε : (𝓞 K)ˣ) (x : K) :
    scaledElementChar c J ((ε : 𝓞 K) * x) * realPlaceSignProduct c.realSignPlaces ((ε : 𝓞 K) : K) = scaledElementChar c J x := by
  have hε : ((ε : 𝓞 K) : K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr ε.ne_zero
  by_cases hx : ∃ a : 𝓞 K, (a : K) = x
  · obtain ⟨a, rfl⟩ := hx
    have e : ((ε : 𝓞 K) : K) * (a : K) = (((ε : 𝓞 K) * a : 𝓞 K) : K) := by push_cast; rfl
    rw [e, scaledElementChar_coe, scaledElementChar_coe, elementCharacter_unit_mul]
    have hs := realPlaceSignProduct_mul_self c.realSignPlaces hε
    calc realPlaceSignProduct c.realSignPlaces ((ε : 𝓞 K) : K) * elementCharacter c a / c.toFun J * realPlaceSignProduct c.realSignPlaces ((ε : 𝓞 K) : K)
        = (realPlaceSignProduct c.realSignPlaces ((ε : 𝓞 K) : K) * realPlaceSignProduct c.realSignPlaces ((ε : 𝓞 K) : K)) * elementCharacter c a
            / c.toFun J := by ring
      _ = elementCharacter c a / c.toFun J := by rw [hs, one_mul]
  · have hx' : ¬ ∃ a : 𝓞 K, (a : K) = (ε : 𝓞 K) * x := by
      rintro ⟨b, hb⟩
      apply hx
      refine ⟨((ε⁻¹ : (𝓞 K)ˣ) : 𝓞 K) * b, ?_⟩
      have h1 : (((ε⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) * ((ε : 𝓞 K) : K) = 1 := by
        rw [← map_mul (algebraMap (𝓞 K) K), Units.inv_mul, map_one]
      calc ((((ε⁻¹ : (𝓞 K)ˣ) : 𝓞 K) * b : 𝓞 K) : K)
          = (((ε⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) * (b : K) := map_mul (algebraMap (𝓞 K) K) _ _
        _ = (((ε⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) * ((ε : 𝓞 K) : K) * x := by rw [hb, mul_assoc]
        _ = x := by rw [h1, one_mul]
    unfold scaledElementChar
    rw [dite_eq_right hx', dite_eq_right hx, zero_mul]

theorem scaledElementChar_add_modulus (c : HeckeCharacter K) (J : Ideal (𝓞 K)) {x m : K}
    (hx : x ∈ (J : FractionalIdeal (𝓞 K)⁰ K))
    (hm : m ∈ ((c.modulus * J : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K)) :
    scaledElementChar c J (x + m) = scaledElementChar c J x := by
  obtain ⟨x', hXPrimeMem, hxe⟩ := (FractionalIdeal.mem_coeIdeal (𝓞 K)⁰).mp hx
  obtain ⟨m', hm', hMPrimeCastEq⟩ := (FractionalIdeal.mem_coeIdeal (𝓞 K)⁰).mp hm
  have hle : c.modulus * J ≤ c.modulus := Ideal.mul_le_left
  have hm1 : m' ∈ c.modulus := hle hm'
  have ex : ((x' : 𝓞 K) : K) = x := hxe
  have e : (((x' + m' : 𝓞 K)) : K) = x + m := by
    rw [← hxe, ← hMPrimeCastEq]
    exact map_add (algebraMap (𝓞 K) K) x' m'
  have hs : (x' + m') - x' ∈ c.modulus := by
    rw [add_sub_cancel_left]
    exact hm1
  rw [← e, ← ex, scaledElementChar_coe, scaledElementChar_coe, elementCharacter_congr_modulus c hs]

theorem norm_scaledElementChar_le (c : HeckeCharacter K) (J : Ideal (𝓞 K)) (x : K) :
    ‖scaledElementChar c J x‖ ≤ ‖c.toFun J‖⁻¹ := by
  unfold scaledElementChar
  split_ifs with h
  · rw [norm_div, div_eq_mul_inv]
    exact mul_le_of_le_one_left (inv_nonneg.2 (norm_nonneg _)) (norm_elementCharacter_le_one c _)
  · rw [norm_zero]
    exact inv_nonneg.2 (norm_nonneg _)

end HeckeAnalysis

end Deduction2
