/- Reading edition
Defines a Hecke character on algebraic integers via principal ideals twisted by real-place
signs, proves multiplicativity, unit equivariance and boundedness, and defines its average
over residues modulo the modulus.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.H.HeckeThetaAndTraceDualDefinitions
import P.Analytic.R.RealPlaceSignCharacters

namespace Deduction2

namespace HeckeAnalysis

open NumberField NumberField.InfinitePlace Complex

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

open Ideal Classical in
noncomputable def elementCharacter (c : HeckeCharacter K) (a : 𝓞 K) : ℂ :=
  if a = 0 then (if c.modulus = ⊤ then 1 else 0) else c.toFun (span {a}) * realPlaceSignProduct c.realSignPlaces (a : K)

noncomputable def averagedElementCharacter (c : HeckeCharacter K) : ℂ :=
  (Nat.card (𝓞 K ⧸ c.modulus) : ℂ)⁻¹ * ∑ᶠ x : 𝓞 K ⧸ c.modulus, elementCharacter c (Quotient.out x)

open Ideal in
private theorem toFun_span_eq_sign_of_trivial (c : HeckeCharacter K) (h : c.modulus = ⊤) {b : 𝓞 K} (hb : b ≠ 0) :
    c.toFun (span {b}) = realPlaceSignProduct c.realSignPlaces (b : K) := by
  have hm : b - 1 ∈ c.modulus := by rw [h]; exact Submodule.mem_top
  rw [c.map_span b hb hm]
  rfl

omit [NumberField K] in
private theorem coe_ne_zero_of_ne_zero3 {a : 𝓞 K} (ha : a ≠ 0) : (a : K) ≠ 0 := by
  exact_mod_cast ha

open Ideal Classical in
theorem elementCharacter_mul (c : HeckeCharacter K) (a b : 𝓞 K) : elementCharacter c (a * b) = elementCharacter c a * elementCharacter c b := by
  by_cases ha : a = 0
  · subst ha
    by_cases hb : b = 0
    · subst hb
      simp only [elementCharacter, mul_zero, ite_true]
      split_ifs <;> simp
    · simp only [elementCharacter, zero_mul, ite_true, if_neg hb]
      split_ifs with h
      · rw [toFun_span_eq_sign_of_trivial c h hb, realPlaceSignProduct_mul_self _ (coe_ne_zero_of_ne_zero3 hb), one_mul]
      · simp
  · by_cases hb : b = 0
    · subst hb
      simp only [elementCharacter, mul_zero, ite_true, if_neg ha]
      split_ifs with h
      · rw [toFun_span_eq_sign_of_trivial c h ha, realPlaceSignProduct_mul_self _ (coe_ne_zero_of_ne_zero3 ha), mul_one]
      · simp
    · have hab : a * b ≠ 0 := mul_ne_zero ha hb
      simp only [elementCharacter, if_neg ha, if_neg hb, if_neg hab]
      rw [← Ideal.span_singleton_mul_span_singleton, c.map_mul]
      have : ((a * b : 𝓞 K) : K) = (a : K) * (b : K) := by push_cast; rfl
      rw [this, realPlaceSignProduct_mul _ (coe_ne_zero_of_ne_zero3 ha) (coe_ne_zero_of_ne_zero3 hb)]
      ring

open Ideal Classical in
theorem elementCharacter_unit_mul (c : HeckeCharacter K) (ε : (𝓞 K)ˣ) (a : 𝓞 K) :
    elementCharacter c ((ε : 𝓞 K) * a) = realPlaceSignProduct c.realSignPlaces ((ε : 𝓞 K) : K) * elementCharacter c a := by
  have he : (ε : 𝓞 K) ≠ 0 := Units.ne_zero ε
  by_cases ha : a = 0
  · subst ha
    simp only [elementCharacter, mul_zero, ite_true]
    split_ifs with h
    · have h1 := toFun_span_eq_sign_of_trivial c h he
      rw [Ideal.span_singleton_eq_top.mpr ε.isUnit, c.map_top] at h1
      rw [← h1, mul_one]
    · simp
  · have hEpsilonMulANeZero : (ε : 𝓞 K) * a ≠ 0 := mul_ne_zero he ha
    simp only [elementCharacter, if_neg ha, if_neg hEpsilonMulANeZero]
    rw [Ideal.span_singleton_mul_left_unit ε.isUnit a]
    have : (((ε : 𝓞 K) * a : 𝓞 K) : K) = ((ε : 𝓞 K) : K) * (a : K) := by push_cast; rfl
    rw [this, realPlaceSignProduct_mul _ (coe_ne_zero_of_ne_zero3 he) (coe_ne_zero_of_ne_zero3 ha)]
    ring

open Classical in
theorem norm_elementCharacter_le_one (c : HeckeCharacter K) (a : 𝓞 K) : ‖elementCharacter c a‖ ≤ 1 := by
  unfold elementCharacter
  split_ifs with h1 h2
  · simp
  · simp
  · rw [norm_mul, norm_realPlaceSignProduct _ (coe_ne_zero_of_ne_zero3 h1), mul_one]
    exact c.norm_le_one _

open Ideal Classical in
theorem toFun_span_eq_mul_sign (c : HeckeCharacter K) {a : 𝓞 K} (ha : a ≠ 0) :
    c.toFun (span {a}) = elementCharacter c a * realPlaceSignProduct c.realSignPlaces (a : K) := by
  simp only [elementCharacter, if_neg ha]
  rw [mul_assoc, realPlaceSignProduct_mul_self _ (coe_ne_zero_of_ne_zero3 ha), mul_one]

end HeckeAnalysis

end Deduction2
