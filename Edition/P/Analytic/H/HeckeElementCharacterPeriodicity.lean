/- Reading edition
Shows the element-level character attached to a Hecke character vanishes on the modulus,
equals 1 on elements congruent to 1, and is periodic modulo the modulus.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.H.HeckeThetaAndTraceDualDefinitions
import P.Analytic.H.HeckeElementCharacter

namespace Deduction2

namespace HeckeAnalysis

open NumberField NumberField.InfinitePlace Complex

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

omit [NumberField K] in
open Ideal in
private theorem isCoprime_span_iff_exists_inverse_mod (I : Ideal (𝓞 K)) (a : 𝓞 K) :
    IsCoprime (span {a}) I ↔ ∃ u : 𝓞 K, u * a - 1 ∈ I := by
  rw [Ideal.isCoprime_iff_exists]
  constructor
  · rintro ⟨i, hi, j, hj, hij⟩
    obtain ⟨u, rfl⟩ := Ideal.mem_span_singleton'.mp hi
    refine ⟨u, ?_⟩
    have : u * a - 1 = -j := by rw [← hij]; ring
    rw [this]
    exact I.neg_mem hj
  · rintro ⟨u, hu⟩
    refine ⟨u * a, Ideal.mem_span_singleton'.mpr ⟨u, rfl⟩, 1 - u * a, ?_, by ring⟩
    have : 1 - u * a = -(u * a - 1) := by ring
    rw [this]
    exact I.neg_mem hu

open Ideal in
private theorem elementCharacter_eq_one_of_modulus_top (c : HeckeCharacter K) (htop : c.modulus = ⊤) (a : 𝓞 K) :
    elementCharacter c a = 1 := by
  by_cases ha : a = 0
  · simp [elementCharacter, ha, htop]
  · have h1 : c.toFun (span {a}) = realPlaceSignProduct c.realSignPlaces (a : K) := by
      rw [c.map_span a ha (by rw [htop]; exact Submodule.mem_top)]
      rfl
    have ha' : (a : K) ≠ 0 := by exact_mod_cast ha
    simp only [elementCharacter, ha, ite_false]
    rw [h1, realPlaceSignProduct_mul_self _ ha']

open Ideal in
private theorem elementCharacter_eq_zero_of_mem_modulus (c : HeckeCharacter K) (htop : c.modulus ≠ ⊤) {a : 𝓞 K}
    (ha : a ∈ c.modulus) : elementCharacter c a = 0 := by
  by_cases h0 : a = 0
  · simp [elementCharacter, h0, htop]
  · have hNonzero : span {a} ≠ ⊥ := by
      rw [Ne, Ideal.span_singleton_eq_bot]; exact h0
    have hnc : ¬ IsCoprime (span {a}) c.modulus := by
      rw [isCoprime_span_iff_exists_inverse_mod]
      rintro ⟨u, hu⟩
      apply htop
      rw [Ideal.eq_top_iff_one]
      have : (1 : 𝓞 K) = u * a - (u * a - 1) := by ring
      rw [this]
      exact c.modulus.sub_mem (c.modulus.mul_mem_left u ha) hu
    have hz : c.toFun (span {a}) = 0 := ((c.eq_zero_iff _ hNonzero).mpr hnc)
    simp only [elementCharacter, h0, ite_false]
    rw [hz, zero_mul]

open Ideal in
private theorem elementCharacter_eq_one_of_sub_one_mem (c : HeckeCharacter K) {x : 𝓞 K} (hx : x ≠ 0)
    (h : x - 1 ∈ c.modulus) : elementCharacter c x = 1 := by
  have h1 : c.toFun (span {x}) = realPlaceSignProduct c.realSignPlaces (x : K) := by
    rw [c.map_span x hx h]
    rfl
  have hx' : (x : K) ≠ 0 := by exact_mod_cast hx
  simp only [elementCharacter, hx, ite_false]
  rw [h1, realPlaceSignProduct_mul_self _ hx']

open Ideal in
theorem elementCharacter_congr_modulus (c : HeckeCharacter K) {a b : 𝓞 K} (h : a - b ∈ c.modulus) :
    elementCharacter c a = elementCharacter c b := by
  by_cases htop : c.modulus = ⊤
  · rw [elementCharacter_eq_one_of_modulus_top c htop, elementCharacter_eq_one_of_modulus_top c htop]
  by_cases haM : a ∈ c.modulus
  · have hBMem6 : b ∈ c.modulus := by
      have : b = a - (a - b) := by ring
      rw [this]; exact c.modulus.sub_mem haM h
    rw [elementCharacter_eq_zero_of_mem_modulus c htop haM, elementCharacter_eq_zero_of_mem_modulus c htop hBMem6]
  have hBMem6 : b ∉ c.modulus := by
    intro hb
    apply haM
    have : a = (a - b) + b := by ring
    rw [this]; exact c.modulus.add_mem h hb
  have ha0 : a ≠ 0 := fun h0 => haM (h0 ▸ c.modulus.zero_mem)
  have hBNeZero : b ≠ 0 := fun h0 => hBMem6 (h0 ▸ c.modulus.zero_mem)
  by_cases hCoprime15 : IsCoprime (span {a}) c.modulus
  · obtain ⟨u, hu⟩ := (isCoprime_span_iff_exists_inverse_mod _ a).mp hCoprime15
    have hUBSubOneMem : u * b - 1 ∈ c.modulus := by
      have : u * b - 1 = (u * a - 1) - u * (a - b) := by ring
      rw [this]
      exact c.modulus.sub_mem hu (c.modulus.mul_mem_left u h)
    have hNonzero : ∀ {x : 𝓞 K}, x - 1 ∈ c.modulus → x ≠ 0 := by
      intro x hx hx0
      apply htop
      rw [Ideal.eq_top_iff_one]
      have : (1 : 𝓞 K) = -(x - 1) := by rw [hx0]; ring
      rw [this]; exact c.modulus.neg_mem hx
    have hUAux := elementCharacter_eq_one_of_sub_one_mem c (hNonzero hu) hu
    have hUBAux := elementCharacter_eq_one_of_sub_one_mem c (hNonzero hUBSubOneMem) hUBSubOneMem
    rw [elementCharacter_mul] at hUAux hUBAux
    have hu0 : elementCharacter c u ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hUAux; exact zero_ne_one hUAux
    exact mul_left_cancel₀ hu0 (hUAux.trans hUBAux.symm)
  · have hcb : ¬ IsCoprime (span {b}) c.modulus := by
      intro hcb
      apply hCoprime15
      obtain ⟨u, hu⟩ := (isCoprime_span_iff_exists_inverse_mod _ b).mp hcb
      refine (isCoprime_span_iff_exists_inverse_mod _ a).mpr ⟨u, ?_⟩
      have : u * a - 1 = (u * b - 1) + u * (a - b) := by ring
      rw [this]
      exact c.modulus.add_mem hu (c.modulus.mul_mem_left u h)
    have hna : span {a} ≠ ⊥ := by rw [Ne, Ideal.span_singleton_eq_bot]; exact ha0
    have hnb : span {b} ≠ ⊥ := by rw [Ne, Ideal.span_singleton_eq_bot]; exact hBNeZero
    have hSpanAEqZero : c.toFun (span {a}) = 0 := (c.eq_zero_iff _ hna).mpr hCoprime15
    have hSpanBEqZero : c.toFun (span {b}) = 0 := (c.eq_zero_iff _ hnb).mpr hcb
    simp only [elementCharacter, ha0, hBNeZero, ite_false]
    rw [hSpanAEqZero, hSpanBEqZero, zero_mul, zero_mul]

end HeckeAnalysis

end Deduction2
