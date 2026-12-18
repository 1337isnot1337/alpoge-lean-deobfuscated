/- Reading edition
Shows that inverse character values sum to zero over coprime ideal class representatives
for a nonprincipal character trivial on coprime principal ideals.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.H.HeckeThetaAndTraceDualDefinitions
import P.Analytic.H.HeckeCharacterClassInvariance

namespace Deduction2

namespace HeckeAnalysis

open NumberField NumberField.InfinitePlace Complex

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

open Ideal in
theorem sum_inv_class_character_eq_zero (c : HeckeCharacter K)
    (hc : ∀ a : 𝓞 K, a ≠ 0 → IsCoprime (span {a}) c.modulus → c.toFun (span {a}) = 1)
    (hnp : ¬ c.IsPrincipalCharacter) {ι : Type*} [Fintype ι] (J : ι → (Ideal (𝓞 K))⁰)
    (hIndexJ : Function.Bijective fun i ↦ ClassGroup.mk0 (J i))
    (hcop : ∀ i, IsCoprime (J i : Ideal (𝓞 K)) c.modulus) :
    ∑ i, (c.toFun (J i))⁻¹ = 0 := by
  classical
  let e := Equiv.ofBijective _ hIndexJ
  have key : ∀ I : (Ideal (𝓞 K))⁰, IsCoprime (I : Ideal (𝓞 K)) c.modulus →
      c.toFun I = c.toFun (J (e.symm (ClassGroup.mk0 I))) := by
    intro I hI
    exact heckeChar_eq_of_same_class c hc (e.apply_symm_apply (ClassGroup.mk0 I)).symm hI (hcop _)
  obtain ⟨witnessIdeal, hI0, hCoprimeModulus, hCharNeOne⟩ :
      ∃ I : Ideal (𝓞 K), I ≠ ⊥ ∧ IsCoprime I c.modulus ∧ c.toFun I ≠ 1 := by
    unfold HeckeCharacter.IsPrincipalCharacter at hnp
    push Not at hnp
    exact hnp
  have hIdealMemNonZeroDivisors : witnessIdeal ∈ (Ideal (𝓞 K))⁰ := mem_nonZeroDivisors_of_ne_zero hI0
  let idealNZD : (Ideal (𝓞 K))⁰ := ⟨witnessIdeal, hIdealMemNonZeroDivisors⟩
  have hsum : ∑ i, (c.toFun (J i))⁻¹ = ∑ C : ClassGroup (𝓞 K), (c.toFun (J (e.symm C)))⁻¹ :=
    (e.symm.sum_comp (fun i => (c.toFun (J i))⁻¹)).symm
  have hshift : ∀ C : ClassGroup (𝓞 K), c.toFun (J (e.symm (ClassGroup.mk0 idealNZD * C))) =
      c.toFun witnessIdeal * c.toFun (J (e.symm C)) := by
    intro C
    have hProdCoprimeModulus : IsCoprime ((idealNZD * J (e.symm C) : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) c.modulus := by
      rw [Submonoid.coe_mul]
      exact IsCoprime.mul_left hCoprimeModulus (hcop _)
    have h1 := key (idealNZD * J (e.symm C)) hProdCoprimeModulus
    have h2 : ClassGroup.mk0 (J (e.symm C)) = C := e.apply_symm_apply C
    rw [map_mul, h2] at h1
    rw [← h1, Submonoid.coe_mul, c.map_mul]
  have hS : ∑ C : ClassGroup (𝓞 K), (c.toFun (J (e.symm C)))⁻¹ =
      (c.toFun witnessIdeal)⁻¹ * ∑ C : ClassGroup (𝓞 K), (c.toFun (J (e.symm C)))⁻¹ := by
    calc ∑ C : ClassGroup (𝓞 K), (c.toFun (J (e.symm C)))⁻¹
        = ∑ C : ClassGroup (𝓞 K), (c.toFun (J (e.symm (ClassGroup.mk0 idealNZD * C))))⁻¹ :=
          (Equiv.sum_comp (Equiv.mulLeft (ClassGroup.mk0 idealNZD))
            (fun C => (c.toFun (J (e.symm C)))⁻¹)).symm
      _ = ∑ C : ClassGroup (𝓞 K), (c.toFun witnessIdeal)⁻¹ * (c.toFun (J (e.symm C)))⁻¹ := by
          refine Finset.sum_congr rfl fun C _ => ?_
          rw [hshift, mul_inv]
      _ = (c.toFun witnessIdeal)⁻¹ * ∑ C : ClassGroup (𝓞 K), (c.toFun (J (e.symm C)))⁻¹ := by
          rw [Finset.mul_sum]
  have hne' : (c.toFun witnessIdeal)⁻¹ ≠ 1 := fun h => hCharNeOne (inv_eq_one.1 h)
  rw [hsum]
  have h0 : (1 - (c.toFun witnessIdeal)⁻¹) * ∑ C : ClassGroup (𝓞 K), (c.toFun (J (e.symm C)))⁻¹ = 0 := by
    rw [sub_mul, one_mul, ← hS, sub_self]
  rcases mul_eq_zero.1 h0 with h | h
  · exact absurd (sub_eq_zero.1 h).symm hne'
  · exact h

end HeckeAnalysis

end Deduction2
