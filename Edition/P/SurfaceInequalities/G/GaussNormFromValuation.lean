/- Reading edition
Turns a real-valued valuation into a nonarchimedean absolute value, identifies the
polynomial weight with a Gauss norm of the Taylor expansion, and proves all Gauss norm
properties.
-/

import P.AdditionalResults.D.DualInternalImportBarrel

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.Val

open Polynomial
open scoped NNReal

namespace GaussNormFacts

variable {k : Type} [Field k] (β : Valuation k ℝ≥0)

def absValueOfValuation : AbsoluteValue k ℝ where
  toFun a := (β a : ℝ)
  map_mul' a b := by simp
  nonneg' a := NNReal.coe_nonneg _
  eq_zero' a := by simp
  add_le' a b := by
    have h : β (a + b) ≤ max (β a) (β b) := β.map_add a b
    have h' : (β (a + b) : ℝ) ≤ max (β a : ℝ) (β b : ℝ) := by exact_mod_cast h
    exact h'.trans (max_le_add_of_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _))

theorem abs_value_of_valuation_apply (a : k) : absValueOfValuation β a = (β a : ℝ) := rfl

theorem is_nonarchimedean_abs_value : IsNonarchimedean (absValueOfValuation β) := by
  intro a b
  simp only [abs_value_of_valuation_apply]
  exact_mod_cast β.map_add a b

theorem eq_gauss_norm_taylor (p : k[X]) (c : k) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    taylorGaussNorm (valuationReal β) p c ρ = (taylor c p).gaussNorm (absValueOfValuation β) ρ := by
  unfold taylorGaussNorm
  apply le_antisymm
  · exact ciSup_le fun j => (taylor c p).le_gaussNorm (absValueOfValuation β) hρ j
  · obtain ⟨i, hi⟩ := (taylor c p).exists_eq_gaussNorm (absValueOfValuation β) ρ
    rw [hi]
    refine le_ciSup (f := fun j => valuationReal β ((taylor c p).coeff j) * ρ ^ j)
      ⟨(taylor c p).gaussNorm (absValueOfValuation β) ρ, ?_⟩ i
    rintro _ ⟨j, rfl⟩
    exact (taylor c p).le_gaussNorm (absValueOfValuation β) hρ j

theorem valuation_nat_cast_le_one15 (n : ℕ) : β (n : k) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    exact β.map_add_le ih (by simp)

theorem taylor_derivative (c : k) (p : k[X]) : taylor c (derivative p) = derivative (taylor c p) := by
  simp [taylor_apply, derivative_comp]

theorem weighted_taylor_coeff_le_gauss_norm (c : k) {ρ : ℝ} (hρ : 0 ≤ ρ) (p : k[X]) (j : ℕ) :
    β ((taylor c p).coeff j) * ρ ^ j ≤ taylorGaussNorm (valuationReal β) p c ρ := by
  rw [eq_gauss_norm_taylor β p c hρ]
  exact (taylor c p).le_gaussNorm (absValueOfValuation β) hρ j

theorem exists_gauss_norm_eq_weighted_coeff (c : k) {ρ : ℝ} (hρ : 0 ≤ ρ) (p : k[X]) :
    ∃ j, taylorGaussNorm (valuationReal β) p c ρ = β ((taylor c p).coeff j) * ρ ^ j := by
  rw [eq_gauss_norm_taylor β p c hρ]
  exact (taylor c p).exists_eq_gaussNorm (absValueOfValuation β) ρ

end GaussNormFacts

open GaussNormFacts in
theorem gauss_norm_properties_proof : GaussNormStep := by
  intro k _ β c ρ hρ
  have h0 : (0 : ℝ) ≤ ρ := hρ.le
  refine ⟨weighted_taylor_coeff_le_gauss_norm β c h0, exists_gauss_norm_eq_weighted_coeff β c h0, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p
    rw [eq_gauss_norm_taylor β p c h0, gaussNorm_eq_zero_iff _ _ (fun x hx => by simpa [abs_value_of_valuation_apply] using hx) hρ,
      taylor_eq_zero]
  · intro p q
    rw [eq_gauss_norm_taylor β _ c h0, eq_gauss_norm_taylor β p c h0, eq_gauss_norm_taylor β q c h0, map_add]
    exact isNonarchimedean_gaussNorm _ (is_nonarchimedean_abs_value β) h0 _ _
  · intro p q
    rw [eq_gauss_norm_taylor β _ c h0, eq_gauss_norm_taylor β p c h0, eq_gauss_norm_taylor β q c h0, taylor_mul]
    exact gaussNorm_mul (is_nonarchimedean_abs_value β) hρ _ _
  · intro a
    rw [eq_gauss_norm_taylor β _ c h0, taylor_C, gaussNorm_C, abs_value_of_valuation_apply]
  · intro a
    have ht : taylor c (X - C a) = X + C (c - a) := by
      rw [map_sub, taylor_X, taylor_C, C_sub]; ring
    apply le_antisymm
    · obtain ⟨j, hj⟩ := exists_gauss_norm_eq_weighted_coeff β c h0 (X - C a)
      rw [hj, ht]
      rcases j with _ | _ | j
      · simp
      · simp
      · simp only [coeff_add, coeff_X, coeff_C]
        simp
    · apply max_le
      · have h1 := weighted_taylor_coeff_le_gauss_norm β c h0 (X - C a) 1
        rw [ht] at h1
        simpa using h1
      · have h1 := weighted_taylor_coeff_le_gauss_norm β c h0 (X - C a) 0
        rw [ht] at h1
        simpa using h1
  · intro p
    obtain ⟨j, hj⟩ := exists_gauss_norm_eq_weighted_coeff β c h0 (derivative p)
    rw [hj, taylor_derivative, coeff_derivative]
    calc (β ((taylor c p).coeff (j + 1) * ((j : k) + 1)) : ℝ) * ρ ^ j * ρ
        ≤ β ((taylor c p).coeff (j + 1)) * ρ ^ (j + 1) := by
          rw [pow_succ, ← mul_assoc, map_mul, NNReal.coe_mul]
          gcongr
          have := valuation_nat_cast_le_one15 β (j + 1)
          push_cast at this
          calc (β ((taylor c p).coeff (j + 1)) : ℝ) * β ((j : k) + 1)
              ≤ β ((taylor c p).coeff (j + 1)) * 1 := by gcongr; exact_mod_cast this
            _ = _ := mul_one _
      _ ≤ taylorGaussNorm (valuationReal β) p c ρ := weighted_taylor_coeff_le_gauss_norm β c h0 p (j + 1)

end ArithmeticCore.BogomolovMiyaokaYauTheory.Val
