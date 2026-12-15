/- Reading edition
Uses the recurrence for reciprocal Γℝ to compute its shifted zero orders and derive
vanishing multiplicities for entire functions with specified gamma factors.
-/

module

public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
public import Mathlib.Analysis.Complex.CauchyIntegral

@[expose] public section

namespace ZetaTheory.AuxiliaryInterpolation.ReciprocalGamma

open Complex

theorem inv_gamma_real_shift_two (s : ℂ) :
    (Gammaℝ s)⁻¹ = s / (2 * (Real.pi : ℂ)) * (Gammaℝ (s + 2))⁻¹ := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp [Gammaℝ_def, Complex.Gamma_zero]
  · have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have h1 : s / (2 * (Real.pi : ℂ)) * ((2 * (Real.pi : ℂ)) / s) = 1 := by field_simp
    have h2 : (Gammaℝ s * s / 2 / (Real.pi : ℂ))⁻¹ = (Gammaℝ s)⁻¹ * (2 * (Real.pi : ℂ) / s) := by
      rw [div_div, mul_div_assoc, mul_inv, inv_div]
    rw [Gammaℝ_add_two hs, h2]
    linear_combination (-(Gammaℝ s)⁻¹) * h1

theorem inv_gamma_real_shift_product (n : ℕ) (s : ℂ) :
    (Gammaℝ s)⁻¹ = (∏ k ∈ Finset.range (n + 1), (s + 2 * (k : ℂ)) / (2 * (Real.pi : ℂ))) *
      (Gammaℝ (s + 2 * ((n : ℂ) + 1)))⁻¹ := by
  induction n with
  | zero =>
    rw [Finset.prod_range_one, inv_gamma_real_shift_two s]
    simp only [Nat.cast_zero, mul_zero, add_zero, zero_add, mul_one]
  | succ n ih =>
    rw [ih, inv_gamma_real_shift_two (s + 2 * ((n : ℂ) + 1)), Finset.prod_range_succ _ (n + 1)]
    have e : s + 2 * ((n : ℂ) + 1) + 2 = s + 2 * (((n + 1 : ℕ) : ℂ) + 1) := by push_cast; ring
    rw [e]
    push_cast
    ring

theorem differentiable_inv_gamma_real_shift (c : ℂ) : Differentiable ℂ (fun s : ℂ => (Gammaℝ (s + c))⁻¹) := by
  have hc : Differentiable ℂ (fun s : ℂ => s + c) := differentiable_id.add_const c
  exact differentiable_Gammaℝ_inv.comp hc

theorem order_one_of_neg_even_shift (c z : ℂ) (h : ∃ n : ℕ, z + c = -(2 * (n : ℂ))) :
    analyticOrderAt (fun s : ℂ => (Gammaℝ (s + c))⁻¹) z = 1 := by
  obtain ⟨n, hn⟩ := h
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h2π : (2 * (Real.pi : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero hπ
  have hf : AnalyticAt ℂ (fun s : ℂ => (Gammaℝ (s + c))⁻¹) z := (differentiable_inv_gamma_real_shift c).analyticAt z
  have hP : Differentiable ℂ
      (fun w : ℂ => ∏ k ∈ Finset.range n, (w + c + 2 * (k : ℂ)) / (2 * (Real.pi : ℂ))) := by
    fun_prop
  have hQ : Differentiable ℂ (fun w : ℂ => (Gammaℝ (w + (c + 2 * ((n : ℂ) + 1))))⁻¹) :=
    differentiable_inv_gamma_real_shift _
  rw [← Nat.cast_one, hf.analyticOrderAt_eq_natCast]
  refine ⟨fun w => (∏ k ∈ Finset.range n, (w + c + 2 * (k : ℂ)) / (2 * (Real.pi : ℂ))) *
      (1 / (2 * (Real.pi : ℂ))) * (Gammaℝ (w + (c + 2 * ((n : ℂ) + 1))))⁻¹,
    ((hP.mul_const _).mul hQ).analyticAt z, ?_, ?_⟩
  · have hz2 : z + (c + 2 * ((n : ℂ) + 1)) = 2 := by linear_combination hn
    refine mul_ne_zero (mul_ne_zero ?_ (one_div_ne_zero h2π)) (inv_ne_zero ?_)
    · rw [Finset.prod_ne_zero_iff]
      intro k hk
      refine div_ne_zero ?_ h2π
      have hkNeN : (k : ℂ) ≠ n := by exact_mod_cast (Finset.mem_range.mp hk).ne
      intro h0
      apply hkNeN
      linear_combination h0 / 2 - hn / 2
    · rw [hz2]
      exact Gammaℝ_ne_zero_of_re_pos (by norm_num)
  · refine Filter.Eventually.of_forall fun w => ?_
    simp only [smul_eq_mul, pow_one]
    rw [inv_gamma_real_shift_product n (w + c), Finset.prod_range_succ]
    have e : w + c + 2 * ((n : ℂ) + 1) = w + (c + 2 * ((n : ℂ) + 1)) := by ring
    rw [e]
    have hzEqNegTwoNSubC : z = -(2 * (n : ℂ)) - c := by linear_combination hn
    rw [hzEqNegTwoNSubC]
    ring

theorem analytic_order_inv_gamma_real_shift_eq_zero (c z : ℂ) (h : ¬ ∃ n : ℕ, z + c = -(2 * (n : ℂ))) :
    analyticOrderAt (fun s : ℂ => (Gammaℝ (s + c))⁻¹) z = 0 := by
  exact analyticOrderAt_eq_zero.2 (Or.inr (inv_ne_zero fun h0 => h (Gammaℝ_eq_zero_iff.mp h0)))

end ZetaTheory.AuxiliaryInterpolation.ReciprocalGamma

namespace ZetaTheory.AuxiliaryInterpolation

open Complex

open scoped Classical in
theorem order_of_completed_function_ne_zero (F Ξ : ℂ → ℂ) (e a b : ℕ) (hF : Differentiable ℂ F)
    (hXiDiff2 : Differentiable ℂ Ξ) (hFNonzero : ∀ s : ℂ, 1 < s.re → F s ≠ 0)
    (heq : ∀ s : ℂ, 0 < s.re → Ξ s = s ^ e * Gammaℝ s ^ a * Gammaℝ (s + 1) ^ b * F s)
    (z : ℂ) (hz : Ξ z ≠ 0) :
    (analyticOrderNatAt F z : ℤ) =
      (if ∃ n : ℕ, z = -(2 * n : ℂ) then (a : ℤ) else 0) +
        (if ∃ n : ℕ, z = -(2 * n + 1 : ℂ) then (b : ℤ) else 0) - (if z = 0 then (e : ℤ) else 0) := by
  have hGammaInvDiff : Differentiable ℂ (fun s : ℂ => (Gammaℝ s)⁻¹) := differentiable_Gammaℝ_inv
  have hGammaShiftInvDiff : Differentiable ℂ (fun s : ℂ => (Gammaℝ (s + 1))⁻¹) := ReciprocalGamma.differentiable_inv_gamma_real_shift 1
  have hIdDiff : Differentiable ℂ (fun s : ℂ => s) := differentiable_id
  have hXiGammaProductDiff : Differentiable ℂ
      (Ξ * ((fun s : ℂ => (Gammaℝ s)⁻¹) ^ a * (fun s : ℂ => (Gammaℝ (s + 1))⁻¹) ^ b)) :=
    hXiDiff2.mul ((hGammaInvDiff.pow a).mul (hGammaShiftInvDiff.pow b))
  have hIdPowMulFDiff : Differentiable ℂ ((fun s : ℂ => s) ^ e * F) := (hIdDiff.pow e).mul hF
  have hXiGammaProductEq : Ξ * ((fun s : ℂ => (Gammaℝ s)⁻¹) ^ a * (fun s : ℂ => (Gammaℝ (s + 1))⁻¹) ^ b) =
      (fun s : ℂ => s) ^ e * F := by
    refine AnalyticOnNhd.eq_of_eventuallyEq (𝕜 := ℂ) (z₀ := 1) (fun x _ => hXiGammaProductDiff.analyticAt x)
      (fun x _ => hIdPowMulFDiff.analyticAt x) ?_
    have hU : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hU.mem_nhds (show (0 : ℝ) < (1 : ℂ).re by simp)] with s hs
    have hs' : (0 : ℝ) < s.re := hs
    have h1 : Gammaℝ s ≠ 0 := Gammaℝ_ne_zero_of_re_pos hs'
    have h2 : Gammaℝ (s + 1) ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
    simp only [Pi.mul_apply, Pi.pow_apply]
    rw [heq s hs', inv_pow, inv_pow]
    field_simp
  have hXiOrderZero : analyticOrderAt Ξ z = 0 := analyticOrderAt_eq_zero.2 (Or.inr hz)
  have hA : analyticOrderAt (fun s : ℂ => (Gammaℝ s)⁻¹) z =
      if ∃ n : ℕ, z = -(2 * n : ℂ) then 1 else 0 := by
    have e0 : (fun s : ℂ => (Gammaℝ s)⁻¹) = fun s : ℂ => (Gammaℝ (s + 0))⁻¹ := by
      simp only [add_zero]
    rw [e0]
    split_ifs with h
    · exact ReciprocalGamma.order_one_of_neg_even_shift 0 z (by simpa only [add_zero] using h)
    · exact ReciprocalGamma.analytic_order_inv_gamma_real_shift_eq_zero 0 z (by simpa only [add_zero] using h)
  have hB : analyticOrderAt (fun s : ℂ => (Gammaℝ (s + 1))⁻¹) z =
      if ∃ n : ℕ, z = -(2 * n + 1 : ℂ) then 1 else 0 := by
    have hiff : (∃ n : ℕ, z + 1 = -(2 * (n : ℂ))) ↔ ∃ n : ℕ, z = -(2 * n + 1 : ℂ) :=
      exists_congr fun n => ⟨fun h => by linear_combination h, fun h => by linear_combination h⟩
    split_ifs with h
    · exact ReciprocalGamma.order_one_of_neg_even_shift 1 z (hiff.2 h)
    · exact ReciprocalGamma.analytic_order_inv_gamma_real_shift_eq_zero 1 z (fun h' => h (hiff.1 h'))
  have hI : analyticOrderAt (fun s : ℂ => s) z = if z = 0 then 1 else 0 := by
    split_ifs with h
    · subst h
      exact analyticOrderAt_id
    · exact analyticOrderAt_eq_zero.2 (Or.inr h)
  have hL := analyticOrderAt_mul (hXiDiff2.analyticAt z)
    (((hGammaInvDiff.pow a).mul (hGammaShiftInvDiff.pow b)).analyticAt z)
  rw [analyticOrderAt_mul ((hGammaInvDiff.pow a).analyticAt z) ((hGammaShiftInvDiff.pow b).analyticAt z),
    analyticOrderAt_pow (hGammaInvDiff.analyticAt z), analyticOrderAt_pow (hGammaShiftInvDiff.analyticAt z), hXiOrderZero, zero_add,
    hXiGammaProductEq, analyticOrderAt_mul ((hIdDiff.pow e).analyticAt z) (hF.analyticAt z),
    analyticOrderAt_pow (hIdDiff.analyticAt z), hA, hB, hI] at hL
  have hfin : analyticOrderAt F z ≠ ⊤ := by
    intro htop
    rw [htop] at hL
    split_ifs at hL <;> simp at hL <;> exact absurd hL.symm (by simp)
  rw [← Nat.cast_analyticOrderNatAt hfin] at hL
  split_ifs at hL ⊢ <;> simp at hL <;> (try norm_cast at hL) <;> omega

theorem exists_entire_inv_gamma_product (m a b : ℕ) (hm : m ≤ a) :
    ∃ W : ℂ → ℂ, Differentiable ℂ W ∧ ∀ s : ℂ, 0 < s.re →
      W s = (s ^ m * Gammaℝ s ^ a * Gammaℝ (s + 1) ^ b)⁻¹ ∧ W s ≠ 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hGammaInvDiff : Differentiable ℂ (fun s : ℂ => (Gammaℝ s)⁻¹) := differentiable_Gammaℝ_inv
  have hGammaShiftInvDiff : Differentiable ℂ (fun s : ℂ => (Gammaℝ (s + 1))⁻¹) := ReciprocalGamma.differentiable_inv_gamma_real_shift 1
  have hInvGammaShiftTwoDiff : Differentiable ℂ (fun s : ℂ => (Gammaℝ (s + 2))⁻¹) := ReciprocalGamma.differentiable_inv_gamma_real_shift 2
  refine ⟨fun s => (Gammaℝ s)⁻¹ ^ k * ((Gammaℝ (s + 2))⁻¹ / (2 * (Real.pi : ℂ))) ^ m *
      (Gammaℝ (s + 1))⁻¹ ^ b, ((hGammaInvDiff.pow k).mul ((hInvGammaShiftTwoDiff.div_const _).pow m)).mul (hGammaShiftInvDiff.pow b), ?_⟩
  intro s hs
  have hs0 : s ≠ 0 := fun h => by rw [h, Complex.zero_re] at hs; exact lt_irrefl 0 hs
  have h1 : Gammaℝ s ≠ 0 := Gammaℝ_ne_zero_of_re_pos hs
  have h2 : Gammaℝ (s + 1) ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
  have h3 : Gammaℝ (s + 2) ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
  have step : (Gammaℝ (s + 2))⁻¹ / (2 * (Real.pi : ℂ)) = (s * Gammaℝ s)⁻¹ := by
    rw [Gammaℝ_add_two hs0]
    field_simp
  refine ⟨?_, ?_⟩
  · simp only []
    rw [step]
    simp only [mul_inv, inv_pow, mul_pow, pow_add]
    ring
  · exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (inv_ne_zero h1))
      (pow_ne_zero _ (div_ne_zero (inv_ne_zero h3) (mul_ne_zero two_ne_zero hπ))))
      (pow_ne_zero _ (inv_ne_zero h2))

end ZetaTheory.AuxiliaryInterpolation
