/- Reading edition
Bounds a twisted Gaussian sum over an arithmetic progression via Poisson-type comparison
with a Gaussian sum centred at the nearest integer.
-/

module
public import P.Arithmetic.U.UnaryThetaConcentrationStatements
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SumIntegralComparisons

public section

namespace ArithmeticCore.ExtendedVars.HasNormalizerImage

open Real

private theorem nat_gaussian_sum_le {A : ℝ} (hA : 0 < A) :
    Summable (fun k : ℕ => rexp (-A * (k : ℝ) ^ 2)) ∧
      ∑' k : ℕ, rexp (-A * (k : ℝ) ^ 2) ≤ 1 + √(π / A) / 2 := by
  have hnn : ∀ k : ℕ, 0 ≤ rexp (-A * (k : ℝ) ^ 2) := fun k => (exp_pos _).le
  have hint : ∀ m : ℕ, ∫ x in (0 : ℝ)..(0 + (m : ℝ)), rexp (-A * x ^ 2) ≤ √(π / A) / 2 := by
    intro m
    rw [zero_add, intervalIntegral.integral_of_le (Nat.cast_nonneg m), ← integral_gaussian_Ioi A]
    exact MeasureTheory.setIntegral_mono_set (integrable_exp_neg_mul_sq hA).integrableOn
      (MeasureTheory.ae_of_all _ fun x => (exp_pos (-A * x ^ 2)).le)
      (Set.Ioc_subset_Ioi_self).eventuallyLE
  have hsum : ∀ n : ℕ, ∑ i ∈ Finset.range n, rexp (-A * (i : ℝ) ^ 2) ≤ 1 + √(π / A) / 2 := by
    intro n
    rcases n with _ | m
    · simp only [Finset.range_zero, Finset.sum_empty]
      positivity
    · rw [Finset.sum_range_succ']
      have hanti : AntitoneOn (fun x : ℝ => rexp (-A * x ^ 2)) (Set.Icc 0 (0 + (m : ℝ))) := by
        intro x hx y hy hxy
        simp only
        apply exp_le_exp.mpr
        have hx0 := hx.1
        have hsq : x ^ 2 ≤ y ^ 2 := by nlinarith
        linarith [mul_le_mul_of_nonneg_left hsq hA.le]
      have h1 := hanti.sum_le_integral
      simp only [zero_add] at h1
      have h2 := hint m
      simp only [zero_add] at h2
      simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        exp_zero]
      push_cast at h1 ⊢
      linarith
  exact ⟨summable_of_sum_range_le hnn hsum, Real.tsum_le_of_sum_range_le hnn hsum⟩

private theorem shifted_gaussian_sum_le {A s : ℝ} (hA : 0 < A) (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 2) :
    Summable (fun n : ℤ => rexp (-A * ((n : ℝ) + s) ^ 2)) ∧
      ∑' n : ℤ, rexp (-A * ((n : ℝ) + s) ^ 2) ≤ (2 + √(π / A)) * rexp (-A * s ^ 2) := by
  obtain ⟨hS, hle⟩ := nat_gaussian_sum_le hA
  have hpos : ∀ k : ℕ, rexp (-A * (((k : ℤ) : ℝ) + s) ^ 2) ≤
      rexp (-A * s ^ 2) * rexp (-A * (k : ℝ) ^ 2) := by
    intro k
    rw [← exp_add, exp_le_exp]
    push_cast
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have : (k : ℝ) ^ 2 + s ^ 2 ≤ ((k : ℝ) + s) ^ 2 := by nlinarith [mul_nonneg hk hs0]
    linarith [mul_le_mul_of_nonneg_left this hA.le]
  have hneg : ∀ k : ℕ, rexp (-A * (((-((k : ℤ) + 1) : ℤ) : ℝ) + s) ^ 2) ≤
      rexp (-A * s ^ 2) * rexp (-A * (k : ℝ) ^ 2) := by
    intro k
    rw [← exp_add, exp_le_exp]
    push_cast
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have : (k : ℝ) ^ 2 + s ^ 2 ≤ (-((k : ℝ) + 1) + s) ^ 2 := by nlinarith [mul_nonneg hk hs0]
    linarith [mul_le_mul_of_nonneg_left this hA.le]
  have h1 : Summable (fun k : ℕ => rexp (-A * (((k : ℤ) : ℝ) + s) ^ 2)) :=
    (hS.mul_left _).of_nonneg_of_le (fun _ => (exp_pos _).le) hpos
  have h2 : Summable (fun k : ℕ => rexp (-A * (((-((k : ℤ) + 1) : ℤ) : ℝ) + s) ^ 2)) :=
    (hS.mul_left _).of_nonneg_of_le (fun _ => (exp_pos _).le) hneg
  set f : ℤ → ℝ := fun n => rexp (-A * ((n : ℝ) + s) ^ 2)
  refine ⟨Summable.of_nat_of_neg_add_one (f := f) h1 h2, ?_⟩
  rw [tsum_of_nat_of_neg_add_one (f := f) h1 h2]
  have hPosLe := h1.tsum_le_tsum hpos (hS.mul_left _)
  have hNegLe := h2.tsum_le_tsum hneg (hS.mul_left _)
  rw [tsum_mul_left] at hPosLe hNegLe
  have he : 0 < rexp (-A * s ^ 2) := exp_pos _
  linarith [mul_le_mul_of_nonneg_left hle he.le]

private theorem gaussian_sum_near_round_le {A : ℝ} (hA : 0 < A) (t : ℝ) :
    Summable (fun n : ℤ => rexp (-A * ((n : ℝ) - t) ^ 2)) ∧
      ∑' n : ℤ, rexp (-A * ((n : ℝ) - t) ^ 2) ≤
        (2 + √(π / A)) * rexp (-A * (t - round t) ^ 2) := by
  set δ := t - round t with hδ
  have hδ1 : |δ| ≤ 1 / 2 := abs_sub_round t
  obtain ⟨e, he⟩ : ∃ e : ℤ ≃ ℤ, ∀ n : ℤ,
      rexp (-A * (((e n : ℤ) : ℝ) - t) ^ 2) = rexp (-A * ((n : ℝ) + |δ|) ^ 2) := by
    rcases le_or_gt δ 0 with h | h
    · refine ⟨Equiv.addRight (round t), fun n => ?_⟩
      rw [abs_of_nonpos h]
      simp only [Equiv.coe_addRight]
      push_cast
      congr 3
      rw [hδ]
      ring
    · refine ⟨(Equiv.neg ℤ).trans (Equiv.addRight (round t)), fun n => ?_⟩
      rw [abs_of_pos h]
      simp only [Equiv.trans_apply, Equiv.neg_apply, Equiv.coe_addRight]
      push_cast
      congr 2
      rw [hδ]
      ring
  obtain ⟨hS, hle⟩ := shifted_gaussian_sum_le hA (abs_nonneg δ) hδ1
  have hfe : (fun n : ℤ => rexp (-A * ((n : ℝ) - t) ^ 2)) ∘ e =
      fun n : ℤ => rexp (-A * ((n : ℝ) + |δ|) ^ 2) := funext he
  refine ⟨(e.summable_iff).mp (hfe ▸ hS), ?_⟩
  rw [← e.tsum_eq, show (∑' n : ℤ, rexp (-A * (((e n : ℤ) : ℝ) - t) ^ 2)) =
    ∑' n : ℤ, rexp (-A * ((n : ℝ) + |δ|) ^ 2) from tsum_congr he]
  rw [← sq_abs δ]
  exact hle

private theorem norm_twisted_gaussian_tsum_le_dual {β θ : ℝ} (u₀ : ℤ) {M : ℕ} (hβ : 0 < β) (hM : 1 ≤ M) :
    ‖∑' j : ℤ, (exp (-β * ((u₀ : ℝ) + M * j) ^ 2) : ℂ) *
        Complex.exp (2 * π * Complex.I * ((u₀ : ℝ) + M * j) * θ)‖ ≤
      1 / √(β * M ^ 2 / π) * ∑' n : ℤ, rexp (-(π ^ 2 / (β * M ^ 2)) * ((n : ℝ) - M * θ) ^ 2) := by
  have hMPos : (0 : ℝ) < M := by exact_mod_cast hM
  have hRatioPos6 : 0 < β * (M : ℝ) ^ 2 / π := by positivity
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_ne_zero
  have hBetaNe : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ.ne'
  have hMNe : (M : ℂ) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
  set a : ℂ := ((β * M ^ 2 / π : ℝ) : ℂ) with ha
  set b : ℂ := ((-(β * u₀ * M / π) : ℝ) : ℂ) + Complex.I * ((M * θ : ℝ) : ℂ) with hb
  set C : ℂ := Complex.exp (((-(β * (u₀ : ℝ) ^ 2)) : ℝ) + ((2 * π * u₀ * θ : ℝ) : ℂ) * Complex.I)
    with hC
  have haRePos : 0 < a.re := by rw [ha, Complex.ofReal_re]; exact hRatioPos6
  have hTermEq : ∀ j : ℤ, (rexp (-β * ((u₀ : ℝ) + M * j) ^ 2) : ℂ) *
      Complex.exp (2 * π * Complex.I * ((u₀ : ℝ) + M * j) * θ) =
      C * Complex.exp (-π * a * (j : ℂ) ^ 2 + 2 * π * b * j) := by
    intro j
    rw [Complex.ofReal_exp, hC, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    rw [ha, hb]
    push_cast
    field_simp
    ring
  have hA : 0 < π ^ 2 / (β * M ^ 2) := by positivity
  obtain ⟨hS, -⟩ := gaussian_sum_near_round_le hA (M * θ)
  have hnorm : ∀ n : ℤ, ‖Complex.exp (-π / a * (n + Complex.I * b) ^ 2)‖ =
      rexp (β * (u₀ : ℝ) ^ 2) * rexp (-(π ^ 2 / (β * M ^ 2)) * ((n : ℝ) - M * θ) ^ 2) := by
    intro n
    have hca : -(π : ℂ) / a = ((-(π ^ 2 / (β * M ^ 2)) : ℝ) : ℂ) := by
      rw [ha]; push_cast; field_simp
    have hnb : (n : ℂ) + Complex.I * b =
        (((n : ℝ) - M * θ : ℝ) : ℂ) + ((-(β * u₀ * M / π) : ℝ) : ℂ) * Complex.I := by
      rw [hb]; push_cast; linear_combination ((M : ℂ) * θ) * Complex.I_sq
    have hw : -π / a * ((n : ℂ) + Complex.I * b) ^ 2 =
        ((-(π ^ 2 / (β * M ^ 2)) * (((n : ℝ) - M * θ) ^ 2 - (β * u₀ * M / π) ^ 2) : ℝ) : ℂ) +
        ((-(π ^ 2 / (β * M ^ 2)) * (2 * ((n : ℝ) - M * θ) * (-(β * u₀ * M / π))) : ℝ) : ℂ) *
          Complex.I := by
      rw [hca, hnb]
      push_cast
      linear_combination (-((π : ℂ) ^ 2 / (β * M ^ 2)) * (β * u₀ * M / π) ^ 2) * Complex.I_sq
    rw [Complex.norm_exp, hw, ← exp_add]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, mul_zero, mul_one, sub_zero, add_zero]
    congr 1
    field_simp
    ring
  have hSummable : Summable (fun n : ℤ => ‖Complex.exp (-π / a * (n + Complex.I * b) ^ 2)‖) :=
    (hS.mul_left (rexp (β * (u₀ : ℝ) ^ 2))).congr fun n => (hnorm n).symm
  have hNormC : ‖C‖ = rexp (-(β * (u₀ : ℝ) ^ 2)) := by
    rw [hC, Complex.norm_exp, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul,
      Complex.I_re, mul_zero, add_zero]
  have han : ‖1 / a ^ (1 / 2 : ℂ)‖ = 1 / √(β * M ^ 2 / π) := by
    rw [norm_div, norm_one, ha, Complex.norm_cpow_eq_rpow_re_of_pos hRatioPos6, Real.sqrt_eq_rpow]
    norm_num
  have heq : ∑' j : ℤ, (rexp (-β * ((u₀ : ℝ) + M * j) ^ 2) : ℂ) *
      Complex.exp (2 * π * Complex.I * ((u₀ : ℝ) + M * j) * θ) =
      C * (1 / a ^ (1 / 2 : ℂ) * ∑' n : ℤ, Complex.exp (-π / a * (n + Complex.I * b) ^ 2)) := by
    rw [tsum_congr hTermEq, tsum_mul_left, Complex.tsum_exp_neg_quadratic haRePos b]
  have h1 : rexp (-(β * (u₀ : ℝ) ^ 2)) * rexp (β * (u₀ : ℝ) ^ 2) = 1 := by
    rw [← exp_add]; simp
  calc _ = ‖C‖ * (‖1 / a ^ (1 / 2 : ℂ)‖ *
          ‖∑' n : ℤ, Complex.exp (-π / a * (n + Complex.I * b) ^ 2)‖) := by
        rw [heq, norm_mul, norm_mul]
    _ ≤ ‖C‖ * (‖1 / a ^ (1 / 2 : ℂ)‖ *
          ∑' n : ℤ, ‖Complex.exp (-π / a * (n + Complex.I * b) ^ 2)‖) := by
        gcongr
        exact norm_tsum_le_tsum_norm hSummable
    _ = _ := by
        rw [hNormC, han, tsum_congr hnorm, tsum_mul_left]
        linear_combination (1 / √(β * M ^ 2 / π) *
          ∑' n : ℤ, rexp (-(π ^ 2 / (β * M ^ 2)) * ((n : ℝ) - M * θ) ^ 2)) * h1

theorem twisted_gaussian_sum_bound : TwistedGaussianSumBound := by
  intro β θ u₀ M hβ hM
  have hMPos : (0 : ℝ) < M := by exact_mod_cast hM
  have hRatioPos6 : 0 < β * (M : ℝ) ^ 2 / π := by positivity
  have hA : 0 < π ^ 2 / (β * M ^ 2) := by positivity
  obtain ⟨-, hle⟩ := gaussian_sum_near_round_le hA (M * θ)
  have hR : √(π / (π ^ 2 / (β * M ^ 2))) = √(β * M ^ 2 / π) := by
    congr 1
    field_simp
  have hR' : 1 / √(β * M ^ 2 / π) = √(π / β) / M := by
    rw [show β * (M : ℝ) ^ 2 / π = β / π * M ^ 2 by ring, Real.sqrt_mul (by positivity),
      Real.sqrt_sq hMPos.le, show π / β = (β / π)⁻¹ by rw [inv_div], Real.sqrt_inv]
    field_simp
  have hSqrtPos : 0 < √(β * M ^ 2 / π) := Real.sqrt_pos.mpr hRatioPos6
  have hE : rexp (-(π ^ 2 / (β * M ^ 2)) * (M * θ - round (M * θ)) ^ 2) =
      rexp (-(π ^ 2 * (M * θ - round (M * θ)) ^ 2 / (β * M ^ 2))) := by
    congr 1
    ring
  calc _ ≤ 1 / √(β * M ^ 2 / π) *
        ∑' n : ℤ, rexp (-(π ^ 2 / (β * M ^ 2)) * ((n : ℝ) - M * θ) ^ 2) := norm_twisted_gaussian_tsum_le_dual u₀ hβ hM
    _ ≤ 1 / √(β * M ^ 2 / π) *
        ((2 + √(π / (π ^ 2 / (β * M ^ 2)))) *
          rexp (-(π ^ 2 / (β * M ^ 2)) * (M * θ - round (M * θ)) ^ 2)) := by
        gcongr
    _ = _ := by
        rw [hR, hE, show (2 : ℝ) * √(π / β) / M = 2 * (1 / √(β * M ^ 2 / π)) by rw [hR']; ring]
        field_simp [hSqrtPos.ne']
        ring

end ArithmeticCore.ExtendedVars.HasNormalizerImage
