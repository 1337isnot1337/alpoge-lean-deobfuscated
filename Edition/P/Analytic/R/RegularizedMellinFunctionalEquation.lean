/- Reading edition
Constructs entire regularized Mellin transforms from an exponentially decaying weak
functional equation pair and proves their reflection identity, values at zero and a growth
bound for the first transform.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.H.HeckeThetaAndTraceDualDefinitions
import P.Analytic.C.CompletedMellinThreeHalvesGrowth

namespace Deduction2

namespace HeckeAnalysis

open NumberField NumberField.InfinitePlace NumberField.Units NumberField.Units.dirichletUnitTheorem
  Complex MeasureTheory

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

private lemma regularized_lambda_eq_mellin (P : WeakFEPair ℂ) (n : ℕ) (hn : 0 < n) (a : ℕ) (hk : P.k = n / 2 + a)
    (h0 : a ≠ 0 → P.f₀ = 0 ∧ P.g₀ = 0) (s : ℂ) (hs : 1 < s.re) :
    s * (s - 1) * P.Λ₀ ((n : ℂ) * s / 2 + (a : ℂ) / 2) - 2 / n * (s - 1) * P.f₀
      + 2 / n * s * P.ε * P.g₀ =
      s * (s - 1) * mellin (fun t ↦ P.f t - P.f₀) ((n : ℂ) * s / 2 + (a : ℂ) / 2) := by
  have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
  have hs1 : (1 : ℂ) - s ≠ 0 := by
    intro h; rw [sub_eq_zero] at h; rw [← h] at hs; norm_num at hs
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rcases eq_or_ne a 0 with rfl | ha
  · have hnr : (0 : ℝ) < n := by exact_mod_cast hn
    have hKLtRe : P.k < ((n : ℂ) * s / 2 + ((0 : ℕ) : ℂ) / 2).re := by
      rw [hk]; simp; nlinarith
    rw [(P.hasMellin hKLtRe).2]
    have hKEq2 : (P.k : ℂ) = n / 2 := by rw [hk]; push_cast; ring
    simp only [WeakFEPair.Λ, hKEq2, smul_eq_mul, Nat.cast_zero, zero_div, add_zero]
    rw [show (n : ℂ) / 2 - n * s / 2 = n * (1 - s) / 2 by ring]
    field_simp
    ring
  · obtain ⟨hF0, hg0⟩ := h0 ha
    have hP : IsStrongFEPair P := ⟨hF0, hg0⟩
    simp only [hF0, hg0, sub_zero, mul_zero, add_zero]
    rw [← hP.Λ_eq]
    simp [WeakFEPair.Λ, hF0, hg0]

set_option maxHeartbeats 600000 in
private lemma regularized_lambda_growth (P : WeakFEPair ℂ) (n a : ℕ) (hn : 0 < n) (C0 : ℝ)
    (hLambdaGrowth : ∀ z : ℂ, ‖P.Λ₀ z‖ ≤ C0 * Real.exp (C0 * ‖z‖ ^ (3 / 2 : ℝ))) :
    ∃ C : ℝ, ∀ s : ℂ, ‖s * (s - 1) * P.Λ₀ ((n : ℂ) * s / 2 + (a : ℂ) / 2) - 2 / n * (s - 1) * P.f₀
      + 2 / n * s * P.ε * P.g₀‖ ≤ C * Real.exp (C * ‖s‖ ^ (3 / 2 : ℝ)) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg _
  obtain ⟨C1, hOneLeC1, hC0LeC1⟩ : ∃ C1 : ℝ, 1 ≤ C1 ∧ C0 ≤ C1 :=
    ⟨max C0 1, le_max_right _ _, le_max_left _ _⟩
  obtain ⟨A, hA1, hAEq⟩ : ∃ A : ℝ, 1 ≤ A ∧ A = n + a := ⟨n + a, by linarith, rfl⟩
  obtain ⟨D, hD, hDEq⟩ : ∃ D : ℝ, 0 ≤ D ∧ D = A ^ (3 / 2 : ℝ) :=
    ⟨_, Real.rpow_nonneg (by linarith) _, rfl⟩
  obtain ⟨M, hM1, hMEq⟩ : ∃ M : ℝ, 1 ≤ M ∧ M = 1 + ‖P.f₀‖ + ‖P.ε‖ * ‖P.g₀‖ :=
    ⟨_, by
      have := norm_nonneg P.f₀
      have := mul_nonneg (norm_nonneg P.ε) (norm_nonneg P.g₀)
      linarith, rfl⟩
  obtain ⟨K, hK, hKEq⟩ : ∃ K : ℝ, 0 ≤ K ∧ K = 2 * Real.exp 2 * (C1 + 2 * M) * Real.exp (C1 * D) :=
    ⟨_, mul_nonneg (mul_nonneg (by positivity) (by linarith)) (Real.exp_pos _).le, rfl⟩
  refine ⟨max K (C1 * D + 1), fun s ↦ ?_⟩
  have hx : 0 ≤ ‖s‖ := norm_nonneg s
  obtain ⟨y, hyEq⟩ : ∃ y : ℝ, y = ‖s‖ ^ (3 / 2 : ℝ) := ⟨_, rfl⟩
  rw [← hyEq]
  have hy : 0 ≤ y := by rw [hyEq]; exact Real.rpow_nonneg hx _
  have hmax : max 1 ‖s‖ ^ (3 / 2 : ℝ) ≤ 1 + y := by
    rcases le_total ‖s‖ 1 with h | h
    · rw [max_eq_left h, Real.one_rpow]; linarith
    · rw [max_eq_right h, hyEq]; linarith
  have hxy : ‖s‖ ≤ 1 + y := by
    rcases le_total ‖s‖ 1 with h | h
    · linarith
    · have h' : ‖s‖ ^ (1 : ℝ) ≤ ‖s‖ ^ (3 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le h (by norm_num)
      rw [Real.rpow_one, ← hyEq] at h'; linarith
  have hz : ‖(n : ℂ) * s / 2 + (a : ℂ) / 2‖ ≤ A * max 1 ‖s‖ := by
    have h1 : ‖s‖ ≤ max 1 ‖s‖ := le_max_right _ _
    have h2 : (1 : ℝ) ≤ max 1 ‖s‖ := le_max_left _ _
    calc ‖(n : ℂ) * s / 2 + (a : ℂ) / 2‖ ≤ ‖(n : ℂ) * s / 2‖ + ‖(a : ℂ) / 2‖ := norm_add_le _ _
      _ = n * ‖s‖ / 2 + a / 2 := by simp [norm_mul, norm_div]
      _ ≤ A * max 1 ‖s‖ := by rw [hAEq]; nlinarith
  have hNormPowBound : ‖(n : ℂ) * s / 2 + (a : ℂ) / 2‖ ^ (3 / 2 : ℝ) ≤ D * (1 + y) := by
    calc _ ≤ (A * max 1 ‖s‖) ^ (3 / 2 : ℝ) := Real.rpow_le_rpow (norm_nonneg _) hz (by norm_num)
      _ = D * max 1 ‖s‖ ^ (3 / 2 : ℝ) := by
        rw [hDEq]; exact Real.mul_rpow (by linarith) (zero_le_one.trans (le_max_left _ _))
      _ ≤ D * (1 + y) := mul_le_mul_of_nonneg_left hmax hD
  obtain ⟨e, heEq⟩ : ∃ e : ℝ, e = Real.exp (C1 * (D * (1 + y))) := ⟨_, rfl⟩
  have he1 : 1 ≤ e := by
    rw [heEq]; exact Real.one_le_exp (mul_nonneg (by linarith) (mul_nonneg hD (by linarith)))
  have hΛ : ‖P.Λ₀ ((n : ℂ) * s / 2 + (a : ℂ) / 2)‖ ≤ C1 * e := by
    have hr := Real.rpow_nonneg (norm_nonneg ((n : ℂ) * s / 2 + (a : ℂ) / 2)) (3 / 2 : ℝ)
    rw [heEq]
    calc _ ≤ C0 * Real.exp (C0 * ‖(n : ℂ) * s / 2 + (a : ℂ) / 2‖ ^ (3 / 2 : ℝ)) := hLambdaGrowth _
      _ ≤ C1 * Real.exp (C1 * (D * (1 + y))) := by
        refine mul_le_mul hC0LeC1 ?_ (Real.exp_pos _).le (by linarith)
        apply Real.exp_le_exp.2
        calc C0 * _ ≤ C1 * ‖(n : ℂ) * s / 2 + (a : ℂ) / 2‖ ^ (3 / 2 : ℝ) :=
              mul_le_mul_of_nonneg_right hC0LeC1 hr
          _ ≤ _ := mul_le_mul_of_nonneg_left hNormPowBound (by linarith)
  have h2n : ‖(2 : ℂ) / n‖ ≤ 2 := by
    rw [norm_div, Complex.norm_natCast, show ‖(2 : ℂ)‖ = 2 by simp, div_le_iff₀ (by linarith)]
    nlinarith
  have hs1 : ‖s - 1‖ ≤ ‖s‖ + 1 := (norm_sub_le _ _).trans (by simp)
  have hnorm : ‖s * (s - 1) * P.Λ₀ ((n : ℂ) * s / 2 + (a : ℂ) / 2) - 2 / n * (s - 1) * P.f₀
      + 2 / n * s * P.ε * P.g₀‖ ≤ ‖s‖ * (‖s‖ + 1) * ‖P.Λ₀ ((n : ℂ) * s / 2 + (a : ℂ) / 2)‖
        + 2 * (‖s‖ + 1) * ‖P.f₀‖ + 2 * ‖s‖ * ‖P.ε‖ * ‖P.g₀‖ := by
    refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add ?_ ?_)) ?_) <;>
      simp only [norm_mul] <;> gcongr
  have hP1 : (1 + ‖s‖) ^ 2 ≤ 2 * Real.exp 2 * Real.exp y := by
    have h := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 2 + y by linarith)
    rw [Real.exp_add] at h
    have h' : (1 + ‖s‖) ^ 2 ≤ (2 + y) ^ 2 := by nlinarith
    nlinarith
  have hExpProd : Real.exp y * e = Real.exp (C1 * D) * Real.exp ((C1 * D + 1) * y) := by
    rw [heEq, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hsq : 1 + ‖s‖ ≤ (1 + ‖s‖) ^ 2 := by nlinarith
  have hM' : 2 * (‖s‖ + 1) * ‖P.f₀‖ + 2 * ‖s‖ * ‖P.ε‖ * ‖P.g₀‖ ≤ (1 + ‖s‖) ^ 2 * (2 * M) * e := by
    have hq := mul_nonneg (norm_nonneg P.ε) (norm_nonneg P.g₀)
    have hf := norm_nonneg P.f₀
    have h1 : 2 * (‖s‖ + 1) * ‖P.f₀‖ + 2 * ‖s‖ * ‖P.ε‖ * ‖P.g₀‖ ≤ (1 + ‖s‖) * (2 * M) * 1 := by
      have hd : (1 + ‖s‖) * (2 * (1 + ‖P.f₀‖ + ‖P.ε‖ * ‖P.g₀‖)) * 1
          - (2 * (‖s‖ + 1) * ‖P.f₀‖ + 2 * ‖s‖ * ‖P.ε‖ * ‖P.g₀‖)
          = 2 * (1 + ‖s‖) + 2 * (‖P.ε‖ * ‖P.g₀‖) := by ring
      rw [hMEq]; linarith
    exact h1.trans (mul_le_mul (mul_le_mul_of_nonneg_right hsq (by linarith)) he1 zero_le_one
      (mul_nonneg (by positivity) (by linarith)))
  have hL : ‖s‖ * (‖s‖ + 1) * ‖P.Λ₀ ((n : ℂ) * s / 2 + (a : ℂ) / 2)‖ ≤ (1 + ‖s‖) ^ 2 * (C1 * e) :=
    mul_le_mul (by nlinarith) hΛ (norm_nonneg _) (by positivity)
  calc _ ≤ _ := hnorm
    _ ≤ (1 + ‖s‖) ^ 2 * (C1 * e) + (1 + ‖s‖) ^ 2 * (2 * M) * e := by linarith [hL, hM']
    _ = (1 + ‖s‖) ^ 2 * ((C1 + 2 * M) * e) := by ring
    _ ≤ (2 * Real.exp 2 * Real.exp y) * ((C1 + 2 * M) * e) :=
        mul_le_mul_of_nonneg_right hP1 (mul_nonneg (by linarith) (by linarith))
    _ = K * Real.exp ((C1 * D + 1) * y) := by
        rw [hKEq]; linear_combination (2 * Real.exp 2 * (C1 + 2 * M)) * hExpProd
    _ ≤ max K (C1 * D + 1) * Real.exp (max K (C1 * D + 1) * y) :=
        mul_le_mul (le_max_left _ _)
          (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_max_right _ _) hy))
          (Real.exp_pos _).le (hK.trans (le_max_left _ _))

theorem WeakFEPair2.exists_completed_hecke_function (P : WeakFEPair ℂ) (n : ℕ) (hn : 0 < n) (a : ℕ)
    (hk : P.k = n / 2 + a) (h0 : a ≠ 0 → P.f₀ = 0 ∧ P.g₀ = 0)
    (hf : ∃ C c : ℝ, 0 < c ∧ ∀ t : ℝ, 1 ≤ t → ‖P.f t - P.f₀‖ ≤ C * Real.exp (-c * t))
    (hg : ∃ C c : ℝ, 0 < c ∧ ∀ t : ℝ, 1 ≤ t → ‖P.g t - P.g₀‖ ≤ C * Real.exp (-c * t)) :
    ∃ E Ê : ℂ → ℂ, Differentiable ℂ E ∧ Differentiable ℂ Ê ∧
      (∀ s : ℂ, 1 < s.re →
        E s = s * (s - 1) * mellin (fun t ↦ P.f t - P.f₀) ((n : ℂ) * s / 2 + (a : ℂ) / 2)) ∧
      (∀ s : ℂ, 1 < s.re →
        Ê s = s * (s - 1) * mellin (fun t ↦ P.g t - P.g₀) ((n : ℂ) * s / 2 + (a : ℂ) / 2)) ∧
      (∀ s : ℂ, E s = P.ε * Ê (1 - s)) ∧
      E 0 = 2 / n * P.f₀ ∧ Ê 0 = 2 / n * P.g₀ ∧
      (∃ C : ℝ, ∀ s : ℂ, ‖E s‖ ≤ C * Real.exp (C * ‖s‖ ^ (3 / 2 : ℝ))) := by
  obtain ⟨C0, hLambdaGrowth⟩ := Deduction2.HeckeAnalysis.WeakFEPair2.completed_three_halves_order_growth P hf hg
  refine ⟨fun s ↦ s * (s - 1) * P.Λ₀ ((n : ℂ) * s / 2 + (a : ℂ) / 2) - 2 / n * (s - 1) * P.f₀
      + 2 / n * s * P.ε * P.g₀,
    fun s ↦ s * (s - 1) * P.symm.Λ₀ ((n : ℂ) * s / 2 + (a : ℂ) / 2) - 2 / n * (s - 1) * P.g₀
      + 2 / n * s * P.ε⁻¹ * P.f₀, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := P.differentiable_Λ₀
    fun_prop
  · have := P.symm.differentiable_Λ₀
    fun_prop
  · exact fun s hs ↦ regularized_lambda_eq_mellin P n hn a hk h0 s hs
  · exact fun s hs ↦ regularized_lambda_eq_mellin P.symm n hn a hk (fun ha ↦ ⟨(h0 ha).2, (h0 ha).1⟩) s hs
  · intro s
    have h1 := P.functional_equation₀ ((n : ℂ) * (1 - s) / 2 + (a : ℂ) / 2)
    have hShiftEq : (P.k : ℂ) - ((n : ℂ) * (1 - s) / 2 + (a : ℂ) / 2) = (n : ℂ) * s / 2 + (a : ℂ) / 2 := by
      rw [hk]; push_cast; ring
    rw [hShiftEq, smul_eq_mul] at h1
    beta_reduce
    linear_combination s * (s - 1) * h1 - 2 / n * (1 - s) * P.f₀ * mul_inv_cancel₀ P.hε
  · beta_reduce; ring
  · beta_reduce; ring
  · exact regularized_lambda_growth P n a hn C0 hLambdaGrowth

end HeckeAnalysis

end Deduction2
