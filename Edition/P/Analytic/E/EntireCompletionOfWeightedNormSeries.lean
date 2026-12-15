/- Reading edition
Constructs entire completions of periodic weighted norm series and their Fourier duals,
with growth estimates and a dual series bound on Re s = 3/2.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.H.HeckeThetaAndTraceDualDefinitions
import P.Analytic.W.WeightedThetaWeakFunctionalEquation
import P.Analytic.W.WeightedThetaMellinTransform
import P.Analytic.F.FundamentalConeNormSummability
import P.Analytic.R.RegularizedMellinFunctionalEquation
import P.Analytic.T.TraceDualFourierTransformProperties
import P.Analytic.A.AveragedThetaContinuityAndDecay

namespace Deduction2

namespace HeckeAnalysis

open NumberField NumberField.InfinitePlace Complex

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

private lemma norm_signed_series_le_on_three_halves (S : FractionalIdeal (𝓞 K)⁰ K) (W : K → ℂ) (B : ℝ)
    (hW : ∀ b, ‖W b‖ ≤ B) (A : Finset {v : InfinitePlace K // v.IsReal}) (s : ℂ)
    (hs : s.re = 3 / 2)
    (hsum : Summable (fun a : {x : K // x ∈ (S : Set K) ∧ mixedEmbedding K x ∈
        mixedEmbedding.fundamentalCone K} ↦ (|Algebra.norm ℚ (a : K)| : ℝ) ^ (-(3 / 2 : ℝ)))) :
    ‖weightedConeSeries (S : Set K) (fun b ↦ W b * realPlaceSignProduct A b) s‖ ≤
      B * ∑' a : {x : K // x ∈ (S : Set K) ∧ mixedEmbedding K x ∈
        mixedEmbedding.fundamentalCone K}, (|Algebra.norm ℚ (a : K)| : ℝ) ^ (-(3 / 2 : ℝ)) := by
  have hSubtypeProperty : ∀ a : {x : K // x ∈ (S : Set K) ∧ mixedEmbedding K x ∈
        mixedEmbedding.fundamentalCone K},
      ‖W a * realPlaceSignProduct A a * ((|Algebra.norm ℚ (a : K)| : ℝ) : ℂ) ^ (-s)‖ ≤
        B * (|Algebra.norm ℚ (a : K)| : ℝ) ^ (-(3 / 2 : ℝ)) := by
    intro a
    have hpos : 0 < (|Algebra.norm ℚ (a : K)| : ℝ) := by
      have h1 := mixedEmbedding.fundamentalCone.norm_pos_of_mem a.2.2
      rw [mixedEmbedding.norm_eq_norm] at h1
      exact_mod_cast h1
    have hSignProductNorm : ‖realPlaceSignProduct A (a : K)‖ = 1 := by
      unfold realPlaceSignProduct
      rw [norm_prod]
      apply Finset.prod_eq_one
      intro v _
      unfold complexSign
      split_ifs <;> simp
    rw [norm_mul, norm_mul, hSignProductNorm, mul_one, Complex.norm_cpow_eq_rpow_re_of_pos hpos]
    simp only [neg_re, hs]
    exact mul_le_mul_of_nonneg_right (hW a) (by positivity)
  have hNormSummable := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hSubtypeProperty (hsum.mul_left B)
  unfold weightedConeSeries
  calc _ ≤ _ := norm_tsum_le_tsum_norm hNormSummable
    _ ≤ _ := hNormSummable.tsum_le_tsum hSubtypeProperty (hsum.mul_left B)
    _ = _ := tsum_mul_left

open scoped Classical in
theorem exists_entire_norm_series_pair (K : Type*) [Field K] [NumberField K] : ∃ ρ ρ' : ℂ,
    ∀ (Λ M : FractionalIdeal (𝓞 K)⁰ K) (A : Finset {v : InfinitePlace K // v.IsReal})
      (w : K → ℂ) (B : ℝ), Λ ≠ 0 → M ≠ 0 → M ≤ Λ →
      (∀ a ∈ Λ, ∀ m ∈ M, w (a + m) = w a) → (∀ a, ‖w a‖ ≤ B) →
      (∀ (ε : (𝓞 K)ˣ) (a : K), w ((ε : K) * a) * realPlaceSignProduct A ((ε : 𝓞 K) : K) = w a) →
      ∃ E Ê : ℂ → ℂ, Differentiable ℂ E ∧ Differentiable ℂ Ê ∧
        (∀ s : ℂ, 1 < s.re →
          E s = s * (s - 1) * archimedeanGammaFactor A s * weightedConeSeries (Λ : Set K) (fun a ↦ w a * realPlaceSignProduct A a) s) ∧
        (∀ s : ℂ, 1 < s.re →
          Ê s = s * (s - 1) * archimedeanGammaFactor A s * weightedConeSeries (traceDual2 (M : Set K))
            (fun b ↦ normalizedFourierTransform (Λ : Submodule (𝓞 K) K).toAddSubgroup
              (M : Submodule (𝓞 K) K).toAddSubgroup w b * realPlaceSignProduct A b) s) ∧
        (∃ u : ℂ, u ^ 4 = 1 ∧ (A = ∅ → u = 1) ∧ ∀ s : ℂ,
          E s = u / (((FractionalIdeal.absNorm (Λ : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℂ) *
            ((Real.sqrt |(discr K : ℝ)| : ℝ) : ℂ)) * Ê (1 - s)) ∧
        E 0 = (if A = ∅ then ρ * w 0 else 0) ∧
        Ê 0 = (if A = ∅ then ρ' * normalizedFourierTransform (Λ : Submodule (𝓞 K) K).toAddSubgroup
              (M : Submodule (𝓞 K) K).toAddSubgroup w 0 else 0) ∧
        (∃ C : ℝ, ∀ s : ℂ, ‖E s‖ ≤ C * Real.exp (C * ‖s‖ ^ (3 / 2 : ℝ))) ∧
        (∃ C : ℝ, ∀ s : ℂ, s.re = 3 / 2 → ‖weightedConeSeries (traceDual2 (M : Set K))
            (fun b ↦ normalizedFourierTransform (Λ : Submodule (𝓞 K) K).toAddSubgroup
              (M : Submodule (𝓞 K) K).toAddSubgroup w b * realPlaceSignProduct A b) s‖ ≤ C) := by
  classical
  set ρ : ℂ := (((2 : ℝ) ^ (NumberField.Units.rank K + 1) *
    (MeasureTheory.volume (unitLatticeFundamentalDomain K)).toReal : ℝ) : ℂ) with hρ
  refine ⟨ρ, ρ, ?_⟩
  intro Λ M A w B hΛ hM hA2 hper hw hunit
  obtain ⟨M', hMPrimeSpec, hM'⟩ := exists_fractional_ideal_traceDual M hM
  set ŵ := normalizedFourierTransform (Λ : Submodule (𝓞 K) K).toAddSubgroup
    (M : Submodule (𝓞 K) K).toAddSubgroup w with hRewrite11
  have hFourierNormBound : ∀ b, ‖ŵ b‖ ≤ B := norm_fourier_transform_le Λ M w B hw
  have hFourierUnitAction : ∀ (ε : (𝓞 K)ˣ), ∀ b ∈ M', ŵ ((ε : K) * b) * realPlaceSignProduct A ((ε : 𝓞 K) : K) = ŵ b := by
    intro ε b hb
    have hb' : b ∈ traceDual2 (M : Set K) := by rw [← hM']; exact hb
    exact fourier_transform_unit_sign Λ M hM hA2 A w hper hunit ε b hb'
  obtain ⟨P, hPf, hPFirstSpec, hPSecondSpec, hPε, hPCondition, hPConclusion⟩ :=
    exists_averaged_theta_weak_fe_pair Λ M hΛ hM hA2 A w B hper hw hunit
  have hn : 0 < Module.finrank ℚ K := Module.finrank_pos
  have hn' : (Module.finrank ℚ K : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hFExpDecay : ∃ C c : ℝ, 0 < c ∧ ∀ t : ℝ, 1 ≤ t → ‖P.f t - P.f₀‖ ≤ C * Real.exp (-c * t) := by
    rw [hPf, hPCondition]; exact averaged_theta_exp_decay Λ hΛ w B hw A
  have hGExpDecay : ∃ C c : ℝ, 0 < c ∧ ∀ t : ℝ, 1 ≤ t → ‖P.g t - P.g₀‖ ≤ C * Real.exp (-c * t) := by
    rw [hPFirstSpec, hPConclusion, ← hM']; exact averaged_theta_exp_decay M' hMPrimeSpec ŵ B hFourierNormBound A
  have hk : P.k = (Module.finrank ℚ K : ℕ) / 2 + (A.card : ℕ) := by
    rw [hPSecondSpec]; simp [criticalSignShift]
  have h0 : A.card ≠ 0 → P.f₀ = 0 ∧ P.g₀ = 0 := by
    intro hA
    have hA' : A ≠ ∅ := fun h ↦ hA (by simp [h])
    rw [hPCondition, hPConclusion]; simp [thetaConstantTerm, hA']
  obtain ⟨E, Ê, hE, hCompletedEq, hSpecialized, hEDualSpec, hFE, hENonneg, hRestAux, C, hC⟩ :=
    WeakFEPair2.exists_completed_hecke_function P (Module.finrank ℚ K) hn A.card hk h0 hFExpDecay hGExpDecay
  set C1 : ℂ := ((Module.finrank ℚ K * 2 ^ NumberField.Units.rank K : ℝ) : ℂ) with hCOneDef3
  have hCOneNeZero : C1 ≠ 0 := by
    rw [hCOneDef3]; exact_mod_cast (by positivity : (0 : ℝ) < Module.finrank ℚ K * 2 ^ NumberField.Units.rank K).ne'
  refine ⟨fun s ↦ C1 * E s, fun s ↦ C1 * Ê s, hE.const_mul _, hCompletedEq.const_mul _, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s hs
    obtain ⟨-, hm⟩ := mellin_averaged_theta_sub_const Λ hΛ w B hw A (fun ε a _ ↦ hunit ε a) s hs
    simp only
    rw [hSpecialized s hs, hPf, hPCondition]
    have : ((Module.finrank ℚ K : ℕ) : ℂ) * s / 2 + ((A.card : ℕ) : ℂ) / 2 = shiftedSignExponent K A s := rfl
    rw [this, hm]
    have h2 : ((↑(Module.finrank ℚ K) * 2 ^ NumberField.Units.rank K : ℝ) : ℂ) = C1 := rfl
    rw [h2]
    field_simp
  · intro s hs
    obtain ⟨-, hm⟩ := mellin_averaged_theta_sub_const M' hMPrimeSpec ŵ B hFourierNormBound A hFourierUnitAction s hs
    simp only
    rw [hEDualSpec s hs, hPFirstSpec, hPConclusion, ← hM']
    have : ((Module.finrank ℚ K : ℕ) : ℂ) * s / 2 + ((A.card : ℕ) : ℂ) / 2 = shiftedSignExponent K A s := rfl
    rw [this, hm]
    have h2 : ((↑(Module.finrank ℚ K) * 2 ^ NumberField.Units.rank K : ℝ) : ℂ) = C1 := rfl
    rw [h2]
    field_simp
  · refine ⟨(-I) ^ A.card, ?_, ?_, ?_⟩
    · have hNegIFour : (-I : ℂ) ^ 4 = 1 := by
        rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul]; simp
      rw [← pow_mul, mul_comm, pow_mul, hNegIFour, one_pow]
    · intro hA; simp [hA]
    · intro s
      simp only
      rw [hFE s, hPε]
      ring
  · simp only
    rw [hENonneg, hPCondition]
    by_cases hA : A = ∅
    · simp only [thetaConstantTerm, hA, ite_true, hρ, hCOneDef3]
      push_cast
      field_simp [hn']
      rw [pow_succ]
      try rw [hRewrite11]
      ring
    · simp [thetaConstantTerm, hA]
  · simp only
    rw [hRestAux, hPConclusion]
    by_cases hA : A = ∅
    · simp only [thetaConstantTerm, hA, ite_true, hρ, hCOneDef3]
      push_cast
      field_simp [hn']
      rw [pow_succ]
      try rw [hRewrite11]
      ring
    · simp [thetaConstantTerm, hA]
  · refine ⟨(‖C1‖ + 1) * (|C| + 1), fun s ↦ ?_⟩
    have h1 := hC s
    have hx : 0 ≤ ‖s‖ ^ (3 / 2 : ℝ) := by positivity
    have hCLeNormProduct : C ≤ (‖C1‖ + 1) * (|C| + 1) := by
      nlinarith [le_abs_self C, norm_nonneg C1, abs_nonneg C]
    have hExpLeNormProductExp : Real.exp (C * ‖s‖ ^ (3 / 2 : ℝ)) ≤
        Real.exp ((‖C1‖ + 1) * (|C| + 1) * ‖s‖ ^ (3 / 2 : ℝ)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hCLeNormProduct hx)
    have hENormBound : ‖E s‖ ≤ |C| * Real.exp (C * ‖s‖ ^ (3 / 2 : ℝ)) :=
      h1.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le)
    calc ‖C1 * E s‖ = ‖C1‖ * ‖E s‖ := norm_mul _ _
      _ ≤ ‖C1‖ * (|C| * Real.exp (C * ‖s‖ ^ (3 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left hENormBound (norm_nonneg _)
      _ ≤ (‖C1‖ + 1) * ((|C| + 1) * Real.exp ((‖C1‖ + 1) * (|C| + 1) * ‖s‖ ^ (3 / 2 : ℝ))) := by
          gcongr <;> linarith [norm_nonneg C1, abs_nonneg C]
      _ = (‖C1‖ + 1) * (|C| + 1) * Real.exp ((‖C1‖ + 1) * (|C| + 1) * ‖s‖ ^ (3 / 2 : ℝ)) := by ring
  · have hsum := summable_cone_norm_neg_rpow M' hMPrimeSpec (3 / 2) (by norm_num)
    refine ⟨B * ∑' a : {x : K // x ∈ (M' : Set K) ∧ mixedEmbedding K x ∈
        mixedEmbedding.fundamentalCone K}, (|Algebra.norm ℚ (a : K)| : ℝ) ^ (-(3 / 2 : ℝ)), ?_⟩
    intro s hs
    rw [← hM']
    exact norm_signed_series_le_on_three_halves M' ŵ B hFourierNormBound A s hs hsum

end HeckeAnalysis

end Deduction2
