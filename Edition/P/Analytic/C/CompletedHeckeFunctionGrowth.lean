/- Reading edition
Constructs an entire completion of a Hecke L-series with endpoint vanishing conditions,
exponential growth of exponent 3/2 and a polynomial bound relative to its gamma factor on
Re(s) = −½.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.H.HeckeThetaAndTraceDualDefinitions
import P.Analytic.E.EntireCompletionOfWeightedNormSeries
import P.Analytic.H.HeckeSeriesPeriodicWeightDecomposition
import P.Analytic.R.ReflectedArchimedeanGammaBounds
import P.Analytic.E.EntireFunctionExtensionAndGrowth

namespace Deduction2

namespace HeckeAnalysis

open NumberField NumberField.InfinitePlace Complex

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

private lemma mul_exp_mono_constant {C M y : ℝ} (hCLeM : C ≤ M) (hM : 0 ≤ M) (hy : 0 ≤ y) :
    C * Real.exp (C * y) ≤ M * Real.exp (M * y) :=
  (mul_le_mul_of_nonneg_right hCLeM (Real.exp_pos _).le).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hCLeM hy)) hM)

private lemma norm_le_one_add_rpow_three_halves (s : ℂ) : ‖s‖ ≤ 1 + ‖s‖ ^ (3 / 2 : ℝ) := by
  rcases le_total ‖s‖ 1 with h | h
  · have : 0 ≤ ‖s‖ ^ (3 / 2 : ℝ) := Real.rpow_nonneg (norm_nonneg _) _
    linarith
  · have : ‖s‖ ^ (1 : ℝ) ≤ ‖s‖ ^ (3 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le h (by norm_num)
    rw [Real.rpow_one] at this
    linarith

private lemma growth_const_mul_cpow_mul (a : ℂ) {β : ℝ} (hβ : 0 < β) (E : ℂ → ℂ) (C : ℝ)
    (hC : ∀ s : ℂ, ‖E s‖ ≤ C * Real.exp (C * ‖s‖ ^ (3 / 2 : ℝ))) :
    ∃ C' : ℝ, ∀ s : ℂ, ‖a * (β : ℂ) ^ s * E s‖ ≤ C' * Real.exp (C' * ‖s‖ ^ (3 / 2 : ℝ)) := by
  set L := |Real.log β|
  set D := |C|
  refine ⟨‖a‖ * D * Real.exp L + L + D, fun s => ?_⟩
  set y := ‖s‖ ^ (3 / 2 : ℝ)
  have hy : 0 ≤ y := Real.rpow_nonneg (norm_nonneg _) _
  have hL : 0 ≤ L := abs_nonneg _
  have hD : 0 ≤ D := abs_nonneg _
  have h1 : ‖(β : ℂ) ^ s‖ ≤ Real.exp L * Real.exp (L * y) := by
    refine (norm_cpow_le_exp_abs_log hβ s).trans ?_
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    have := norm_le_one_add_rpow_three_halves s
    nlinarith
  have h2 : ‖E s‖ ≤ D * Real.exp (D * y) :=
    (hC s).trans (mul_exp_mono_constant (le_abs_self C) hD hy)
  have h3 : ‖a * (β : ℂ) ^ s * E s‖ ≤ (‖a‖ * D * Real.exp L) * Real.exp ((L + D) * y) := by
    rw [norm_mul, norm_mul]
    calc ‖a‖ * ‖(β : ℂ) ^ s‖ * ‖E s‖
        ≤ ‖a‖ * (Real.exp L * Real.exp (L * y)) * (D * Real.exp (D * y)) := by gcongr
      _ = (‖a‖ * D * Real.exp L) * Real.exp ((L + D) * y) := by
        rw [add_mul, Real.exp_add]; ring
  refine h3.trans ?_
  have hP : 0 ≤ ‖a‖ * D * Real.exp L := by positivity
  calc (‖a‖ * D * Real.exp L) * Real.exp ((L + D) * y)
      ≤ (‖a‖ * D * Real.exp L + L + D) * Real.exp ((L + D) * y) := by
        gcongr; linarith
    _ ≤ (‖a‖ * D * Real.exp L + L + D) * Real.exp ((‖a‖ * D * Real.exp L + L + D) * y) := by
        gcongr; linarith

private lemma growth_finset_sum {ι : Type*} (t : Finset ι) (f : ι → ℂ → ℂ)
    (h : ∀ i, ∃ C : ℝ, ∀ s : ℂ, ‖f i s‖ ≤ C * Real.exp (C * ‖s‖ ^ (3 / 2 : ℝ))) :
    ∃ C : ℝ, ∀ s : ℂ, ‖∑ i ∈ t, f i s‖ ≤ C * Real.exp (C * ‖s‖ ^ (3 / 2 : ℝ)) := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨0, fun s => by simp⟩
  | insert j t hj ih =>
    obtain ⟨C1, h1⟩ := h j
    obtain ⟨secondConstant, h2⟩ := ih
    refine ⟨2 * (|C1| + |secondConstant|), fun s => ?_⟩
    have hy : 0 ≤ ‖s‖ ^ (3 / 2 : ℝ) := Real.rpow_nonneg (norm_nonneg _) _
    rw [Finset.sum_insert hj]
    have e1 := (h1 s).trans (mul_exp_mono_constant (C := C1) (M := |C1| + |secondConstant|)
      (by linarith [le_abs_self C1, abs_nonneg secondConstant]) (by positivity) hy)
    have e2 := (h2 s).trans (mul_exp_mono_constant (C := secondConstant) (M := |C1| + |secondConstant|)
      (by linarith [le_abs_self secondConstant, abs_nonneg C1]) (by positivity) hy)
    refine (norm_add_le _ _).trans ?_
    have hM : 0 ≤ |C1| + |secondConstant| := by positivity
    calc _ ≤ (|C1| + |secondConstant|) * Real.exp ((|C1| + |secondConstant|) * ‖s‖ ^ (3 / 2 : ℝ)) +
          (|C1| + |secondConstant|) * Real.exp ((|C1| + |secondConstant|) * ‖s‖ ^ (3 / 2 : ℝ)) := add_le_add e1 e2
      _ = (2 * (|C1| + |secondConstant|)) * Real.exp ((|C1| + |secondConstant|) * ‖s‖ ^ (3 / 2 : ℝ)) := by ring
      _ ≤ (2 * (|C1| + |secondConstant|)) * Real.exp ((2 * (|C1| + |secondConstant|)) * ‖s‖ ^ (3 / 2 : ℝ)) := by
        gcongr; linarith

private lemma scaled_left_line_explicit_bound (a k : ℂ) {β : ℝ} (hβ : 0 < β) (E Ê G Z : ℂ → ℂ) (D : ℝ) (n : ℕ)
    (hfe : ∀ s : ℂ, E s = k * Ê (1 - s))
    (hCompletedEq : ∀ s : ℂ, 1 < s.re → Ê s = s * (s - 1) * G s * Z s)
    (hD : ∀ s : ℂ, s.re = 3 / 2 → ‖Z s‖ ≤ D)
    (hG : ∀ s : ℂ, s.re = -1 / 2 → ‖G (1 - s)‖ ≤ (1 + ‖s‖) ^ n * ‖G s‖)
    (s : ℂ) (hs : s.re = -1 / 2) :
    ‖a * (β : ℂ) ^ s * E s‖ ≤
      (‖a‖ * β ^ (-1 / 2 : ℝ) * ‖k‖ * |D|) * (1 + ‖s‖) ^ (n + 2) * ‖G s‖ := by
  have h1 : (1 - s).re = 3 / 2 := by simp [hs]; norm_num
  rw [hfe s, hCompletedEq (1 - s) (by rw [h1]; norm_num)]
  have hb : ‖(β : ℂ) ^ s‖ = β ^ (-1 / 2 : ℝ) := by
    rw [norm_cpow_eq_rpow_re_of_pos hβ, hs]
  have e1 : ‖(1 : ℂ) - s‖ ≤ 1 + ‖s‖ := (norm_sub_le _ _).trans (by simp)
  have e2 : ‖(1 : ℂ) - s - 1‖ ≤ 1 + ‖s‖ := by
    rw [show (1 : ℂ) - s - 1 = -s by ring, norm_neg]; linarith
  have hGs := hG s hs
  have hZNormLeAbsD : ‖Z (1 - s)‖ ≤ |D| := (hD _ h1).trans (le_abs_self D)
  simp only [norm_mul, hb]
  calc ‖a‖ * β ^ (-1 / 2 : ℝ) * (‖k‖ * (‖(1 : ℂ) - s‖ * ‖(1 : ℂ) - s - 1‖ * ‖G (1 - s)‖ * ‖Z (1 - s)‖))
      ≤ ‖a‖ * β ^ (-1 / 2 : ℝ) * (‖k‖ * ((1 + ‖s‖) * (1 + ‖s‖) * ((1 + ‖s‖) ^ n * ‖G s‖) * |D|)) := by
        gcongr
    _ = (‖a‖ * β ^ (-1 / 2 : ℝ) * ‖k‖ * |D|) * (1 + ‖s‖) ^ (n + 2) * ‖G s‖ := by ring

private lemma exists_scaled_left_line_bound (a : ℂ) {β : ℝ} (hβ : 0 < β) (E Ê G Z : ℂ → ℂ) (D : ℝ) (n : ℕ)
    (hfe : ∃ k : ℂ, ∀ s : ℂ, E s = k * Ê (1 - s))
    (hCompletedEq : ∀ s : ℂ, 1 < s.re → Ê s = s * (s - 1) * G s * Z s)
    (hD : ∀ s : ℂ, s.re = 3 / 2 → ‖Z s‖ ≤ D)
    (hG : ∀ s : ℂ, s.re = -1 / 2 → ‖G (1 - s)‖ ≤ (1 + ‖s‖) ^ n * ‖G s‖) :
    ∃ C : ℝ, ∀ s : ℂ, s.re = -1 / 2 →
      ‖a * (β : ℂ) ^ s * E s‖ ≤ C * (1 + ‖s‖) ^ (n + 2) * ‖G s‖ := by
  obtain ⟨k, hk⟩ := hfe
  exact ⟨_, scaled_left_line_explicit_bound a k hβ E Ê G Z D n hk hCompletedEq hD hG⟩

private lemma differentiable_const_mul_cpow_mul (a : ℂ) {β : ℝ} (hβ : 0 < β) {E : ℂ → ℂ}
    (hE : Differentiable ℂ E) : Differentiable ℂ (fun s : ℂ => a * (β : ℂ) ^ s * E s) :=
  ((differentiable_id.const_cpow (.inl (Complex.ofReal_ne_zero.2 hβ.ne'))).const_mul a).mul hE

theorem exists_completed_hecke_function (c : HeckeCharacter K) : ∃ ξ : ℂ → ℂ, Differentiable ℂ ξ ∧
    (∀ s : ℂ, 1 < s.re → ξ s = s * (s - 1) * c.heckeGammaFactor s * c.lSeries s) ∧
    (¬ c.IsPrincipalCharacter → ξ 1 = 0 ∧ ξ 0 = 0) ∧
    (c.realSignPlaces.Nonempty → ξ 0 = 0) ∧
    (∃ C : ℝ, ∀ s : ℂ, ‖ξ s‖ ≤ C * Real.exp (C * ‖s‖ ^ (3 / 2 : ℝ))) ∧
    (∃ C : ℝ, ∃ N : ℕ, ∀ s : ℂ, s.re = -1 / 2 → ‖ξ s‖ ≤ C * (1 + ‖s‖) ^ N * ‖c.heckeGammaFactor s‖) := by
  classical
  obtain ⟨n, Λ, M, w, a, β, B, hParameters, hL, h0, h1⟩ := exists_hecke_series_decomposition c
  obtain ⟨ρ, ρ', hP⟩ := exists_entire_norm_series_pair K
  have hP' := fun i => hP (Λ i) (M i) c.realSignPlaces (w i) B (hParameters i).1 (hParameters i).2.1 (hParameters i).2.2.1
    (hParameters i).2.2.2.1 (hParameters i).2.2.2.2.1 (hParameters i).2.2.2.2.2.1
  choose E Ê hE hCompletedEq hEMatrix hExpansion10 hComponents7 using hP'
  choose u huFourth hu1 hfe using fun i => (hComponents7 i).1
  have hRestLeft := fun i => (hComponents7 i).2.1
  have hRestMiddle := fun i => (hComponents7 i).2.2.1
  choose growthConst hCE using fun i => (hComponents7 i).2.2.2.1
  choose dConst hCD using fun i => (hComponents7 i).2.2.2.2
  have hβ : ∀ i, 0 < β i := fun i => (hParameters i).2.2.2.2.2.2
  have hg : ∀ s, c.heckeGammaFactor s = archimedeanGammaFactor c.realSignPlaces s := fun s => rfl
  refine ⟨fun s => ∑ i, a i * (β i : ℂ) ^ s * E i s, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Differentiable.fun_sum (fun i _ => differentiable_const_mul_cpow_mul (a i) (hβ i) (hE i))
  · intro s hs
    simp only [hL s hs, hg, Finset.mul_sum, hEMatrix _ s hs]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  · intro hc
    by_cases hA : c.realSignPlaces = ∅
    · refine ⟨?_, ?_⟩
      · have key : ∀ i, a i * (β i : ℂ) ^ (1 : ℂ) * E i 1 =
            (ρ' / ((Real.sqrt |(discr K : ℝ)| : ℝ) : ℂ)) * (a i * (β i : ℂ) *
              normalizedFourierTransform (Λ i : Submodule (𝓞 K) K).toAddSubgroup
                (M i : Submodule (𝓞 K) K).toAddSubgroup (w i) 0 /
              ((FractionalIdeal.absNorm (Λ i : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℂ)) := by
          intro i
          rw [hfe i 1, sub_self, hRestMiddle i, ite_eq_left hA, hu1 i hA, cpow_one]
          ring
        show ∑ i, a i * (β i : ℂ) ^ (1 : ℂ) * E i 1 = 0
        rw [Finset.sum_congr rfl fun i _ => key i, ← Finset.mul_sum, h1 hA hc, mul_zero]
      · have key : ∀ i, a i * (β i : ℂ) ^ (0 : ℂ) * E i 0 = ρ * (a i * w i 0) := by
          intro i
          rw [hRestLeft i, ite_eq_left hA, cpow_zero]
          ring
        show ∑ i, a i * (β i : ℂ) ^ (0 : ℂ) * E i 0 = 0
        rw [Finset.sum_congr rfl fun i _ => key i, ← Finset.mul_sum, h0 hA hc, mul_zero]
    · refine ⟨?_, ?_⟩
      · show ∑ i, a i * (β i : ℂ) ^ (1 : ℂ) * E i 1 = 0
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [hfe i 1, sub_self, hRestMiddle i, ite_eq_right hA]
        ring
      · show ∑ i, a i * (β i : ℂ) ^ (0 : ℂ) * E i 0 = 0
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [hRestLeft i, ite_eq_right hA]
        ring
  · intro hNonempty
    have hA : c.realSignPlaces ≠ ∅ := hNonempty.ne_empty
    show ∑ i, a i * (β i : ℂ) ^ (0 : ℂ) * E i 0 = 0
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [hRestLeft i, ite_eq_right hA]
    ring
  · exact growth_finset_sum _ _ fun i => growth_const_mul_cpow_mul (a i) (hβ i) (E i) (growthConst i) (hCE i)
  · choose lineConst hLineBound using fun i => exists_scaled_left_line_bound (a i) (hβ i) (E i) (Ê i) (archimedeanGammaFactor c.realSignPlaces) _ (dConst i)
      (Module.finrank ℚ K) ⟨_, hfe i⟩ (hExpansion10 i) (hCD i) (fun s hs => norm_archimedean_factor_reflected_le _ hs)
    refine ⟨∑ i, lineConst i, Module.finrank ℚ K + 2, fun s hs => ?_⟩
    rw [hg, Finset.sum_mul, Finset.sum_mul]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hLineBound i s hs)

end HeckeAnalysis

end Deduction2
