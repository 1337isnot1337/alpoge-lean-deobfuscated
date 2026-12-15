/- Reading edition
Shows the ideal counting L-series converges absolutely for Re s > 1, hence Hecke character
coefficients are summable there and their abscissa of absolute convergence is at most one.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.F.FrobeniusPrimeSetsAndHeckeGRH
import P.Analytic.H.HeckeMangoldtAndCompletedZeta
import P.Analytic.T.TrivialHeckeCharacterAndCoefficients

namespace Deduction2

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

namespace ChebyshevBounds

variable {K : Type*} [Field K] [NumberField K]

theorem idealCount_lSeriesSummable {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n ↦ (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℂ)) s := by
  obtain ⟨l, hS⟩ : ∃ l, Filter.Tendsto (fun n : ℕ ↦
      (∑ k ∈ Finset.Icc 1 n, (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = k} : ℝ)) / (n : ℝ))
      Filter.atTop (nhds l) := by
    refine ⟨_, ((Ideal.tendsto_norm_le_div_atTop₀ K).comp
      tendsto_natCast_atTop_atTop).congr fun n ↦ ?_⟩
    simp only [Function.comp_apply, Nat.cast_le, ← Nat.cast_sum]
    congr
    rw [← add_left_inj 1, ← Ideal.card_norm_le_eq_card_norm_le_add_one,
      show Finset.Icc 1 n = Finset.Ioc 0 n from Finset.Icc_succ_left_eq_Ioc _ _,
      show 1 = Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = 0} by
        simp [Ideal.absNorm_eq_zero_iff],
      Finset.sum_Ioc_add_eq_sum_Icc (n.zero_le),
      ← Finset.card_preimage_eq_sum_card_image_eq
        (fun k _ ↦ Ideal.finite_setOfPred_absNorm_eq k)]
    simp [Set.coe_eq_subtype]
  have hO : Asymptotics.IsBigO Filter.atTop (fun n : ℕ ↦
      ∑ k ∈ Finset.Icc 1 n, (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = k} : ℝ))
      (fun n : ℕ ↦ (n : ℝ) ^ (1 : ℝ)) := by
    have h2 := (hS.isBigO_one ℝ).mul (Asymptotics.isBigO_refl (fun n : ℕ ↦ (n : ℝ)) Filter.atTop)
    refine h2.congr' ?_ (Filter.Eventually.of_forall fun n ↦ by simp)
    filter_upwards [Filter.eventually_ne_atTop 0] with n hn
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    field_simp
  have h := LSeriesSummable_of_sum_norm_bigO_and_nonneg hO (fun n ↦ Nat.cast_nonneg _)
    zero_le_one (s := s) hs
  simpa using h

end ChebyshevBounds

namespace HeckeCharacter

variable {K : Type*} [Field K] [NumberField K]

theorem coeff_lSeriesSummable (c : HeckeCharacter K) {s : ℂ} (hs : 1 < s.re) : LSeriesSummable c.coeff s := by
  have h := ChebyshevBounds.idealCount_lSeriesSummable (K := K) hs
  refine .of_norm <| h.norm.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦
    LSeries.norm_term_le s ?_
  simpa using c.norm_coeff_le_card_absNorm_fiber n

theorem abscissa_le_one (c : HeckeCharacter K) : LSeries.abscissaOfAbsConv c.coeff ≤ 1 := by
  have h := LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable (f := c.coeff) (x := 1)
    fun y hy ↦ c.coeff_lSeriesSummable (by simpa using hy)
  simpa using h

end HeckeCharacter

end Deduction2
