/- Reading edition
Proves that for an abelian extension the Dedekind zeta function of L factors, for Re s >
1, as a product of Hecke L-series realizing the characters of the Galois group.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.F.FrobeniusPrimeSetsAndHeckeGRH
import P.Analytic.H.HeckeMangoldtAndCompletedZeta
import P.Analytic.H.HeckeLSeriesEulerLogarithm
import P.Analytic.F.FrobeniusCharacterWeightedCounts
import P.Analytic.M.MangoldtCharacterDecomposition

namespace Deduction2
namespace Chebotarev

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

private lemma lseriesSummable_div_log {f : ℕ → ℂ} {s : ℂ} (hf : LSeriesSummable f s) :
    LSeriesSummable (fun n ↦ f n / (Real.log n : ℂ)) s := by
  have hn : Summable (fun n ↦ ‖LSeries.term f s n‖) := summable_norm_iff.mpr hf
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine Summable.of_norm_bounded (hn.mul_left (Real.log 2)⁻¹) (fun n ↦ ?_)
  rcases Nat.lt_or_ge n 2 with h | h
  · interval_cases n <;> (simp [LSeries.term]; try positivity)
  · have hl : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) (by exact_mod_cast h)
    have hNNe : n ≠ 0 := by omega
    simp only [LSeries.term, hNNe, ite_false]
    rw [div_right_comm, norm_div, Complex.norm_real, Real.norm_of_nonneg (by linarith),
      div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ h2 hl) (norm_nonneg _)

theorem dedekindZeta_eq_prod_heckeLSeries (hr : galoisCharacterRealization) (hab : ∀ a b : Gal(L/K), a * b = b * a)
    {s : ℂ} (hs : 1 < s.re) :
    dedekindZeta L s = ∏ ψ ∈ galoisCharacters K L, (realizingHeckeCharacter hr ψ).lSeries s := by
  have hsum : ∀ ψ ∈ galoisCharacters K L,
      LSeriesSummable (fun n ↦ (realizingHeckeCharacter hr ψ).twistedMangoldt n / (Real.log n : ℂ)) s :=
    fun ψ _ ↦ lseriesSummable_div_log (HeckeCharacter.twistedMangoldt_summable _ hs)
  rw [ChebyshevBounds.dedekindZeta_eq_exp_series hs,
    Finset.prod_congr rfl (fun ψ _ ↦ HeckeCharacter.lSeries_eq_exp_log_series (realizingHeckeCharacter hr ψ) hs),
    ← Complex.exp_sum, ← LSeries_sum hsum]
  congr 1
  refine LSeries_congr (fun {n} _ ↦ ?_) s
  simp only [Finset.sum_apply]
  rw [← Finset.sum_div, ← numberFieldMangoldt_eq_sum_twisted hr hab n]

end

end Chebotarev
end Deduction2
