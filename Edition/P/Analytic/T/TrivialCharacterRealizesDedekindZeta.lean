/- Reading edition
Assuming every Galois character is realized by a Hecke character, shows that the character
realizing the trivial one takes value one, has the field's Mangoldt coefficients, and has
L-series equal to the Dedekind zeta function.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.F.FrobeniusPrimeSetsAndHeckeGRH
import P.Analytic.H.HeckeMangoldtAndCompletedZeta
import P.Analytic.H.HeckeLSeriesEulerLogarithm
import P.Analytic.F.FrobeniusCharacterWeightedCounts

namespace Deduction2
namespace Chebotarev

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

theorem realizing_trivial_toFun_eq_one (hr : galoisCharacterRealization) (v : HeightOneSpectrum (𝓞 K)) :
    (realizingHeckeCharacter (K := K) (L := L) hr 1).toFun v.asIdeal = 1 := by
  classical
  have hVMaximal : v.asIdeal.IsMaximal := v.isPrime.isMaximal v.ne_bot
  obtain ⟨Q, hQMaximal, hQ⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) v.asIdeal
  obtain ⟨σ, hσ⟩ := IsArithFrobAt.exists_of_isInvariant (𝓞 K) Gal(L/K) Q
  have h := (hr K L 1).choose_spec.1 Q σ hσ
  have hu : Q.under (𝓞 K) = v.asIdeal := (Ideal.LiesOver.over (P := Q) (p := v.asIdeal)).symm
  rw [hu] at h
  unfold realizingHeckeCharacter
  rw [h]
  simp

theorem realizing_trivial_twistedMangoldt_eq (hr : galoisCharacterRealization) (n : ℕ) :
    (realizingHeckeCharacter (K := K) (L := L) hr 1).twistedMangoldt n = (ChebyshevBounds.numberFieldMangoldt K n : ℂ) := by
  unfold HeckeCharacter.twistedMangoldt ChebyshevBounds.numberFieldMangoldt
  have hc := Complex.ofRealHom.toAddMonoidHom.map_finsum_of_injective Complex.ofReal_injective
    (fun v : HeightOneSpectrum (𝓞 K) => ∑ k ∈ Finset.Icc 1 n,
      if Ideal.absNorm v.asIdeal ^ k = n then Real.log (Ideal.absNorm v.asIdeal) else 0)
  simp only [RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe, Complex.ofRealHom_eq_coe] at hc
  rw [hc]
  refine finsum_congr fun v => ?_
  push_cast
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [realizing_trivial_toFun_eq_one (L := L) hr v, one_pow, one_mul]
  split_ifs <;> simp

theorem realizing_trivial_lSeries_eq_dedekindZeta (hr : galoisCharacterRealization) {s : ℂ} (hs : 1 < s.re) :
    (realizingHeckeCharacter (K := K) (L := L) hr 1).lSeries s = dedekindZeta K s := by
  rw [HeckeCharacter.lSeries_eq_exp_log_series _ hs, ChebyshevBounds.dedekindZeta_eq_exp_series hs]
  congr 2
  funext n
  rw [realizing_trivial_twistedMangoldt_eq (L := L) hr n]

end

end Chebotarev
end Deduction2
