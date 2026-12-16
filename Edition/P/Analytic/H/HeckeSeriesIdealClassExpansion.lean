/- Reading edition
Expands a Hecke L-series for Re s > 1 into signed norm series over coprime ideal class
representatives, normalized by the number of torsion units.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.H.HeckeThetaAndTraceDualDefinitions
import P.Analytic.S.ScaledHeckeElementCharacter
import P.Analytic.C.ConeSeriesAsPrincipalIdealSum
import P.Analytic.I.InverseClassReindexing
import P.Analytic.H.HeckeLSeriesAsIdealSum
import P.Analytic.I.IdealSumsSplitByClass

namespace Deduction2

namespace HeckeAnalysis

open NumberField NumberField.InfinitePlace Complex

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

theorem hecke_series_eq_class_sum (c : HeckeCharacter K) {ι : Type*} [Fintype ι] (J : ι → (Ideal (𝓞 K))⁰)
    (hIndexJ : Function.Bijective fun i ↦ ClassGroup.mk0 (J i))
    (hcop : ∀ i, IsCoprime (J i : Ideal (𝓞 K)) c.modulus) {s : ℂ} (hs : 1 < s.re) :
    c.lSeries s = ((Units.torsionOrder K : ℕ) : ℂ)⁻¹ *
      ∑ i, ((Ideal.absNorm (J i : Ideal (𝓞 K)) : ℕ) : ℂ) ^ s *
        weightedConeSeries (((J i : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) : Set K)
          (fun x ↦ scaledElementChar c (J i) x * realPlaceSignProduct c.realSignPlaces x) s := by
  classical
  set w : ℂ := ((Units.torsionOrder K : ℕ) : ℂ) with hw
  have hw0 : w ≠ 0 := by
    rw [hw, Nat.cast_ne_zero]
    exact Nat.card_pos.ne'
  set g : Ideal (𝓞 K) → ℂ := fun P ↦ c.toFun P * ((Ideal.absNorm P : ℕ) : ℂ) ^ (-s) with hg
  have key : ∀ J : (Ideal (𝓞 K))⁰, IsCoprime (J : Ideal (𝓞 K)) c.modulus →
      ∑' I : {I : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 I = (ClassGroup.mk0 J)⁻¹},
          c.toFun ((I : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) *
            ((Ideal.absNorm ((I : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) : ℕ) : ℂ) ^ (-s) =
        w⁻¹ * (((Ideal.absNorm (J : Ideal (𝓞 K)) : ℕ) : ℂ) ^ s *
          weightedConeSeries (((J : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) : Set K)
            (fun x ↦ scaledElementChar c J x * realPlaceSignProduct c.realSignPlaces x) s) := by
    intro J hJNe2
    have hJNe3 : (J : Ideal (𝓞 K)) ≠ ⊥ := nonZeroDivisors.coe_ne_zero J
    have hToFunNe : c.toFun J ≠ 0 := fun h ↦ ((c.eq_zero_iff _ hJNe3).1 h) hJNe2
    have hNormNe8 : ((Ideal.absNorm (J : Ideal (𝓞 K)) : ℕ) : ℂ) ≠ 0 := by
      rw [Nat.cast_ne_zero]
      exact fun h ↦ hJNe3 (Ideal.absNorm_eq_zero_iff.1 h)
    have hNormCpowNe : ((Ideal.absNorm (J : Ideal (𝓞 K)) : ℕ) : ℂ) ^ s ≠ 0 := by
      rw [Ne, cpow_eq_zero_iff]
      exact fun h ↦ hNormNe8 h.1
    have hRepAll : ∀ I : {I : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 I = (ClassGroup.mk0 J)⁻¹},
        c.toFun ((I : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) *
            ((Ideal.absNorm ((I : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) : ℕ) : ℂ) ^ (-s) =
          (((Ideal.absNorm (J : Ideal (𝓞 K)) : ℕ) : ℂ) ^ s * (c.toFun J)⁻¹) *
            g (((I : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) * J) := by
      intro I
      simp only [hg]
      rw [map_mul Ideal.absNorm, Nat.cast_mul, natCast_mul_natCast_cpow, c.map_mul,
        cpow_neg ((Ideal.absNorm (J : Ideal (𝓞 K)) : ℕ) : ℂ)]
      field_simp
    have hW : ∀ a : 𝓞 K, a ≠ 0 →
        (fun x ↦ scaledElementChar c J x * realPlaceSignProduct c.realSignPlaces x) (a : K) =
          (fun P ↦ c.toFun P / c.toFun J) (Ideal.span {a}) := by
      intro a ha
      simp only
      rw [scaledElementChar_coe, toFun_span_eq_mul_sign c ha]
      ring
    rw [tsum_congr hRepAll, tsum_mul_left, tsum_inverse_class_eq_tsum_principal_multiples J g,
      weightedConeSeries_eq_principal_ideal_sum J _ (fun P ↦ c.toFun P / c.toFun J) hW s]
    have hinner : ∑' P : {P : (Ideal (𝓞 K))⁰ //
          (J : Ideal (𝓞 K)) ∣ P ∧ (P : Ideal (𝓞 K)).IsPrincipal},
        c.toFun ((P : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) / c.toFun J *
          ((Ideal.absNorm ((P : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) : ℕ) : ℂ) ^ (-s) =
        (c.toFun J)⁻¹ * ∑' P : {P : (Ideal (𝓞 K))⁰ //
          (J : Ideal (𝓞 K)) ∣ P ∧ (P : Ideal (𝓞 K)).IsPrincipal},
            g ((P : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) := by
      rw [← tsum_mul_left]
      refine tsum_congr fun P ↦ ?_
      simp only [hg]
      ring
    rw [hinner]
    field_simp
    rw [hw]
  rw [lSeries_eq_tsum_over_ideals c hs, tsum_eq_sum_classGroup_tsum (summable_hecke_ideal_terms c hs)]
  let e : ι ≃ ClassGroup (𝓞 K) := (Equiv.ofBijective _ hIndexJ).trans (Equiv.inv _)
  rw [← e.sum_comp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact key (J i) (hcop i)

end HeckeAnalysis

end Deduction2
