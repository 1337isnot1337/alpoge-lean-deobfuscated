/- Reading edition
Shows that if a positive power βⁿ lies in the S-unit subgroup of Kˣ then β itself lies in
the S-unit subgroup.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.F.FrobeniusPrimeSetsAndHeckeGRH
import P.Analytic.R.RayNormQuotientsAndReciprocity
import P.Analytic.R.RayNormIndexDefinitions
import P.Analytic.K.KummerTheoryDefinitions
import P.Analytic.L.LocalCongruenceAndPositivity

namespace Deduction2.ZetaDivisibility.CoverStatement

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable {K : Type} [Field K] [NumberField K]

theorem mem_sUnitSubgroup_of_pow_mem (S : Finset (Ideal (𝓞 K))) {n : ℕ} (hn : 0 < n) (β : Kˣ)
    (h : β ^ n ∈ RayNormReciprocity.NormIndex.sUnitSubgroup K S) : β ∈ RayNormReciprocity.NormIndex.sUnitSubgroup K S := by
  classical
  unfold RayNormReciprocity.NormIndex.sUnitSubgroup at h ⊢
  simp only [Subgroup.mem_iInf] at h ⊢
  intro q hq
  have hAtQ := h q hq
  obtain ⟨hqm, -⟩ := hq
  have hQNeBot : q ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField hqm (RingOfIntegers.not_isField K)
  let v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) := ⟨q, hqm.isPrime, hQNeBot⟩
  have hIdealEqQ : v.asIdeal = q := rfl
  have : q.IsPrime := hqm.isPrime
  rw [RayNormReciprocity.NormIndex.mem_localCongruence_iff] at hAtQ ⊢
  obtain ⟨x, y, hx, hy, he, -⟩ := hAtQ
  have hvx : v.valuation K (algebraMap (𝓞 K) K x) = 1 :=
    (IsDedekindDomain.HeightOneSpectrum.valuation_eq_one_iff_notMem (v := v)).2 hx
  have hvy : v.valuation K (algebraMap (𝓞 K) K y) = 1 :=
    (IsDedekindDomain.HeightOneSpectrum.valuation_eq_one_iff_notMem (v := v)).2 hy
  have hValBetaPowOne : v.valuation K (β : K) ^ n = 1 := by
    have := congrArg (v.valuation K) he
    rw [map_mul, Units.val_pow_eq_pow_val, map_pow] at this
    have hx' : v.valuation K (x : K) = 1 := hvx
    have hy' : v.valuation K (y : K) = 1 := hvy
    rw [hx', hy', mul_one] at this
    exact this
  have hNNeZero : n ≠ 0 := Nat.pos_iff_ne_zero.mp hn
  have hv1 : v.valuation K (β : K) = 1 := by
    rcases lt_trichotomy (v.valuation K (β : K)) 1 with hlt | heq | hgt
    · exfalso
      have := pow_lt_one₀ zero_le hlt hNNeZero
      rw [hValBetaPowOne] at this
      exact lt_irrefl _ this
    · exact heq
    · exfalso
      have := one_lt_pow₀ hgt hNNeZero
      rw [hValBetaPowOne] at this
      exact lt_irrefl _ this
  obtain ⟨a, d, hDenomMulBeta⟩ :=
    IsDedekindDomain.HeightOneSpectrum.exists_primeCompl_mul_eq_of_integer v (β : K) hv1.le
  have hValDenomOne : v.valuation K (algebraMap (𝓞 K) K (d : 𝓞 K)) = 1 :=
    (IsDedekindDomain.HeightOneSpectrum.valuation_eq_one_iff_notMem (v := v)).2 d.2
  have hav : v.valuation K (algebraMap (𝓞 K) K a) = 1 := by
    rw [← hDenomMulBeta, map_mul, hv1, hValDenomOne, mul_one]
  have ha : a ∉ q :=
    (IsDedekindDomain.HeightOneSpectrum.valuation_eq_one_iff_notMem (v := v)).1 hav
  refine ⟨a, d, ha, d.2, hDenomMulBeta, ?_⟩
  simp

end

end Deduction2.ZetaDivisibility.CoverStatement
