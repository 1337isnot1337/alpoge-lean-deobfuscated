/- Reading edition
Combines the Dedekind functional equation, extended Riemann hypothesis, Hecke analytic
properties, order hypothesis, and character realization to obtain the abelian Frobenius
counting bound with constant 3/2.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.SpecialSubvarieties.E.EffectiveNumberTheoryStatements
import P.SpecialSubvarieties.C.CompletedFunctionAnalyticConditions
import P.SpecialSubvarieties.A.AbelianChebotarevBoundStatements
import P.Analytic.F.FrobeniusCharacterWeightedCounts
import P.SpecialSubvarieties.L.LogDiscriminantAndDegreeBounds
import P.SpecialSubvarieties.A.AbelianFrobeniusCoefficientBounds
import P.SpecialSubvarieties.A.AbelianCharacterAnalyticFactors
import P.SpecialSubvarieties.C.CyclicFixedFieldsAndClassDensities
import P.SpecialSubvarieties.E.ExplicitPrimeCountingErrorFunctions
import P.SpecialSubvarieties.W.WeightedCoefficientPartialSumEstimate
import P.SpecialSubvarieties.W.WeightedSumToLogarithmicIntegral

namespace Deduction2
namespace ExplicitEstimates

open NumberField IsDedekindDomain

theorem abelian_chebotarev_three_halves (hFE : dedekindZetaFunctionalEquation) (hERH2 : internalERH) (hhk : heckeAnalyticContinuation)
    (hOrderNonneg10 : completedHeckeGrowthBound) (hr : galoisCharacterRealization) : abelianChebotarevCountingBound (3 / 2) := by
  classical
  intro K L _ _ _ _ _ _ hab σ x hx
  obtain ⟨F, a, b, hF, hab', hsym⟩ := Chebotarev.exists_abelian_character_factors hFE hERH2 hhk hOrderNonneg10 hr hab
  have hg : (0 : ℝ) < (Nat.card Gal(L/K) : ℝ) := by exact_mod_cast Nat.card_pos
  have hN1 : (1 : ℝ) ≤ (Module.finrank ℚ L : ℝ) := Nat.one_le_cast.mpr Module.finrank_pos
  have hl : 0 ≤ logAbsDiscriminant L := logAbsDiscriminant_nonneg L
  have h1 : (1 : Gal(L/K) →* ℂˣ) ∈ Chebotarev.galoisCharacters K L := by simp [Chebotarev.galoisCharacters]
  have hm : ∑ ψ ∈ Chebotarev.galoisCharacters K L, (starRingEnd ℂ) ((ψ σ : ℂˣ) : ℂ) *
      (((if ψ = 1 then 1 else 0 : ℕ)) : ℂ) = 1 := by
    rw [Finset.sum_eq_single_of_mem 1 h1 (fun ψ _ hψ => by simp [hψ])]
    simp
  have hQ : ∑ ψ ∈ Chebotarev.galoisCharacters K L, Real.log (if ψ = 1 then |(discr L : ℝ)| else 1) =
      logAbsDiscriminant L := by
    rw [Finset.sum_eq_single_of_mem 1 h1 (fun ψ _ hψ => by simp [hψ])]
    simp [logAbsDiscriminant]
  have hcard : (Chebotarev.galoisCharacters K L).card = Nat.card Gal(L/K) := by
    have e1 : (Chebotarev.galoisCharacters K L).card = Nat.card (Gal(L/K) →* ℂˣ) := by
      unfold Chebotarev.galoisCharacters
      rw [← Nat.card_eq_card_finite_toFinset, Nat.card_univ]
    rw [e1]
    let _ : CommGroup Gal(L/K) := { (inferInstance : Group Gal(L/K)) with mul_comm := hab }
    have _ : NeZero ((Monoid.exponent Gal(L/K) : ℕ) : ℂ) :=
      ⟨Nat.cast_ne_zero.mpr Monoid.exponent_ne_zero_of_finite⟩
    exact CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity Gal(L/K) ℂ
  have hCardRank : (Nat.card Gal(L/K) : ℝ) * Module.finrank ℚ K = Module.finrank ℚ L := by
    rw [IsGalois.card_aut_eq_finrank, ← Module.finrank_mul_finrank ℚ K L]
    push_cast
    ring
  have hA : ∑ ψ ∈ Chebotarev.galoisCharacters K L, ((a ψ + b ψ : ℕ) : ℝ) = (Module.finrank ℚ L : ℝ) := by
    have e : ∀ ψ, ((a ψ + b ψ : ℕ) : ℝ) = (Module.finrank ℚ K : ℝ) := by
      intro ψ
      rw [hab' ψ]
    rw [Finset.sum_congr rfl (fun ψ _ => e ψ), Finset.sum_const, nsmul_eq_mul, hcard, hCardRank]
  have hM : ∑ ψ ∈ Chebotarev.galoisCharacters K L, (((if ψ = 1 then 1 else 0 : ℕ)) : ℝ) = 1 := by
    rw [Finset.sum_eq_single_of_mem 1 h1 (fun ψ _ hψ => by simp [hψ])]
    simp
  have key : ∀ t : ℝ, 16 ≤ t →
      |∑ n ∈ Finset.Iic ⌊t⌋₊, (Chebotarev.characterWeightedCoeff hr σ n).re - t| ≤
        primeCountingErrorTerm (logAbsDiscriminant L) (Module.finrank ℚ L) 1 t := by
    intro t ht
    have h0 := weighted_partial_sum_error_bound (Chebotarev.galoisCharacters K L) F (fun ψ => (Chebotarev.realizingHeckeCharacter hr ψ).twistedMangoldt)
      (fun ψ => if ψ = 1 then 1 else 0) a b (fun ψ => if ψ = 1 then |(discr L : ℝ)| else 1)
      hF hsym (fun ψ => (starRingEnd ℂ) ((ψ σ : ℂˣ) : ℂ)) 1
      (fun ψ _ => le_of_eq (by rw [Complex.norm_conj, Chebotarev.norm_galois_character_eq_one]))
      (fun n => ⟨le_trans (mul_nonneg (Nat.cast_nonneg _) (Chebotarev.frobenius_weight_nonneg σ n))
        (Chebotarev.scaled_frobenius_weight_le_sum_re hr hab σ n), Chebotarev.abelian_character_sum_im_eq_zero hr hab σ n⟩)
      (by rw [hm]; simp) t ht
    beta_reduce at h0
    rw [hm, hQ, hA, hM, one_mul] at h0
    simp only [Complex.one_re, one_mul] at h0
    exact h0
  have hψ : ∀ t : ℝ, 16 ≤ t →
      |∑ k ∈ Finset.Iic ⌊t⌋₊, (Nat.card Gal(L/K) : ℝ) * Chebotarev.frobeniusPrimePowerWeight σ k - t| ≤
        primeCountingErrorTerm (logAbsDiscriminant L) (Module.finrank ℚ L) 1 t + 2 * logAbsDiscriminant L * Real.log t := by
    intro t ht
    have hTGeTwo : (2 : ℝ) ≤ t := by linarith
    have hSumNonneg : 0 ≤ ∑ n ∈ Finset.Iic ⌊t⌋₊,
        ((Chebotarev.characterWeightedCoeff hr σ n).re - (Nat.card Gal(L/K) : ℝ) * Chebotarev.frobeniusPrimePowerWeight σ n) :=
      Finset.sum_nonneg (fun n _ => sub_nonneg.mpr (Chebotarev.scaled_frobenius_weight_le_sum_re hr hab σ n))
    have hR1 := Chebotarev.sum_character_discrepancy_le hr hab σ t hTGeTwo
    have hsplit : ∑ n ∈ Finset.Iic ⌊t⌋₊, (Nat.card Gal(L/K) : ℝ) * Chebotarev.frobeniusPrimePowerWeight σ n =
        ∑ n ∈ Finset.Iic ⌊t⌋₊, (Chebotarev.characterWeightedCoeff hr σ n).re - ∑ n ∈ Finset.Iic ⌊t⌋₊,
          ((Chebotarev.characterWeightedCoeff hr σ n).re - (Nat.card Gal(L/K) : ℝ) * Chebotarev.frobeniusPrimePowerWeight σ n) := by
      rw [Finset.sum_sub_distrib]
      ring
    have hk := key t ht
    rw [hsplit]
    have := abs_sub (∑ n ∈ Finset.Iic ⌊t⌋₊, (Chebotarev.characterWeightedCoeff hr σ n).re - t)
      (∑ n ∈ Finset.Iic ⌊t⌋₊,
        ((Chebotarev.characterWeightedCoeff hr σ n).re - (Nat.card Gal(L/K) : ℝ) * Chebotarev.frobeniusPrimePowerWeight σ n))
    rw [abs_of_nonneg hSumNonneg] at this
    calc _ = |∑ n ∈ Finset.Iic ⌊t⌋₊, (Chebotarev.characterWeightedCoeff hr σ n).re - t - ∑ n ∈ Finset.Iic ⌊t⌋₊,
          ((Chebotarev.characterWeightedCoeff hr σ n).re - (Nat.card Gal(L/K) : ℝ) * Chebotarev.frobeniusPrimePowerWeight σ n)| := by
          congr 1; ring
      _ ≤ _ := this
      _ ≤ _ := by linarith
  have h0 : Chebotarev.frobeniusPrimeCountAtNorm σ 0 = 0 := by
    unfold Chebotarev.frobeniusPrimeCountAtNorm
    have he : {v ∈ frobeniusPrimes σ | Ideal.absNorm v.asIdeal = 0} = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.mpr ?_
      intro v hWitness
      exact v.ne_bot (Ideal.absNorm_eq_zero_iff.mp hWitness.2)
    rw [he, Set.ncard_empty]
  have hCountOne : Chebotarev.frobeniusPrimeCountAtNorm σ 1 = 0 := by
    unfold Chebotarev.frobeniusPrimeCountAtNorm
    have he : {v ∈ frobeniusPrimes σ | Ideal.absNorm v.asIdeal = 1} = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.mpr ?_
      intro v hWitness
      exact v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.mp hWitness.2)
    rw [he, Set.ncard_empty]
  have hSeriesAux := log_integral_error_of_weighted_bound
    (fun n => (Nat.card Gal(L/K) : ℝ) * (Chebotarev.frobeniusPrimeCountAtNorm σ n : ℝ))
    (fun n => (Nat.card Gal(L/K) : ℝ) * Chebotarev.frobeniusPrimePowerWeight σ n)
    (logAbsDiscriminant L) (Module.finrank ℚ L : ℝ) hl hN1
    (fun n => mul_nonneg hg.le (Nat.cast_nonneg _))
    (by simp only [h0, Nat.cast_zero, mul_zero])
    (by simp only [hCountOne, Nat.cast_zero, mul_zero])
    (by
      intro n
      have ha := Chebotarev.count_mul_log_le_frobenius_weight σ n
      have hb := Chebotarev.scaled_weight_le_finrank_mangoldt σ n
      have hc : 0 ≤ (Nat.card Gal(L/K) : ℝ) * (Chebotarev.frobeniusPrimeCountAtNorm σ n : ℝ) * Real.log n :=
        mul_nonneg (mul_nonneg hg.le (Nat.cast_nonneg _)) (Real.log_natCast_nonneg n)
      have he : 0 ≤ (Nat.card Gal(L/K) : ℝ) *
          (Chebotarev.frobeniusPrimePowerWeight σ n - (Chebotarev.frobeniusPrimeCountAtNorm σ n : ℝ) * Real.log n) :=
        mul_nonneg hg.le (sub_nonneg.mpr ha)
      constructor
      · linarith
      · linarith)
    (by
      intro p hp
      rw [Chebotarev.frobenius_weight_at_prime σ hp]
      ring)
    (fun n => Chebotarev.scaled_weight_le_finrank_mangoldt σ n)
    hψ x hx
  rw [← Finset.mul_sum] at hSeriesAux
  rw [Chebotarev.frobenius_count_eq_sum_norm_counts, Chebotarev.class_density_of_comm hab σ]
  set S := ∑ n ∈ Finset.Iic ⌊x⌋₊, (Chebotarev.frobeniusPrimeCountAtNorm σ n : ℝ) with hS
  set g := (Nat.card Gal(L/K) : ℝ) with hgd
  set N := (Module.finrank ℚ L : ℝ) with hNBound2
  have e1 : S - 1 / g * logarithmicIntegral x = (g * S - logarithmicIntegral x) / g := by field_simp
  have e2 : 3 / 2 * (1 / g) * √x * (logAbsDiscriminant L + N * Real.log x) * g =
      3 / 2 * √x * (logAbsDiscriminant L + N * Real.log x) := by field_simp
  rw [e1, abs_div, abs_of_pos hg, div_le_iff₀ hg, e2]
  exact hSeriesAux

end ExplicitEstimates
end Deduction2
