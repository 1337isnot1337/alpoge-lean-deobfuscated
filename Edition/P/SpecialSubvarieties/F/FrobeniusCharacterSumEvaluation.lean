/- Reading edition
Evaluates character sums of Frobenius powers at prime places of an abelian extension via
orthogonality, distinguishing unramified places where Frobenius roots are counted from
ramified places with bounded real values.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.SpecialSubvarieties.E.EffectiveNumberTheoryStatements
import P.Analytic.H.HeckeMangoldtAndCompletedZeta
import P.Analytic.F.FrobeniusCharacterWeightedCounts
import P.Analytic.C.ChebotarevCharacterMoments
import P.SpecialSubvarieties.F.FiniteCharacterOrthogonality

namespace Deduction2
namespace Chebotarev

open NumberField IsDedekindDomain

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

omit [NumberField L] [IsGalois K L] in
private theorem exists_maximal_over (v : HeightOneSpectrum (𝓞 K)) :
    ∃ Q : Ideal (𝓞 L), Q.IsMaximal ∧ Q.under (𝓞 K) = v.asIdeal := by
  have : v.asIdeal.IsMaximal := v.isMaximal
  obtain ⟨Q, hQ, hl⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) v.asIdeal
  exact ⟨Q, hQ, (Ideal.over_def Q v.asIdeal).symm⟩

private theorem exists_arithFrobAt_of_maximal (Q : Ideal (𝓞 L)) (hQ : Q.IsMaximal) :
    ∃ σ' : Gal(L/K), IsArithFrobAt (𝓞 K) σ' Q := by
  have := hQ
  exact IsArithFrobAt.exists_of_isInvariant (𝓞 K) Gal(L/K) Q

open scoped Classical in
private theorem frobCharSum_eq_inertia_indicator (hr : galoisCharacterRealization) (hab : ∀ a b : Gal(L/K), a * b = b * a)
    (σ : Gal(L/K)) (v : HeightOneSpectrum (𝓞 K)) (k : ℕ) (hk : 1 ≤ k) (Q : Ideal (𝓞 L))
    (hQMax4 : Q.IsMaximal) (hQ : Q.under (𝓞 K) = v.asIdeal) (σ' : Gal(L/K))
    (hσ' : IsArithFrobAt (𝓞 K) σ' Q) :
    frobeniusMomentSum hr σ v k = if σ⁻¹ * σ' ^ k ∈ Q.inertia Gal(L/K) then
      (Nat.card (Gal(L/K) ⧸ Q.inertia Gal(L/K)) : ℂ) else 0 := by
  have := hQMax4
  have hc : ∀ ψ : Gal(L/K) →* ℂˣ, (realizingHeckeCharacter hr ψ).toFun v.asIdeal =
      if ∀ g ∈ Q.inertia Gal(L/K), ψ g = 1 then ((ψ σ' : ℂˣ) : ℂ) else 0 := by
    intro ψ
    rw [← hQ]
    exact (hr K L ψ).choose_spec.1 Q σ' hσ'
  unfold frobeniusMomentSum galoisCharacters
  rw [← sum_chars_trivial_on_subgroup hab (Q.inertia Gal(L/K)) (σ⁻¹ * σ' ^ k)]
  refine Finset.sum_congr rfl fun ψ _ => ?_
  rw [hc ψ, conj_char_eq_char_inv]
  split_ifs with h
  · simp [map_mul, map_pow, Units.val_mul, Units.val_pow_eq_pow_val]
  · rw [zero_pow (by omega), mul_zero]

theorem not_mem_frobPrimes_of_ramified {v : HeightOneSpectrum (𝓞 K)} (hWitness : v ∈ fullyRamifiedPrimes K L)
    (τ : Gal(L/K)) : v ∉ frobeniusPrimes τ := by
  rintro ⟨Q, hQMax4, hQ, hI, -⟩
  exact hWitness Q hQMax4 hQ hI

open scoped Classical in
theorem frobCharSum_eq_of_unramified (hr : galoisCharacterRealization) (hab : ∀ a b : Gal(L/K), a * b = b * a)
    (σ : Gal(L/K)) (v : HeightOneSpectrum (𝓞 K)) {k : ℕ} (hk : 1 ≤ k) (hWitness : v ∉ fullyRamifiedPrimes K L) :
    frobeniusMomentSum hr σ v k =
      if ∃ τ : Gal(L/K), τ ^ k = σ ∧ v ∈ frobeniusPrimes τ then (Nat.card Gal(L/K) : ℂ) else 0 := by
  obtain ⟨Q, hQMax4, hQ, hI⟩ : ∃ Q : Ideal (𝓞 L), Q.IsMaximal ∧ Q.under (𝓞 K) = v.asIdeal ∧
      Q.inertia Gal(L/K) = ⊥ := by
    by_contra hNonzero
    push Not at hNonzero
    exact hWitness fun Q hm hu => hNonzero Q hm hu
  obtain ⟨σ', hσ'⟩ := exists_arithFrobAt_of_maximal (K := K) Q hQMax4
  rw [frobCharSum_eq_inertia_indicator hr hab σ v k hk Q hQMax4 hQ σ' hσ', hI]
  have hcard : Nat.card (Gal(L/K) ⧸ (⊥ : Subgroup Gal(L/K))) = Nat.card Gal(L/K) := by
    rw [← Subgroup.index_eq_card, Subgroup.index_bot]
  rw [hcard]
  have key : σ⁻¹ * σ' ^ k ∈ (⊥ : Subgroup Gal(L/K)) ↔
      ∃ τ : Gal(L/K), τ ^ k = σ ∧ v ∈ frobeniusPrimes τ := by
    rw [Subgroup.mem_bot, inv_mul_eq_one]
    constructor
    · intro h
      exact ⟨σ', h.symm, Q, hQMax4, hQ, hI, hσ'⟩
    · rintro ⟨τ, hτ, Q', hQPrimeEq, hQ', hI', hRest⟩
      have := hQMax4
      have := hQPrimeEq
      have : v.asIdeal.IsMaximal := v.isMaximal
      have : Q.LiesOver v.asIdeal := ⟨hQ.symm⟩
      have : Q'.LiesOver v.asIdeal := ⟨hQ'.symm⟩
      obtain ⟨g, hg⟩ := Ideal.exists_smul_eq_of_isGaloisGroup v.asIdeal Q Q' Gal(L/K)
      have h1 := hσ'.conj g
      rw [hg, hab g σ', mul_assoc, mul_inv_cancel, mul_one] at h1
      have h2 := hRest.mul_inv_mem_inertia h1
      rw [hI', Subgroup.mem_bot, mul_inv_eq_one] at h2
      subst h2
      exact hτ.symm
  simp only [key]

theorem frobCharSum_bounds_of_ramified (hr : galoisCharacterRealization) (hab : ∀ a b : Gal(L/K), a * b = b * a)
    (σ : Gal(L/K)) (v : HeightOneSpectrum (𝓞 K)) {k : ℕ} (hk : 1 ≤ k) (hWitness : v ∈ fullyRamifiedPrimes K L) :
    (frobeniusMomentSum hr σ v k).im = 0 ∧ 0 ≤ (frobeniusMomentSum hr σ v k).re ∧
      (frobeniusMomentSum hr σ v k).re ≤ (Nat.card Gal(L/K) : ℝ) / 2 := by
  obtain ⟨Q, hQMax4, hQ⟩ := exists_maximal_over (L := L) v
  obtain ⟨σ', hσ'⟩ := exists_arithFrobAt_of_maximal (K := K) Q hQMax4
  have hNonzero := hWitness Q hQMax4 hQ
  rw [frobCharSum_eq_inertia_indicator hr hab σ v k hk Q hQMax4 hQ σ' hσ']
  have hmul : Nat.card (Q.inertia Gal(L/K)) * Nat.card (Gal(L/K) ⧸ Q.inertia Gal(L/K)) =
      Nat.card Gal(L/K) := by
    rw [← Subgroup.index_eq_card]
    exact Subgroup.card_mul_index _
  have h2 : 2 ≤ Nat.card (Q.inertia Gal(L/K)) := (Subgroup.one_lt_card_iff_ne_bot _).mpr hNonzero
  split_ifs
  · refine ⟨Complex.natCast_im _, by simp, ?_⟩
    rw [Complex.natCast_re, le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    have : Nat.card (Gal(L/K) ⧸ Q.inertia Gal(L/K)) * 2 ≤ Nat.card Gal(L/K) := by
      rw [← hmul]
      nlinarith [h2]
    exact_mod_cast this
  · simp
    positivity

end

end Chebotarev
end Deduction2
