/- Reading edition
Bounds the ray quotient cardinality times the prime zeta sum over trivial ray class primes
by the sum over characters of log norms of the associated Hecke L-series.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.R.RayCharacterMangoldtSum
import P.Analytic.R.RayNormPrimeSets
import P.Analytic.P.PrimeIdealZetaSummability
import P.Analytic.H.HeckeLSeriesEulerLogarithm
import P.Analytic.F.FiniteMonoidCharacterOrthogonality
import P.Analytic.R.RayNormClassQuotientMonoid

namespace Deduction2

namespace RayNormReciprocity

namespace ResidueRing

open NumberField NumberField.InfinitePlace Filter Topology

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M] {m : Ideal (𝓞 K)}

private lemma twistedMangoldt_div_log_summable {L : Type} [Field L] [NumberField L]
    (c : HeckeCharacter L) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n ↦ c.twistedMangoldt n / (Real.log n : ℂ)) s := by
  have h := HeckeCharacter.twistedMangoldt_summable c hs
  unfold LSeriesSummable at *
  have hLogTwoPos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine Summable.of_norm_bounded
    (g := fun n ↦ ‖LSeries.term c.twistedMangoldt s n‖ / Real.log 2)
    ((summable_norm_iff.mpr h).div_const _) ?_
  intro n
  rcases n with _ | _ | n
  · simp [LSeries.term_def]
  · simp [LSeries.term_def]
    positivity
  · have hn : (2:ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by push_cast; linarith
    have hl : Real.log 2 ≤ Real.log ((n + 2 : ℕ) : ℝ) := Real.log_le_log (by norm_num) hn
    rw [LSeries.term_def, LSeries.term_def, if_neg (by omega), if_neg (by omega), div_right_comm,
      norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (lt_of_lt_of_le hLogTwoPos hl)]
    exact div_le_div_of_nonneg_left (norm_nonneg _) hLogTwoPos hl

open scoped Classical in
private lemma card_mul_split_count_le_char_sum (hm : m ≠ ⊥) [Finite (RayNormQuotient K M m)]
    [Fintype (RayNormQuotient K M m →* ℂˣ)] (n : ℕ) :
    (Nat.card (RayNormQuotient K M m) : ℝ) *
        ({v ∈ trivialRayClassPrimes K M m | Ideal.absNorm v.asIdeal = n}.ncard : ℝ) ≤
      (∑ χ : RayNormQuotient K M m →* ℂˣ, (rayCharacterToHecke hm χ).twistedMangoldt n / (Real.log n : ℂ)).re := by
  set h : ℝ := (Nat.card (RayNormQuotient K M m) : ℝ) with hh
  have h0 : 0 ≤ h := Nat.cast_nonneg _
  rw [← Finset.sum_div, ← finsum_eq_sum_of_fintype, finsum_twistedMangoldt_rayCharacters hm n]
  set G : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℝ := fun v ↦
    ∑ k ∈ Finset.Icc 1 n, if Ideal.absNorm v.asIdeal ^ k = n ∧ IsCoprime v.asIdeal m ∧
        rayNormRelation K M m (v.asIdeal ^ k) ⊤ then h * Real.log (Ideal.absNorm v.asIdeal) else 0
    with hGEq2
  have hG : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K),
      (∑ k ∈ Finset.Icc 1 n, if Ideal.absNorm v.asIdeal ^ k = n ∧ IsCoprime v.asIdeal m ∧
        rayNormRelation K M m (v.asIdeal ^ k) ⊤ then
          (Nat.card (RayNormQuotient K M m) : ℂ) * (Real.log (Ideal.absNorm v.asIdeal) : ℂ) else 0) =
        ((G v : ℝ) : ℂ) := by
    intro v
    simp only [hGEq2, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs <;> simp [hh]
  rw [finsum_congr hG]
  have hNonneg29 : ∀ v, 0 ≤ G v := fun v ↦ Finset.sum_nonneg fun k _ ↦ by
    split_ifs
    · exact mul_nonneg h0 (Real.log_natCast_nonneg _)
    · exact le_rfl
  have hAbsNormNeZero : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K), Ideal.absNorm v.asIdeal ≠ 0 :=
    fun v ↦ by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot
  have hne1 : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K), Ideal.absNorm v.asIdeal ≠ 1 :=
    fun v ↦ by rw [Ne, Ideal.absNorm_eq_one_iff]; exact v.isPrime.ne_top
  rcases lt_or_ge n 2 with hn | hn
  · have hNormFiberEmpty : {v ∈ trivialRayClassPrimes K M m | Ideal.absNorm v.asIdeal = n} = ∅ := by
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro _ hWitness
      have := hAbsNormNeZero v
      have := hne1 v
      omega
    have hLogNZero : Real.log (n : ℝ) = 0 := by
      interval_cases n <;> simp
    rw [hNormFiberEmpty, Set.ncard_empty, hLogNZero]
    simp
  have hfin : {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) |
      Ideal.absNorm v.asIdeal ≤ n}.Finite :=
    (Ideal.finite_setOfPred_absNorm_le n).preimage fun a _ b _ hab ↦
      IsDedekindDomain.HeightOneSpectrum.ext hab
  set T := hfin.toFinset with hT
  have hsupp : Function.support (fun v ↦ ((G v : ℝ) : ℂ)) ⊆ (T : Set _) := by
    intro v hWitness
    rw [Function.mem_support] at hWitness
    rw [hT, Set.Finite.coe_toFinset, Set.mem_ofPred_eq]
    by_contra hvSpec
    apply hWitness
    rw [Complex.ofReal_eq_zero]
    refine Finset.sum_eq_zero fun k hk ↦ if_neg ?_
    rintro ⟨h1, -⟩
    apply hvSpec
    rw [← h1]
    exact Nat.le_self_pow (by rw [Finset.mem_Icc] at hk; omega) _
  have hLogNPos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
  rw [finsum_eq_sum_of_support_subset _ hsupp, ← Complex.ofReal_sum, ← Complex.ofReal_div,
    Complex.ofReal_re, le_div_iff₀ hLogNPos]
  set P := T.filter (fun v ↦ v ∈ trivialRayClassPrimes K M m ∧ Ideal.absNorm v.asIdeal = n) with hP
  have hNormFiberEq : {v ∈ trivialRayClassPrimes K M m | Ideal.absNorm v.asIdeal = n} = (P : Set _) := by
    ext v
    simp only [hP, hT, Set.mem_ofPred_eq, Finset.coe_filter, Set.Finite.mem_toFinset]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h2.le, h1, h2⟩
    · rintro ⟨-, h1, h2⟩
      exact ⟨h1, h2⟩
  rw [hNormFiberEq, Set.ncard_coe_finset]
  calc h * (P.card : ℝ) * Real.log n = ∑ _v ∈ P, h * Real.log n := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ ∑ v ∈ P, G v := by
        refine Finset.sum_le_sum fun v hWitness ↦ ?_
        rw [hP, Finset.mem_filter] at hWitness
        obtain ⟨-, ⟨hv1, hvUpper⟩, hvNormEq⟩ := hWitness
        have hk : (1 : ℕ) ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
        refine le_trans ?_ (Finset.single_le_sum (f := fun k ↦ if Ideal.absNorm v.asIdeal ^ k = n ∧
          IsCoprime v.asIdeal m ∧ rayNormRelation K M m (v.asIdeal ^ k) ⊤ then
            h * Real.log (Ideal.absNorm v.asIdeal) else 0) (fun k _ ↦ ?_) hk)
        · simp only [pow_one]
          rw [if_pos ⟨hvNormEq, hv1, hvUpper⟩, hvNormEq]
        · split_ifs
          · exact mul_nonneg h0 (Real.log_natCast_nonneg _)
          · exact le_rfl
    _ ≤ ∑ v ∈ T, G v :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun v _ _ ↦ hNonneg29 v

theorem card_mul_primeZetaSum_le_sum_log_L (hm : m ≠ ⊥) [Finite (RayNormQuotient K M m)] (s : ℝ) (hs : 1 < s) :
    (Nat.card (RayNormQuotient K M m) : ℝ) * (trivialRayClassPrimes K M m).primeIdealZetaSum s ≤
      ∑ᶠ χ : RayNormQuotient K M m →* ℂˣ, Real.log ‖(rayCharacterToHecke hm χ).lSeries s‖ := by
  have := isCancelMul_rayNormQuotient K M m
  have : Finite (RayNormQuotient K M m →* ℂˣ) := finite_complex_characters
  let := Fintype.ofFinite (RayNormQuotient K M m →* ℂˣ)
  have hs' : 1 < (s : ℂ).re := by simpa using hs
  have hLogNZero : ∀ χ : RayNormQuotient K M m →* ℂˣ, Real.log ‖(rayCharacterToHecke hm χ).lSeries s‖ =
      (LSeries (fun n ↦ (rayCharacterToHecke hm χ).twistedMangoldt n / (Real.log n : ℂ)) s).re := by
    intro χ
    rw [HeckeCharacter.lSeries_eq_exp_log_series _ hs', Complex.norm_exp, Real.log_exp]
  have hAllCharacters : ∀ χ ∈ (Finset.univ : Finset (RayNormQuotient K M m →* ℂˣ)),
      LSeriesSummable (fun n ↦ (rayCharacterToHecke hm χ).twistedMangoldt n / (Real.log n : ℂ)) s :=
    fun χ _ ↦ twistedMangoldt_div_log_summable _ hs'
  rw [finsum_congr hLogNZero, finsum_eq_sum_of_fintype, ← Complex.re_sum, ← LSeries_sum hAllCharacters]
  have hsum := LSeriesSummable.sum hAllCharacters
  unfold LSeries
  rw [Complex.re_tsum hsum, ← (hasSum_primeIdealZeta_by_norm (trivialRayClassPrimes K M m) hs).tsum_eq,
    ← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun n ↦ ?_)
    ((hasSum_primeIdealZeta_by_norm (trivialRayClassPrimes K M m) hs).summable.mul_left _)
    (Complex.reCLM.summable hsum)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [LSeries.term_def, Real.zero_rpow (by linarith : -s ≠ 0)]
  · have hc : ((n : ℂ) ^ (s : ℂ)) = (((n : ℝ) ^ s : ℝ) : ℂ) := by
      rw [Complex.ofReal_cpow (Nat.cast_nonneg n)]
      norm_cast
    rw [LSeries.term_def, if_neg hn.ne', hc, Complex.div_ofReal_re, Finset.sum_apply,
      Real.rpow_neg (Nat.cast_nonneg _), ← mul_assoc, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (card_mul_split_count_le_char_sum hm n) (by positivity)

end ResidueRing

end RayNormReciprocity

end Deduction2
