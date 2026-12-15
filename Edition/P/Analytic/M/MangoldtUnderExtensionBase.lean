/- Reading edition
Expresses the von Mangoldt function of an extension field as a sum over base primes, using
that norms of upper primes are base norms raised to the inertia degree.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.F.FrobeniusPrimeSetsAndHeckeGRH
import P.Analytic.H.HeckeMangoldtAndCompletedZeta
import P.Analytic.P.PrimeIdealNormBounds

namespace Deduction2
namespace Chebotarev

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

private lemma sum_divisible_exponent_reindex (a f n : ℕ) (ha : 1 < a) (hf : 0 < f) (x : ℝ) :
    (∑ j ∈ Finset.Icc 1 n, if a ^ j = n ∧ f ∣ j then x else 0) =
      ∑ k ∈ Finset.Icc 1 n, if a ^ (f * k) = n then x else 0 := by
  symm
  refine Finset.sum_bij_ne_zero (fun k _ _ => f * k) ?_ ?_ ?_ ?_
  · intro k hk hNonzero
    have h1 : a ^ (f * k) = n := by
      by_contra h
      simp [h] at hNonzero
    simp only [Finset.mem_Icc] at hk ⊢
    constructor
    · exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hf.ne' (by omega))
    · rw [← h1]
      exact (Nat.lt_pow_self ha).le
  · intro leftIndex _ _ rightIndex _ _ h
    exact Nat.eq_of_mul_eq_mul_left hf h
  · intro j hj hNonzero
    have h1 : a ^ j = n ∧ f ∣ j := by
      by_contra h
      simp [h] at hNonzero
    obtain ⟨k, rfl⟩ := h1.2
    simp only [Finset.mem_Icc] at hj
    have hk : 0 < k := by
      rcases Nat.eq_zero_or_pos k with h | h
      · simp [h] at hj
      · exact h
    refine ⟨k, ?_, ?_, rfl⟩
    · simp only [Finset.mem_Icc]
      constructor
      · exact hk
      · calc k ≤ f * k := Nat.le_mul_of_pos_left k hf
          _ ≤ n := hj.2
    · simpa [h1.1] using hNonzero
  · intro k _ _
    simp [Nat.dvd_mul_right]

private lemma absNorm_eq_under_pow_inertiaDeg (w : HeightOneSpectrum (𝓞 L)) :
    Ideal.absNorm w.asIdeal = Ideal.absNorm (w.under (𝓞 K)).asIdeal ^
      (w.under (𝓞 K)).asIdeal.inertiaDegIn (𝓞 L) := by
  have : w.asIdeal.LiesOver (w.under (𝓞 K)).asIdeal := ⟨rfl⟩
  rw [Ideal.inertiaDegIn_eq_inertiaDeg _ w.asIdeal Gal(L/K), Ideal.absNorm_pow_inertiaDeg]

private lemma inertiaDeg_pos2 (v : HeightOneSpectrum (𝓞 K)) :
    0 < v.asIdeal.inertiaDegIn (𝓞 L) :=
  Nat.pos_of_ne_zero (Ideal.inertiaDegIn_ne_zero Gal(L/K))

private lemma one_lt_absNorm3 {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) :
    1 < Ideal.absNorm v.asIdeal := by
  have h0 : Ideal.absNorm v.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]
    exact v.ne_bot
  have h1 : Ideal.absNorm v.asIdeal ≠ 1 := by
    rw [Ne, Ideal.absNorm_eq_one_iff]
    exact v.isPrime.ne_top
  omega

open scoped Classical in
theorem numberFieldMangoldt_eq_base_finsum (n : ℕ) :
    ChebyshevBounds.numberFieldMangoldt L n = ∑ᶠ v : HeightOneSpectrum (𝓞 K), ∑ j ∈ Finset.Icc 1 n,
      if Ideal.absNorm v.asIdeal ^ j = n ∧ v.asIdeal.inertiaDegIn (𝓞 L) ∣ j then
        (((v.asIdeal.primesOver (𝓞 L)).ncard * v.asIdeal.inertiaDegIn (𝓞 L) : ℕ) : ℝ) *
          Real.log (Ideal.absNorm v.asIdeal) else 0 := by
  have hL := ChebyshevBounds.finite_primes_absNorm_le (K := L) n
  have hK := ChebyshevBounds.finite_primes_absNorm_le (K := K) n
  unfold ChebyshevBounds.numberFieldMangoldt
  rw [finsum_eq_sum_of_support_subset _ (s := hL.toFinset) ?hLSupport,
    finsum_eq_sum_of_support_subset _ (s := hK.toFinset) ?hKSupport]
  case hLSupport =>
    intro w hw
    rw [Function.mem_support] at hw
    obtain ⟨k, hk, hNonzero⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
    have h1 : Ideal.absNorm w.asIdeal ^ k = n := by
      by_contra h
      simp [h] at hNonzero
    simp only [Finset.mem_Icc] at hk
    simp only [Set.Finite.coe_toFinset, Set.mem_ofPred_eq]
    rw [← h1]
    exact Nat.le_self_pow (by omega) _
  case hKSupport =>
    intro v hvSupport
    rw [Function.mem_support] at hvSupport
    obtain ⟨j, hj, hNonzero⟩ := Finset.exists_ne_zero_of_sum_ne_zero hvSupport
    have h1 : Ideal.absNorm v.asIdeal ^ j = n := by
      by_contra h
      simp [h] at hNonzero
    simp only [Finset.mem_Icc] at hj
    simp only [Set.Finite.coe_toFinset, Set.mem_ofPred_eq]
    rw [← h1]
    exact Nat.le_self_pow (by omega) _
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun w => w.under (𝓞 K)) (t := hK.toFinset) ?maps]
  case maps =>
    intro w hw
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hw ⊢
    rw [absNorm_eq_under_pow_inertiaDeg (K := K) w] at hw
    exact le_trans (Nat.le_self_pow (inertiaDeg_pos2 _).ne' _) hw
  refine Finset.sum_congr rfl fun v _ => ?_
  have hForallOverV : ∀ w ∈ hL.toFinset.filter (fun w => w.under (𝓞 K) = v),
      (∑ k ∈ Finset.Icc 1 n, if Ideal.absNorm w.asIdeal ^ k = n then
        Real.log (Ideal.absNorm w.asIdeal) else 0) =
      ∑ k ∈ Finset.Icc 1 n, if Ideal.absNorm v.asIdeal ^ (v.asIdeal.inertiaDegIn (𝓞 L) * k) = n
        then (v.asIdeal.inertiaDegIn (𝓞 L) : ℝ) * Real.log (Ideal.absNorm v.asIdeal) else 0 := by
    intro w hw
    rw [Finset.mem_filter] at hw
    rw [absNorm_eq_under_pow_inertiaDeg (K := K) w, hw.2]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← pow_mul, Nat.cast_pow, Real.log_pow]
  rw [Finset.sum_congr rfl hForallOverV, Finset.sum_const, nsmul_eq_mul]
  rw [sum_divisible_exponent_reindex _ _ n (one_lt_absNorm3 v) (inertiaDeg_pos2 v)]
  have hForallNormPowers : ∀ k ∈ Finset.Icc 1 n,
      (if Ideal.absNorm v.asIdeal ^ (v.asIdeal.inertiaDegIn (𝓞 L) * k) = n then
        (((v.asIdeal.primesOver (𝓞 L)).ncard * v.asIdeal.inertiaDegIn (𝓞 L) : ℕ) : ℝ) *
          Real.log (Ideal.absNorm v.asIdeal) else 0) =
      ((v.asIdeal.primesOver (𝓞 L)).ncard : ℝ) *
        (if Ideal.absNorm v.asIdeal ^ (v.asIdeal.inertiaDegIn (𝓞 L) * k) = n then
          (v.asIdeal.inertiaDegIn (𝓞 L) : ℝ) * Real.log (Ideal.absNorm v.asIdeal) else 0) := by
    intro k _
    split_ifs <;> push_cast <;> ring
  have hG : (∑ k ∈ Finset.Icc 1 n,
      (if Ideal.absNorm v.asIdeal ^ (v.asIdeal.inertiaDegIn (𝓞 L) * k) = n then
        (((v.asIdeal.primesOver (𝓞 L)).ncard * v.asIdeal.inertiaDegIn (𝓞 L) : ℕ) : ℝ) *
          Real.log (Ideal.absNorm v.asIdeal) else 0)) =
      ((v.asIdeal.primesOver (𝓞 L)).ncard : ℝ) * ∑ k ∈ Finset.Icc 1 n,
        (if Ideal.absNorm v.asIdeal ^ (v.asIdeal.inertiaDegIn (𝓞 L) * k) = n then
          (v.asIdeal.inertiaDegIn (𝓞 L) : ℝ) * Real.log (Ideal.absNorm v.asIdeal) else 0) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl hForallNormPowers
  rw [hG]
  by_cases hc0 : (∑ k ∈ Finset.Icc 1 n,
      if Ideal.absNorm v.asIdeal ^ (v.asIdeal.inertiaDegIn (𝓞 L) * k) = n then
        (v.asIdeal.inertiaDegIn (𝓞 L) : ℝ) * Real.log (Ideal.absNorm v.asIdeal) else 0) = 0
  · rw [hc0, mul_zero, mul_zero]
  congr 1
  obtain ⟨k, hk, hNonzero⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc0
  have h1 : Ideal.absNorm v.asIdeal ^ (v.asIdeal.inertiaDegIn (𝓞 L) * k) = n := by
    by_contra h
    simp [h] at hNonzero
  simp only [Finset.mem_Icc] at hk
  have hle : ∀ w : HeightOneSpectrum (𝓞 L), w.under (𝓞 K) = v →
      Ideal.absNorm w.asIdeal ≤ n := by
    intro w hw
    rw [absNorm_eq_under_pow_inertiaDeg (K := K) w, hw, ← h1]
    exact Nat.pow_le_pow_right (one_lt_absNorm3 v).le (Nat.le_mul_of_pos_right _ (by omega))
  have hPrimesOverEqImage : v.asIdeal.primesOver (𝓞 L) = (fun w : HeightOneSpectrum (𝓞 L) => w.asIdeal) ''
      ↑(hL.toFinset.filter (fun w => w.under (𝓞 K) = v)) := by
    ext Q
    constructor
    · rintro ⟨hQ, hlo⟩
      have hNonzero : Q ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q
      let w : HeightOneSpectrum (𝓞 L) := ⟨Q, hQ, hNonzero⟩
      have hw : w.under (𝓞 K) = v :=
        HeightOneSpectrum.ext (hlo.over.symm : Q.under (𝓞 K) = v.asIdeal)
      exact ⟨w, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hL.mem_toFinset.mpr (hle w hw), hw⟩),
        rfl⟩
    · rintro ⟨w, hw, rfl⟩
      have hUnderEqV : w.under (𝓞 K) = v := (Finset.mem_filter.mp (Finset.mem_coe.mp hw)).2
      exact ⟨w.isPrime, ⟨(congrArg HeightOneSpectrum.asIdeal hUnderEqV).symm⟩⟩
  rw [hPrimesOverEqImage, Set.ncard_image_of_injective _ (fun a b h => HeightOneSpectrum.ext h),
    Set.ncard_coe_finset]

end

end Chebotarev
end Deduction2
