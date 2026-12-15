/- Reading edition
Shows that for real s > 1 the prime ideal zeta sum is monotone in the set of primes and
subadditive under unions of prime sets.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.P.PrimeIdealZetaSummability

namespace Deduction2

namespace RayNormReciprocity

namespace ResidueRing

open NumberField NumberField.InfinitePlace Filter Topology

variable {K : Type*} [Field K] [NumberField K]

theorem primeIdealZetaSum_mono {S T : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))} (h : S ⊆ T) {s : ℝ} (hs : 1 < s) :
    S.primeIdealZetaSum s ≤ T.primeIdealZetaSum s := by
  have hf := Deduction2.RayNormReciprocity.ResidueRing.summable_prime_abs_norm_neg_rpow K hs
  have h0 : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K),
      0 ≤ (Ideal.absNorm v.asIdeal : ℝ) ^ (-s) := fun v => Real.rpow_nonneg (Nat.cast_nonneg _) _
  simp only [NumberField.Set.primeIdealZetaSum]
  rw [tsum_subtype S (fun v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) => (Ideal.absNorm v.asIdeal : ℝ) ^ (-s)), tsum_subtype T (fun v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) => (Ideal.absNorm v.asIdeal : ℝ) ^ (-s))]
  refine Summable.tsum_le_tsum (fun v => ?_) (hf.indicator S) (hf.indicator T)
  exact Set.indicator_le_indicator_of_subset h h0 v

theorem primeIdealZetaSum_union_le (S T : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) {s : ℝ} (hs : 1 < s) :
    (S ∪ T).primeIdealZetaSum s ≤ S.primeIdealZetaSum s + T.primeIdealZetaSum s := by
  have hf := Deduction2.RayNormReciprocity.ResidueRing.summable_prime_abs_norm_neg_rpow K hs
  have h0 : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K),
      0 ≤ (Ideal.absNorm v.asIdeal : ℝ) ^ (-s) := fun v => Real.rpow_nonneg (Nat.cast_nonneg _) _
  simp only [NumberField.Set.primeIdealZetaSum]
  rw [tsum_subtype (S ∪ T) (fun v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) => (Ideal.absNorm v.asIdeal : ℝ) ^ (-s)), tsum_subtype S (fun v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) => (Ideal.absNorm v.asIdeal : ℝ) ^ (-s)),
    tsum_subtype T (fun v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) => (Ideal.absNorm v.asIdeal : ℝ) ^ (-s)),
    ← Summable.tsum_add (hf.indicator S) (hf.indicator T)]
  refine Summable.tsum_le_tsum (fun v => ?_) (hf.indicator (S ∪ T))
    ((hf.indicator S).add (hf.indicator T))
  have hV := h0 v
  by_cases hS : v ∈ S <;> by_cases hT : v ∈ T <;>
    simp [Set.indicator_apply, hS, hT, hV]

end ResidueRing

end RayNormReciprocity

end Deduction2
