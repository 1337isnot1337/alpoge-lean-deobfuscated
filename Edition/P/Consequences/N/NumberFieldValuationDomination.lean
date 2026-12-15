/- Reading edition
Establishes height invariance under number field embeddings and controls the primes
supporting valuations downstairs using a finite set of primes upstairs.
-/

module
public import P.Consequences.S.SumProductProofArchitecture
public import P.Consequences.P.PrimeContractionAndValuationScaling
public import P.Consequences.L.LogHeightUnderFieldExtension

@[expose] public section

noncomputable section
namespace ArithmeticResults.SumProduct2
open Finset Real NumberField IsDedekindDomain Module
open scoped Classical

theorem exists_factor_of_surjective : HeightAndValuationDescent := by
  intro K K' _ _ _ _ φ S
  let _ : Algebra K' K := φ.toAlgebra
  have hφ : ∀ x, φ x = algebraMap K' K x := fun _ => rfl
  obtain ⟨u, e, f, he, hf, hUnder, hnorm, hsurj, hsum⟩ := HeightAndValuationDescent.PrimeContraction.exists_prime_contraction_data K' K
  have hFinrankMul : (finrank ℚ K : ℝ) = finrank K' K * finrank ℚ K' := by
    rw [← Module.finrank_mul_finrank ℚ K' K]; push_cast; ring
  have hd' : (0 : ℝ) < finrank ℚ K' := by exact_mod_cast Module.finrank_pos
  have hd : (0 : ℝ) < finrank K' K := by exact_mod_cast Module.finrank_pos
  have hLogNormNonneg : ∀ {L : Type} [Field L] [NumberField L] (p : HeightOneSpectrum (𝓞 L)), 0 ≤ logNorm2 p :=
    fun p => Real.log_natCast_nonneg _
  refine ⟨fun x => ?_, S.image u, ?_, fun x => ?_, fun x hx hS p hp => ?_⟩
  · simp only [affineHeight2, hφ, HeightAndValuationDescent.HeightExtension.log_height_one_algebra_map, hFinrankMul]
    field_simp
  · have h1 : ∑ p ∈ S.image u, logNorm2 p ≤ ∑ q ∈ S, logNorm2 q := by
      refine (Finset.sum_image_le_of_nonneg fun p _ => hLogNormNonneg p).trans (Finset.sum_le_sum fun q _ => ?_)
      rw [hnorm q]
      have : (1 : ℝ) ≤ f q := by exact_mod_cast hf q
      nlinarith [hLogNormNonneg (u q)]
    have h0 : 0 ≤ ∑ p ∈ S.image u, logNorm2 p := Finset.sum_nonneg fun p _ => hLogNormNonneg p
    rw [div_le_iff₀ hd']
    have : (1 : ℝ) ≤ finrank ℚ K' := by exact_mod_cast Module.finrank_pos
    nlinarith
  · set g : HeightOneSpectrum (𝓞 K') → ℝ := fun p => (max 0 (valuationOrder2 p x) : ℝ) * logNorm2 p with hg
    have hg0 : ∀ p, 0 ≤ g p := fun p => mul_nonneg (le_max_left _ _) (hLogNormNonneg p)
    have hTermEq : ∀ q ∈ S, (max 0 (valuationOrder2 q (φ x)) : ℝ) * logNorm2 q = (e q * f q : ℕ) * g (u q) := by
      intro q _
      rw [hφ, hUnder, hnorm]
      have hm : max 0 ((e q : ℝ) * valuationOrder2 (u q) x) = e q * max 0 (valuationOrder2 (u q) x : ℝ) := by
        rw [mul_max_of_nonneg _ _ (Nat.cast_nonneg _), mul_zero]
      simp only [hg, Int.cast_mul, Int.cast_natCast, hm, Nat.cast_mul]
      ring
    have hSumLe : ∑ q ∈ S, (max 0 (valuationOrder2 q (φ x)) : ℝ) * logNorm2 q ≤
        finrank K' K * ∑ p ∈ S.image u, g p := by
      rw [Finset.sum_congr rfl hTermEq,
        ← Finset.sum_fiberwise_of_maps_to (g := u) (t := S.image u) (fun q hq => Finset.mem_image_of_mem u hq),
        Finset.mul_sum]
      refine Finset.sum_le_sum fun p _ => ?_
      have hFilterEq : ∀ q ∈ S.filter (fun q => u q = p), ((e q * f q : ℕ) : ℝ) * g (u q) = (e q * f q : ℕ) * g p := by
        intro q hq; rw [(Finset.mem_filter.1 hq).2]
      rw [Finset.sum_congr rfl hFilterEq, ← Finset.sum_mul]
      refine mul_le_mul_of_nonneg_right ?_ (hg0 p)
      exact_mod_cast hsum p _ fun q hq => (Finset.mem_filter.1 hq).2
    rw [hFinrankMul, div_le_div_iff₀ (by positivity) hd']
    calc (∑ q ∈ S, (max 0 (valuationOrder2 q (φ x)) : ℝ) * logNorm2 q) * finrank ℚ K'
        ≤ (finrank K' K * ∑ p ∈ S.image u, g p) * finrank ℚ K' :=
          mul_le_mul_of_nonneg_right hSumLe hd'.le
      _ = (∑ p ∈ S.image u, g p) * (finrank K' K * finrank ℚ K') := by ring
  · obtain ⟨q, rfl⟩ := hsurj p
    have hq : q ∉ S := fun h => hp (Finset.mem_image_of_mem u h)
    have := hS q hq
    rw [hφ, hUnder] at this
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h (by exact_mod_cast (he q).ne')
    · exact h

end ArithmeticResults.SumProduct2
