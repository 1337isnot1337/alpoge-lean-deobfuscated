import P.Analytic.P.PrimitiveRootProductIdentities
import P.Analytic.R.RayNormIndexDefinitions

open Finset Deduction2.ZetaDivisibility.CoverStatement

namespace NearestRootOfUnity

variable {R Γ : Type*} [CommRing R] [LinearOrderedCommGroupWithZero Γ] (v : Valuation R Γ)

-- Project zeros · P.M42620 · lines 74–96 · adapted
-- Let `a j` be a nearest point to `x`. Every other `a i` is at least as far from `x` as from `a j`.
theorem nearest {ι : Type*} [DecidableEq ι] {s : Finset ι} (nonempty : s.Nonempty)
    (a : ι → R) (x : R) : ∃ j ∈ s,
      v (x - a j) * ∏ i ∈ s.erase j, v (a j - a i) ≤ ∏ i ∈ s, v (x - a i) := by
  obtain ⟨j, hj, closest⟩ := s.exists_min_image (fun i => v (x - a i)) nonempty
  refine ⟨j, hj, ?_⟩
  rw [← mul_prod_erase s _ hj]
  refine mul_le_mul_right (Finset.prod_le_prod fun i hi => ?_) _
  calc v (a j - a i) = v ((x - a i) - (x - a j)) := by congr 1; ring
    _ ≤ v (x - a i) := v.map_sub_le le_rfl (closest i (mem_of_mem_erase hi))

-- Project zeros · P.M42620 · lines 73–98 · adapted
-- The product of the distances from one root of unity to the others is `v n`.
theorem nearest_rootOfUnity [IsDomain R] {n : ℕ} (hn : 0 < n) {z : R} (hz : IsPrimitiveRoot z n)
    (x : R) : ∃ j < n, v (x - z ^ j) * v (n : R) ≤ v (x ^ n - 1) := by
  classical
  obtain ⟨linear, separation⟩ := LocalUnitReduction.prod_sub_pow_primitiveRoot_identities hn hz
  obtain ⟨j, hj, bound⟩ := nearest v (nonempty_range_iff.2 hn.ne') (fun i => z ^ i) x
  have unit : v z = 1 := by
    have power : v z ^ n = 1 := by rw [← map_pow, hz.pow_eq_one, map_one]
    rcases lt_trichotomy (v z) 1 with h | h | h
    · exact absurd power (pow_lt_one₀ zero_le h hn.ne').ne
    · exact h
    · exact absurd power (one_lt_pow₀ h hn.ne').ne'
  refine ⟨j, mem_range.1 hj, ?_⟩
  rw [← map_prod, ← map_prod, linear, separation j (mem_range.1 hj)] at bound
  simpa [unit] using bound

end NearestRootOfUnity

open NumberField IsDedekindDomain WithZero Deduction2.RayNormReciprocity.NormIndex in
-- Project zeros · P.M42620 · lines 15–58 and 60–98 · adapted
-- Translate the bound for the `p`-adic valuation into powers of `p`.
theorem NearestRootOfUnity.source {K : Type} [Field K] [NumberField K] {n : ℕ} (hn : 0 < n)
    {z : 𝓞 K} (hz : IsPrimitiveRoot z n) (p : Ideal (𝓞 K)) (hp : p.IsMaximal) (k : ℕ)
    (_ : primeMultiplicity K (Ideal.span {(n : 𝓞 K)}) p ≤ k)
    (x : 𝓞 K) (hx : x ^ n - 1 ∈ p ^ k) : ∃ j < n, x - z ^ j ∈
      p ^ (k - primeMultiplicity K (Ideal.span {(n : 𝓞 K)}) p) := by
  let P : HeightOneSpectrum (𝓞 K) :=
    ⟨p, hp.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hp (RingOfIntegers.not_isField K)⟩
  set m := primeMultiplicity K (Ideal.span {(n : 𝓞 K)}) p with hm
  have nonzero : (n : 𝓞 K) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have loss : exp (-(m : ℤ)) ≤ P.intValuation (n : 𝓞 K) := by
    rw [HeightOneSpectrum.exp_le_intValuation_iff_emultiplicity_le,
      UniqueFactorizationMonoid.emultiplicity_eq_count_normalizedFactors P.irreducible
        (by simpa using nonzero), normalize_eq]
    exact le_of_eq (by rw [hm]; unfold primeMultiplicity; congr!)
  obtain ⟨j, hj, bound⟩ := nearest_rootOfUnity P.intValuation hn hz x
  refine ⟨j, hj, (P.intValuation_le_pow_iff_mem _ _).1 ?_⟩
  have close := (mul_le_mul_right loss _).trans
    (bound.trans ((P.intValuation_le_pow_iff_mem _ k).2 hx))
  rcases le_total m k with le | le
  · rw [← le_div_iff₀ (by simp), ← exp_sub] at close
    exact close.trans (exp_le_exp.2 (by omega))
  · rw [Nat.sub_eq_zero_of_le le]
    simpa using P.intValuation_le_one _
