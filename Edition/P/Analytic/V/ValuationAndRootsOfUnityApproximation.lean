/- Reading edition
P.M42620 · If xⁿ ≡ 1 modulo 𝔭ᵏ, how close is x to a root of unity?

Let z be a primitive n-th root of unity in 𝓞 K. Write v(y) for the exponent of 𝔭 in the
ideal (y), and m = v(n). Lines 18–58 of the source translate y ∈ 𝔭ᵃ into a ≤ v(y) for y ≠ 0
and show that v is additive on products. If xⁿ = 1 exactly, x is a power of z (lines 65–68).

Otherwise use xⁿ − 1 = ∏ (x − zⁱ) from P.M43638, and choose j with v(x − zʲ) largest
(lines 73–76). For i ≠ j both x − zⁱ and x − zʲ are divisible by 𝔭 to the power v(x − zⁱ).
Hence so is their difference zʲ − zⁱ, and v(x − zⁱ) ≤ v(zʲ − zⁱ) (lines 86–96).

Now multiply over i ≠ j. P.M43638 also gives ∏ (zʲ − zⁱ) = n · (zʲ)^(n−1), and z is a unit. So all
the other factors together contain 𝔭 at most m times (line 97). This is where the loss
v(n) comes from. Since k ≤ v(xⁿ − 1) ≤ v(x − zʲ) + m, we have x ≡ zʲ modulo 𝔭^max(k−m,0) (line 98).

If 𝔭 does not divide n, nothing is lost. For x = 7 and n = 2 we have 7² − 1 = 48, divisible
by 2⁴, and the nearer root −1 gives 7 + 1 = 2³. P.M74590 uses the result to bound the number
of solutions of xⁿ = 1 modulo 𝔭ᵏ.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.F.FrobeniusPrimeSetsAndHeckeGRH
import P.Analytic.R.RayNormIndexDefinitions
import P.Analytic.P.PrimitiveRootProductIdentities

namespace Deduction2.ZetaDivisibility.CoverStatement.LocalUnitReduction

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable {K : Type} [Field K] [NumberField K]

private lemma ne_bot_of_isMaximal {p : Ideal (𝓞 K)} (hp : p.IsMaximal) : p ≠ ⊥ :=
  Ring.ne_bot_of_isMaximal_of_not_isField hp (RingOfIntegers.not_isField K)

private lemma mem_pow_iff_le_valuation {p : Ideal (𝓞 K)} (hp : p.IsMaximal) {y : 𝓞 K} (hy : y ≠ 0)
    (a : ℕ) : y ∈ p ^ a ↔ a ≤ RayNormReciprocity.NormIndex.primeMultiplicity K (Ideal.span {y}) p := by
  have hpr : Prime p := Ideal.prime_of_isPrime (ne_bot_of_isMaximal hp) hp.isPrime
  have hI : Ideal.span {y} ≠ 0 := by
    rw [Ideal.zero_eq_bot, Ne, Ideal.span_singleton_eq_bot]; exact hy
  rw [← Ideal.span_singleton_le_iff_mem, ← Ideal.dvd_iff_le, pow_dvd_iff_le_emultiplicity,
    UniqueFactorizationMonoid.emultiplicity_eq_count_normalizedFactors hpr.irreducible hI,
    normalize_eq, Nat.cast_le]
  unfold RayNormReciprocity.NormIndex.primeMultiplicity
  convert Iff.rfl

private lemma valuation_span_mul {p : Ideal (𝓞 K)} {y y' : 𝓞 K} (hy : y ≠ 0) (hy' : y' ≠ 0) :
    RayNormReciprocity.NormIndex.primeMultiplicity K (Ideal.span {y * y'}) p =
      RayNormReciprocity.NormIndex.primeMultiplicity K (Ideal.span {y}) p + RayNormReciprocity.NormIndex.primeMultiplicity K (Ideal.span {y'}) p := by
  have h1 : Ideal.span {y} ≠ 0 := by
    rw [Ideal.zero_eq_bot, Ne, Ideal.span_singleton_eq_bot]; exact hy
  have h2 : Ideal.span {y'} ≠ 0 := by
    rw [Ideal.zero_eq_bot, Ne, Ideal.span_singleton_eq_bot]; exact hy'
  unfold RayNormReciprocity.NormIndex.primeMultiplicity
  rw [← Ideal.span_singleton_mul_span_singleton,
    UniqueFactorizationMonoid.normalizedFactors_mul h1 h2, Multiset.count_add]

private lemma valuation_span_prod_le {p : Ideal (𝓞 K)} {ι : Type} [DecidableEq ι] (s : Finset ι)
    (f g : ι → 𝓞 K) (hf : ∀ i ∈ s, f i ≠ 0) (hg : ∀ i ∈ s, g i ≠ 0)
    (h : ∀ i ∈ s, RayNormReciprocity.NormIndex.primeMultiplicity K (Ideal.span {f i}) p ≤
      RayNormReciprocity.NormIndex.primeMultiplicity K (Ideal.span {g i}) p) :
    RayNormReciprocity.NormIndex.primeMultiplicity K (Ideal.span {∏ i ∈ s, f i}) p ≤
      RayNormReciprocity.NormIndex.primeMultiplicity K (Ideal.span {∏ i ∈ s, g i}) p := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hf' : ∀ i ∈ s, f i ≠ 0 := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hg' : ∀ i ∈ s, g i ≠ 0 := fun i hi => hg i (Finset.mem_insert_of_mem hi)
    have h' : ∀ i ∈ s, RayNormReciprocity.NormIndex.primeMultiplicity K (Ideal.span {f i}) p ≤
        RayNormReciprocity.NormIndex.primeMultiplicity K (Ideal.span {g i}) p := fun i hi => h i (Finset.mem_insert_of_mem hi)
    rw [valuation_span_mul (hf a (Finset.mem_insert_self a s)) (Finset.prod_ne_zero_iff.mpr hf'),
      valuation_span_mul (hg a (Finset.mem_insert_self a s)) (Finset.prod_ne_zero_iff.mpr hg')]
    have := ih hf' hg' h'
    have := h a (Finset.mem_insert_self a s)
    omega

theorem exists_root_of_unity_near {n : ℕ} (hn : 0 < n) {z : 𝓞 K} (hz : IsPrimitiveRoot z n)
    (p : Ideal (𝓞 K)) (hp : p.IsMaximal) (k : ℕ)
    (hk : RayNormReciprocity.NormIndex.primeMultiplicity K (Ideal.span {(n : 𝓞 K)}) p ≤ k) (x : 𝓞 K) (hx : x ^ n - 1 ∈ p ^ k) :
    ∃ j < n, x - z ^ j ∈ p ^ (k - RayNormReciprocity.NormIndex.primeMultiplicity K (Ideal.span {(n : 𝓞 K)}) p) := by
  classical
  by_cases h0 : x ^ n - 1 = 0
  · have : NeZero n := ⟨hn.ne'⟩
    obtain ⟨j, hj, hzPowEq⟩ := hz.eq_pow_of_pow_eq_one (sub_eq_zero.mp h0)
    exact ⟨j, hj, by rw [hzPowEq, sub_self]; exact Ideal.zero_mem _⟩
  have hSubNe : ∀ i, x - z ^ i ≠ 0 := by
    intro i hi
    apply h0
    rw [sub_eq_zero.mp hi, ← pow_mul, mul_comm, pow_mul, hz.pow_eq_one, one_pow, sub_self]
  obtain ⟨hP1, hP2⟩ := Deduction2.ZetaDivisibility.CoverStatement.LocalUnitReduction.prod_sub_pow_primitiveRoot_identities hn hz
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image (Finset.range n)
    (fun i => RayNormReciprocity.NormIndex.primeMultiplicity K (Ideal.span {x - z ^ i}) p) (Finset.nonempty_range_iff.mpr hn.ne')
  have hjn : j < n := Finset.mem_range.mp hj
  refine ⟨j, hjn, ?_⟩
  rw [mem_pow_iff_le_valuation hp (hSubNe j)]
  have hxRoot := (mem_pow_iff_le_valuation hp h0 k).mp hx
  rw [← hP1 x, ← Finset.mul_prod_erase _ _ hj,
    valuation_span_mul (hSubNe j) (Finset.prod_ne_zero_iff.mpr fun i _ => hSubNe i)] at hxRoot
  have hdiff : ∀ i ∈ (Finset.range n).erase j, z ^ j - z ^ i ≠ 0 := by
    intro i hi h
    have hi' := Finset.mem_erase.mp hi
    exact hi'.1 (hz.pow_inj (Finset.mem_range.mp hi'.2) hjn (sub_eq_zero.mp h).symm)
  have hle := valuation_span_prod_le (p := p) ((Finset.range n).erase j) (fun i => x - z ^ i)
    (fun i => z ^ j - z ^ i) (fun i _ => hSubNe i) hdiff (by
      intro i hi
      have hi' := Finset.mem_erase.mp hi
      set m := RayNormReciprocity.NormIndex.primeMultiplicity K (Ideal.span {x - z ^ i}) p
      have h1 : x - z ^ i ∈ p ^ m := (mem_pow_iff_le_valuation hp (hSubNe i) m).mpr le_rfl
      have h2 : x - z ^ j ∈ p ^ m := (mem_pow_iff_le_valuation hp (hSubNe j) m).mpr (hmax i hi'.2)
      have h3 : z ^ j - z ^ i ∈ p ^ m := by
        have := Ideal.sub_mem _ h1 h2
        rwa [sub_sub_sub_cancel_left] at this
      exact (mem_pow_iff_le_valuation hp (hdiff i hi) m).mp h3)
  rw [hP2 j hjn, Ideal.span_singleton_mul_right_unit ((hz.isUnit hn.ne').pow _)] at hle
  omega

end

end Deduction2.ZetaDivisibility.CoverStatement.LocalUnitReduction
