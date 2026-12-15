/- Reading edition
Proves primes not dividing the discriminant generate squarefree ideals, so integrality of
y^(k+1)/q forces integrality of y/q, which establishes radical integrality from
discriminant prime hypotheses.
-/

import P.ExplicitBounds.M.MinimalVectorDefinitions
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.NumberTheory.RamificationInertia.Unramified
import Mathlib.Algebra.AffineMonoid.Basic
import Mathlib.RingTheory.KrullDimension.PID

section

noncomputable section
namespace ArithBounds.FieldCounting

namespace RadicalIntegrality
open NumberField Polynomial UniqueFactorizationMonoid

variable {K : Type} [Field K] [NumberField K]

theorem squarefree_span_of_not_dvd_discr {q : ℕ} (hq : q.Prime) (hd : ¬ (q : ℤ) ∣ discr K) :
    Squarefree (Ideal.span {(q : 𝓞 K)}) := by
  classical
  have hqPrimeInt : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
  have hMapSpanQ : (Ideal.span {(q : ℤ)}).map (algebraMap ℤ (𝓞 K)) = Ideal.span {(q : 𝓞 K)} := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
  have h0 : Ideal.span {(q : 𝓞 K)} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact_mod_cast hq.ne_zero
  rw [squarefree_iff_nodup_normalizedFactors h0, Multiset.nodup_iff_count_le_one]
  intro P
  by_cases hP : P ∈ normalizedFactors (Ideal.span {(q : 𝓞 K)})
  · have hPp : P.IsPrime := Ideal.isPrime_of_prime (prime_of_normalized_factor P hP)
    have hle : Ideal.span {(q : 𝓞 K)} ≤ P := Ideal.le_of_dvd (dvd_of_mem_normalizedFactors hP)
    have hmem : ((q : ℤ) : 𝓞 K) ∈ P := by
      simpa using hle (Ideal.mem_span_singleton_self _)
    haveI : Algebra.IsUnramifiedAt ℤ P :=
      (NumberField.not_dvd_discr_iff_forall_mem K (𝓞 K) hqPrimeInt).mp hd P hPp hmem
    haveI : P.LiesOver (Ideal.span {(q : ℤ)}) :=
      (Ideal.liesOver_span_iff hPp.ne_top hqPrimeInt).mpr (by simpa using hmem)
    rw [← hMapSpanQ, ← Ideal.IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count
      (Ideal.span {(q : ℤ)}) P (hMapSpanQ ▸ h0), Ideal.ramificationIdx_eq_one P ℤ]
  · rw [Multiset.count_eq_zero.mpr hP]
    exact zero_le_one

theorem isIntegral_div_of_pow_div {q k : ℕ} (hq : q.Prime)
    (hd : ¬ (q : ℤ) ∣ discr K) {y : K}
    (h : IsIntegral ℤ (y ^ (k + 1) / q)) : IsIntegral ℤ (y / q) := by
  have hqNeZero : (q : K) ≠ 0 := by exact_mod_cast hq.ne_zero
  have hqIntegral : IsIntegral ℤ (q : K) := by simpa using (q : 𝓞 K).isIntegral_coe
  have hy : IsIntegral ℤ y := by
    refine IsIntegral.of_pow k.succ_pos ?_
    have e : y ^ (k + 1) = (q : K) * (y ^ (k + 1) / q) := by field_simp
    rw [e]
    exact hqIntegral.mul h
  let A : 𝓞 K := ⟨y, hy⟩
  let B : 𝓞 K := ⟨_, h⟩
  have hAB : A ^ (k + 1) = B * (q : 𝓞 K) := by
    apply RingOfIntegers.coe_injective
    simp only [map_pow, map_mul, map_natCast]
    change y ^ (k + 1) = y ^ (k + 1) / q * q
    field_simp
  have hmem : A ^ (k + 1) ∈ Ideal.span {(q : 𝓞 K)} := Ideal.mem_span_singleton'.mpr ⟨B, hAB.symm⟩
  have hSpanRadical := (squarefree_span_of_not_dvd_discr hq hd).isRadical (k + 1) (Ideal.span {A}) (by
    rw [Ideal.span_singleton_pow, Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
    exact hmem)
  rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton'] at hSpanRadical
  obtain ⟨C, hC⟩ := hSpanRadical
  have hC' : algebraMap (𝓞 K) K C * q = y := by
    have := congrArg (algebraMap (𝓞 K) K) hC
    rw [map_mul, map_natCast] at this
    exact this
  have e : y / q = algebraMap (𝓞 K) K C := by
    rw [div_eq_iff hqNeZero, ← hC']
  rw [e]
  exact C.isIntegral_coe

end RadicalIntegrality

open NumberField Polynomial RadicalIntegrality in
theorem radical_integral_of_discr_holds : radicalIntegralOfDiscr := by
  unfold radicalIntegralOfDiscr radicalIntegral
  intro K _ _ σ m x hm R q k hq hqm h
  have hd : ¬ (q : ℤ) ∣ discr K := fun hd => hqm (hm q hq hd)
  have he : aeval (σ x) R = σ (aeval x R) := by
    rw [aeval_def, aeval_def, hom_eval₂, RingHom.ext_rat (σ.comp (algebraMap ℚ K)) (algebraMap ℚ ℂ)]
  have hinj : Function.Injective σ.toIntAlgHom := σ.injective
  rw [he] at h ⊢
  have h₁ : σ (aeval x R) ^ (k + 1) / q = σ.toIntAlgHom (aeval x R ^ (k + 1) / q) := by simp
  rw [h₁, isIntegral_algHom_iff _ hinj] at h
  have h₂ : σ (aeval x R) / q = σ.toIntAlgHom (aeval x R / q) := by simp
  rw [h₂, isIntegral_algHom_iff _ hinj]
  exact isIntegral_div_of_pow_div hq hd h

end ArithBounds.FieldCounting
