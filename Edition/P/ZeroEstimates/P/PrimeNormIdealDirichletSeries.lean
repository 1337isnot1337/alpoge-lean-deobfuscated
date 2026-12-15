/- Reading edition
Proves convergence for real part greater than one and groups the series over prime ideals
of prime absolute norm by their underlying rational primes.
-/

module

public import P.ZeroEstimates.F.FrobeniusSharesAndKernelPrimeSums
public import P.ZeroEstimates.I.IdealCountsAndDedekindZetaSeries

@[expose] public section

namespace ZeroEstimates

open Filter Ideal NumberField

variable (K : Type*) [Field K] [NumberField K]

noncomputable def primeNormTerm2 (P : Ideal (𝓞 K)) (w : ℂ) : ℂ :=
  if (absNorm P).Prime then (absNorm P : ℂ) ^ (-w) else 0

theorem summable_prime_ideal_norm_neg_rpow {s : ℝ} (hs : 1 < s) :
    Summable fun P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥} ↦ (absNorm P.1 : ℝ) ^ (-s) :=
  (summable_abs_norm_neg_rpow K hs).comp_injective
    (i := fun P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥} ↦
      (⟨P.1, P.2.2⟩ : {I : Ideal (𝓞 K) // I ≠ ⊥}))
    fun P Q h ↦ by
      simp only [Subtype.mk.injEq] at h
      exact Subtype.ext h

theorem summable_prime_norm_term {w : ℂ} (hw : 1 < w.re) :
    Summable fun P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥} ↦ primeNormTerm2 K P.1 w := by
  refine (summable_prime_ideal_norm_neg_rpow K hw).of_norm_bounded fun P ↦ ?_
  unfold primeNormTerm2
  split_ifs
  · rw [Complex.norm_natCast_cpow_of_pos (abs_norm_pos_of_ne_bot K ⟨P.1, P.2.2⟩), Complex.neg_re]
  · rw [norm_zero]
    exact Real.rpow_nonneg (Nat.cast_nonneg _) _

abbrev PrimeNormIdeal : Type _ :=
  {P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥} // (absNorm P.1).Prime}

noncomputable def normPrime (x : PrimeNormIdeal K) : Nat.Primes := ⟨absNorm x.1.1, x.2⟩

noncomputable def normPrimeFiberEquiv (p : Nat.Primes) :
    {x : PrimeNormIdeal K // normPrime K x = p} ≃
      {P : Ideal (𝓞 K) // P.IsPrime ∧ absNorm P = p} where
  toFun x := ⟨x.1.1.1, x.1.1.2.1, congrArg Subtype.val x.2⟩
  invFun P := ⟨⟨⟨P.1, P.2.1, ne_bot_of_absNorm_eq K P.2.2 p.2.ne_zero⟩, by rw [P.2.2]; exact p.2⟩,
    Subtype.ext P.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance finiteNormPrimeFiber (p : Nat.Primes) :
    Finite {x : PrimeNormIdeal K // normPrime K x = p} := by
  have : Finite {P : Ideal (𝓞 K) // P.IsPrime ∧ absNorm P = p} :=
    Finite.of_injective (fun P ↦ (⟨P.1, P.2.2⟩ : {I : Ideal (𝓞 K) // absNorm I = p}))
      fun P Q h ↦ Subtype.ext (by simpa using h)
  exact Finite.of_equiv _ (normPrimeFiberEquiv K p).symm

theorem tsum_prime_norm_term_eq_prime_sum {w : ℂ} (hw : 1 < w.re) :
    ∑' P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥}, primeNormTerm2 K P.1 w =
      ∑' p : Nat.Primes, (primesOfNormCount K p : ℂ) * (p : ℂ) ^ (-w) := by
  have h1 : ∑' P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥}, primeNormTerm2 K P.1 w =
      ∑' x : PrimeNormIdeal K, (absNorm x.1.1 : ℂ) ^ (-w) := by
    rw [← Subtype.val_injective.tsum_eq (f := fun P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥} ↦
      primeNormTerm2 K P.1 w) fun P hP ↦ ?_]
    · exact tsum_congr fun x ↦ by simp [primeNormTerm2, x.2]
    · by_contra h
      apply hP
      have hn : ¬ (absNorm P.1).Prime := fun hp ↦ h ⟨⟨P, hp⟩, rfl⟩
      simp [primeNormTerm2, hn]
  have hs : Summable fun x : PrimeNormIdeal K ↦ (absNorm x.1.1 : ℂ) ^ (-w) := by
    refine ((summable_prime_ideal_norm_neg_rpow K hw).comp_injective Subtype.val_injective).of_norm_bounded
      fun x ↦ ?_
    rw [Complex.norm_natCast_cpow_of_pos (abs_norm_pos_of_ne_bot K ⟨x.1.1, x.1.2.2⟩), Complex.neg_re]
    rfl
  have h2 := ((Equiv.sigmaFiberEquiv (normPrime K)).hasSum_iff.mpr hs.hasSum).sigma
    fun p ↦ (Summable.of_finite).hasSum
  rw [h1, ← h2.tsum_eq]
  refine tsum_congr fun p ↦ ?_
  have hc : ∀ y : {x : PrimeNormIdeal K // normPrime K x = p},
      (absNorm ((Equiv.sigmaFiberEquiv (normPrime K)) ⟨p, y⟩).1.1 : ℂ) ^ (-w) =
        (p : ℂ) ^ (-w) := fun y ↦ by
    have h3 : absNorm y.1.1.1 = (p : ℕ) := congrArg Subtype.val y.2
    show (absNorm y.1.1.1 : ℂ) ^ (-w) = _
    rw [h3]
  refine (tsum_congr hc).trans ?_
  rw [tsum_const, nsmul_eq_mul, Nat.card_congr (normPrimeFiberEquiv K p)]
  rfl

end ZeroEstimates
