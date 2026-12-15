/- Reading edition
Bounds ideal class representatives and discriminants using field degrees and discriminant
prime factors, and characterizes primes avoiding the discriminant through p-adic norms.
-/

import P.AdditionalResults.P.PadicEmbeddingSeparation

namespace Computable2.ArithmeticAuxiliaries

open NumberField IsDedekindDomain WithZero Module IntermediateField
open scoped nonZeroDivisors

local notation "rationalAlgebraicClosure" => AlgebraicClosure ℚ
local notation "intermediateNumberFields" => IntermediateField ℚ (AlgebraicClosure ℚ)

theorem exists_class_representative_norm_le {k : Type} [Field k] [NumberField k] (C : ClassGroup (𝓞 k)) {n b : ℕ} (hn : finrank ℚ k ≤ n)
    (hb : (discr k).natAbs ≤ b) :
    ∃ I : (Ideal (𝓞 k))⁰, ClassGroup.mk0 I = C ∧ Ideal.absNorm (I : Ideal (𝓞 k)) ≤ 2 ^ n * b := by
  obtain ⟨I, h1, h2⟩ := exists_ideal_in_class_of_norm_le C
  refine ⟨I, h1, ?_⟩
  have h3 : (4 / Real.pi) ^ InfinitePlace.nrComplexPlaces k ≤ 2 ^ n := by
    have h4 : 4 / Real.pi ≤ 2 := by
      rw [div_le_iff₀ Real.pi_pos]; linarith [Real.two_le_pi]
    have h5 := InfinitePlace.card_add_two_mul_card_eq_rank k
    exact (pow_le_pow_left₀ (by positivity) h4 _).trans
      (pow_le_pow_right₀ one_le_two (by omega))
  have h4 : ((finrank ℚ k).factorial : ℝ) / (finrank ℚ k : ℝ) ^ (finrank ℚ k) ≤ 1 :=
    div_le_one_of_le₀ (by exact_mod_cast Nat.factorial_le_pow _) (by positivity)
  have h5 : √|(discr k : ℝ)| ≤ b := by
    have hOneLeNorm3 : (1 : ℝ) ≤ |(discr k : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero k)
    have h7 : |(discr k : ℝ)| ≤ b := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs]; exact_mod_cast hb
    exact (Real.sqrt_le_left (by positivity)).2 (by nlinarith)
  have hOneLeNorm3 : (Ideal.absNorm (I : Ideal (𝓞 k)) : ℝ) ≤ 2 ^ n * (1 * b) := by
    refine h2.trans ?_
    gcongr
  exact_mod_cast (by simpa using hOneLeNorm3 : (Ideal.absNorm (I : Ideal (𝓞 k)) : ℝ) ≤ 2 ^ n * b)

theorem finrank_normalClosure_le_pow2 (k : Type) [Field k] [NumberField k] :
    finrank ℚ (normalClosure ℚ k rationalAlgebraicClosure) ≤ finrank ℚ k ^ finrank ℚ k := by
  classical
  have key : ∀ s : Finset (k →ₐ[ℚ] rationalAlgebraicClosure),
      finrank ℚ (⨆ f ∈ s, f.fieldRange : intermediateNumberFields) ≤ finrank ℚ k ^ s.card := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      rw [show (⨆ f ∈ (∅ : Finset (k →ₐ[ℚ] rationalAlgebraicClosure)), f.fieldRange : intermediateNumberFields) = ⊥ by simp]
      simp
    | insert f s hf ih =>
      rw [Finset.iSup_insert, Finset.card_insert_of_notMem hf, pow_succ']
      refine (finrank_sup_le _ _).trans (Nat.mul_le_mul (le_of_eq ?_) ih)
      exact (AlgEquiv.ofInjectiveField f).toLinearEquiv.finrank_eq.symm
  have := key Finset.univ
  rw [Finset.card_univ, AlgHom.card] at this
  rwa [show normalClosure ℚ k rationalAlgebraicClosure = ⨆ f ∈ (Finset.univ : Finset (k →ₐ[ℚ] rationalAlgebraicClosure)), f.fieldRange by
    simp [normalClosure_def]]

theorem discr_prime_part_le {k : Type} [Field k] [NumberField k] {n p : ℕ} [hp : Fact p.Prime]
    (hn : finrank ℚ k ≤ n) (hpn : p ≤ n) :
    p ^ (discr k).natAbs.factorization p ≤ (n ^ n * n) ^ (2 * (n ^ n) ^ 2) := by
  have : IsAlgClosure ℚ rationalAlgebraicClosure := ⟨inferInstance, AlgebraicClosure.isAlgebraic ℚ⟩
  have : IsGalois ℚ rationalAlgebraicClosure := IsAlgClosure.isGalois ℚ rationalAlgebraicClosure
  let _ : Algebra k rationalAlgebraicClosure := (IsAlgClosed.lift : k →ₐ[ℚ] rationalAlgebraicClosure).toRingHom.toAlgebra
  have : IsScalarTower ℚ k rationalAlgebraicClosure := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  let L := normalClosure ℚ k rationalAlgebraicClosure
  have : NumberField L := ⟨⟩
  have : Normal ℚ L := normalClosure.normal ℚ k rationalAlgebraicClosure
  have : IsGalois ℚ L := ⟨⟩
  have h0 : 0 < n := finrank_pos.trans_le hn
  have h1 : finrank ℚ L ≤ n ^ n := (finrank_normalClosure_le_pow2 k).trans
    ((Nat.pow_le_pow_left hn _).trans (Nat.pow_le_pow_right h0 hn))
  have h2 : 0 < finrank ℚ L * p := Nat.mul_pos finrank_pos hp.out.pos
  have h3 := one_le_pow_mul_norm_discr2 (p := p) (K := L) (R := (finrank ℚ L * p : ℕ)) (by exact_mod_cast h2)
    exists_separating_integer_galois2
  obtain ⟨c, hc⟩ := discr_dvd_discr k L
  have h4 : ‖(discr L : PadicAlgCl p)‖ ≤ ‖((discr k).natAbs : PadicAlgCl p)‖ := by
    rw [hc, Int.cast_mul, norm_mul, norm_natAbs]
    exact mul_le_of_le_one_right (norm_nonneg _) (IsUltrametricDist.norm_intCast_le_one _ _)
  have h5 := norm_natCast_mul_ordProj_eq_one2 (p := p) (Int.natAbs_ne_zero.2 (discr_ne_zero k))
  have hOneLeNorm3 : ((p ^ (discr k).natAbs.factorization p : ℕ) : ℝ) ≤
      ((finrank ℚ L * p : ℕ) : ℝ) ^ (2 * finrank ℚ L ^ 2) := by
    calc _ ≤ ((finrank ℚ L * p : ℕ) : ℝ) ^ (2 * finrank ℚ L ^ 2) *
          ‖((discr k).natAbs : PadicAlgCl p)‖ * (p ^ (discr k).natAbs.factorization p : ℕ) :=
          le_mul_of_one_le_left (by positivity) (h3.trans (by gcongr))
      _ = _ := by rw [mul_assoc, h5, mul_one]
  refine (Nat.cast_le (α := ℝ)).1 (hOneLeNorm3.trans ?_)
  norm_cast
  refine (Nat.pow_le_pow_left (Nat.mul_le_mul h1 hpn) _).trans
    (Nat.pow_le_pow_right (by positivity) (by gcongr))

theorem abs_discr_le_of_prime_factors_le {k : Type} [Field k] [NumberField k] {n : ℕ} (hn : finrank ℚ k ≤ n)
    (h1 : ∀ p ∈ (discr k).natAbs.primeFactors, p ≤ n) :
    (discr k).natAbs ≤ ((n ^ n * n) ^ (2 * (n ^ n) ^ 2)) ^ (n + 1) := by
  have h0 : 0 < n := finrank_pos.trans_le hn
  rw [← Nat.prod_factorization_pow_eq_self (Int.natAbs_ne_zero.2 (discr_ne_zero k)), Finsupp.prod,
    Nat.support_factorization]
  refine (Finset.prod_le_pow_card _ _ _ fun p hp => ?_).trans
    (Nat.pow_le_pow_right (by positivity) ?_)
  · have := Fact.mk (Nat.prime_of_mem_primeFactors hp)
    exact discr_prime_part_le hn (h1 p hp)
  · rw [← Finset.card_range (n + 1)]
    exact Finset.card_le_card fun p hp => Finset.mem_range.2 (Nat.lt_succ_of_le (h1 p hp))

theorem not_dvd_discr_of_unramified {k : Type} [Field k] [NumberField k] {p : ℕ} [Fact p.Prime] (hu : IsUnramifiedAt2 k p) :
    ¬ (p : ℤ) ∣ discr k := fun h => by
  have h2 := one_le_pow_mul_norm_discr2 le_rfl (exists_separating_integer_of_inertia hu)
  rw [one_pow, one_mul, ← norm_natAbs] at h2
  exact absurd (norm_nat_cast_lt_one_iff_dvd.2 (Int.natCast_dvd.1 h)) (not_lt.2 h2)

end Computable2.ArithmeticAuxiliaries

namespace Computable2

open NumberField Module

theorem exists_uniform_abs_discr_bound : ∃ Φ, IsGrowthFunction2 Φ ∧ ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), finrank ℚ K ≤ n →
    (∀ p : ℕ, p.Prime → n < p → ¬ (p : ℤ) ∣ discr K) → (discr K).natAbs ≤ Φ n := by
  obtain ⟨Φ, a, b⟩ := exists_growth_bound2 (Φ := fun n => ((n ^ n * n) ^ (2 * (n ^ n) ^ 2)) ^ (n + 1)) (by fun_prop)
  refine ⟨Φ, a, fun K _ _ n d h => (ArithmeticAuxiliaries.abs_discr_le_of_prime_factors_le d fun p m => ?_).trans (b n n le_rfl)⟩
  by_contra o
  exact h p (Nat.prime_of_mem_primeFactors m) (not_le.1 o)
    (Int.natCast_dvd.2 (Nat.dvd_of_mem_primeFactors m))

theorem isUnramifiedAt_iff_not_dvd_discr {K : Type} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime] :
    IsUnramifiedAt2 K p ↔ ¬ (p : ℤ) ∣ discr K := ⟨ArithmeticAuxiliaries.not_dvd_discr_of_unramified, ArithmeticAuxiliaries.inertiaFixesTorsion_of_not_dvd_discr⟩

theorem norm_mul_le_one_of_integral {Ω : Type} [NormedField Ω] [IsUltrametricDist Ω] {z : Ω} {m : ℕ}
    (h : IsIntegral ℤ (m * z)) : ‖(m : Ω)‖ * ‖z‖ ≤ 1 := by
  rw [← norm_mul]
  exact ArithmeticAuxiliaries.norm_le_one_of_integral h

end Computable2
