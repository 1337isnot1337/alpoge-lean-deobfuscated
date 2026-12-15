/- Reading edition
Encodes nonzero ideals injectively as natural numbers by sending prime ideals to distinct
primes, builds a multiplicative coefficient function, and identifies the Euler product of
logarithms with the Dedekind zeta function for Re w > 1.
-/

module

public import P.ZeroEstimates.I.IdealCountsAndDedekindZetaSeries
public import Mathlib.NumberTheory.EulerProduct.ExpLog
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas

@[expose] public section

namespace ZeroEstimates

open Filter Ideal NumberField UniqueFactorizationMonoid

variable (K : Type*) [Field K] [NumberField K]

theorem countable_ringOfIntegers : Countable (𝓞 K) :=
  (Module.Free.chooseBasis ℤ (𝓞 K)).equivFun.toEquiv.injective.countable

theorem countable_ideals : Countable (Ideal (𝓞 K)) := by
  have := countable_ringOfIntegers K
  refine Function.Surjective.countable
    (f := fun s : Finset (𝓞 K) ↦ Ideal.span (s : Set (𝓞 K))) fun I ↦ ?_
  obtain ⟨s, hs⟩ := (IsNoetherian.noetherian I : I.FG)
  exact ⟨s, hs⟩

noncomputable def idealCode : Ideal (𝓞 K) → ℕ :=
  (@exists_injective_nat _ (countable_ideals K)).choose

theorem idealCode_injective : Function.Injective (idealCode K) :=
  (@exists_injective_nat _ (countable_ideals K)).choose_spec

noncomputable def idealPrime (I : Ideal (𝓞 K)) : ℕ :=
  Nat.nth Nat.Prime (idealCode K I)

theorem idealPrime_injective : Function.Injective (idealPrime K) :=
  (Nat.nth_injective Nat.infinite_setOfPred_prime).comp (idealCode_injective K)

theorem idealPrime_prime (I : Ideal (𝓞 K)) : (idealPrime K I).Prime :=
  Nat.prime_nth_prime _

noncomputable def idealNat (I : Ideal (𝓞 K)) : ℕ :=
  ((normalizedFactors I).map (idealPrime K)).prod

omit [NumberField K] in
theorem ne_zero_of_ne_bot {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) : I ≠ 0 := by
  rwa [Ideal.zero_eq_bot]

theorem idealNat_mul {I J : Ideal (𝓞 K)} (hI : I ≠ ⊥) (hIndexJ : J ≠ ⊥) :
    idealNat K (I * J) = idealNat K I * idealNat K J := by
  simp [idealNat, normalizedFactors_mul (ne_zero_of_ne_bot K hI) (ne_zero_of_ne_bot K hIndexJ)]

theorem idealNat_prime {P : Ideal (𝓞 K)} (hP : P.IsPrime) (h0 : P ≠ ⊥) :
    idealNat K P = idealPrime K P := by
  simp [idealNat, normalizedFactors_irreducible (Ideal.prime_of_isPrime h0 hP).irreducible]

theorem idealNat_top : idealNat K ⊤ = 1 := by
  simp [idealNat, ← Ideal.one_eq_top, normalizedFactors_one]

theorem normalizedFactors_idealNat (I : Ideal (𝓞 K)) :
    normalizedFactors (idealNat K I) = (normalizedFactors I).map (idealPrime K) :=
  normalizedFactors_prod_of_prime fun p hp ↦ by
    obtain ⟨P, -, rfl⟩ := Multiset.mem_map.1 hp
    exact (idealPrime_prime K P).prime

theorem idealNat_injective : Function.Injective
    (fun I : {I : Ideal (𝓞 K) // I ≠ ⊥} ↦ idealNat K I.1) := by
  intro I J h
  have h1 := congrArg normalizedFactors h
  simp only [normalizedFactors_idealNat] at h1
  have h2 := Multiset.map_injective (idealPrime_injective K) h1
  refine Subtype.ext ?_
  rw [← associated_iff_eq.mp (prod_normalizedFactors (ne_zero_of_ne_bot K I.2)),
    ← associated_iff_eq.mp (prod_normalizedFactors (ne_zero_of_ne_bot K J.2)), h2]

open scoped Classical in
noncomputable def primeNormPow (w : ℂ) (p : ℕ) : ℂ :=
  if h : ∃ P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥}, idealPrime K P.1 = p then
    (absNorm h.choose.1 : ℂ) ^ (-w)
  else 0

theorem primeNormPow_idealPrime (w : ℂ) (P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥}) :
    primeNormPow K w (idealPrime K P.1) = (absNorm P.1 : ℂ) ^ (-w) := by
  have h : ∃ Q : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥}, idealPrime K Q.1 = idealPrime K P.1 :=
    ⟨P, rfl⟩
  rw [primeNormPow, dite_eq_left_of_eq_true (eq_true h), idealPrime_injective K h.choose_spec]

theorem exists_prime_of_primeNormPow_ne_zero {w : ℂ} {p : ℕ} (h : primeNormPow K w p ≠ 0) :
    ∃ P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥}, idealPrime K P.1 = p := by
  by_contra hn
  exact h (by rw [primeNormPow, dite_eq_right_of_eq_false (eq_false hn)])

noncomputable def normPowHom (w : ℂ) : ℕ →*₀ ℂ where
  toFun n := if n = 0 then 0 else n.factorization.prod fun p k ↦ primeNormPow K w p ^ k
  map_zero' := by simp
  map_one' := by simp
  map_mul' m n := by
    rcases eq_or_ne m 0 with rfl | hm
    · simp
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    simp only [mul_eq_zero, hm, hn, or_self, ↓reduceIte, Nat.factorization_mul hm hn]
    exact Finsupp.prod_add_index' (fun _ ↦ pow_zero _) fun _ _ _ ↦ pow_add _ _ _

theorem normPowHom_prime (w : ℂ) {p : ℕ} (hp : p.Prime) :
    normPowHom K w p = primeNormPow K w p := by
  simp [normPowHom, hp.ne_zero, hp.factorization]

noncomputable def truncated_witt_normalization (w : ℂ) : Ideal (𝓞 K) →* ℂ where
  toFun I := (absNorm I : ℂ) ^ (-w)
  map_one' := by simp
  map_mul' I J := by simp [map_mul, Complex.natCast_mul_natCast_cpow]

theorem normPowHom_idealNat (w : ℂ) {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) :
    normPowHom K w (idealNat K I) = (absNorm I : ℂ) ^ (-w) := by
  have h1 : (absNorm I : ℂ) ^ (-w) = truncated_witt_normalization K w I := rfl
  conv_rhs => rw [h1, ← associated_iff_eq.mp (prod_normalizedFactors (ne_zero_of_ne_bot K hI))]
  rw [idealNat, map_multiset_prod, map_multiset_prod, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun P hP ↦ ?_
  have hp := prime_of_normalized_factor P hP
  have h0 : P ≠ ⊥ := by
    rw [← Ideal.zero_eq_bot]
    exact hp.ne_zero
  simp only [Function.comp_apply]
  rw [normPowHom_prime K w (idealPrime_prime K P),
    primeNormPow_idealPrime K w ⟨P, Ideal.isPrime_of_prime hp, h0⟩]
  rfl

theorem exists_ideal_of_normPowHom_ne_zero (w : ℂ) (n : ℕ) (hn : normPowHom K w n ≠ 0) :
    ∃ I : {I : Ideal (𝓞 K) // I ≠ ⊥}, idealNat K I.1 = n := by
  induction n using Nat.recOnMul with
  | zero => exact absurd (map_zero _) hn
  | one => exact ⟨⟨⊤, top_ne_bot⟩, idealNat_top K⟩
  | prime p hp =>
    obtain ⟨P, hP⟩ := exists_prime_of_primeNormPow_ne_zero K (normPowHom_prime K w hp ▸ hn)
    exact ⟨⟨P.1, P.2.2⟩, (idealNat_prime K P.2.1 P.2.2).trans hP⟩
  | mul a b ha hb =>
    rw [map_mul, mul_ne_zero_iff] at hn
    obtain ⟨I, hI⟩ := ha hn.1
    obtain ⟨J, hIndexJ⟩ := hb hn.2
    refine ⟨⟨I.1 * J.1, fun h ↦ ?_⟩, ?_⟩
    · rcases Ideal.mul_eq_bot.mp h with h | h
      exacts [I.2 h, J.2 h]
    · rw [idealNat_mul K I.2 J.2, hI, hIndexJ]

theorem normPowHom_eq_zero_of_not_mem_range (w : ℂ) (n : ℕ)
    (hn : n ∉ Set.range fun I : {I : Ideal (𝓞 K) // I ≠ ⊥} ↦ idealNat K I.1) :
    normPowHom K w n = 0 := by
  by_contra h
  obtain ⟨I, hI⟩ := exists_ideal_of_normPowHom_ne_zero K w n h
  exact hn ⟨I, hI⟩

theorem summable_norm_normPowHom {w : ℂ} (hw : 1 < w.re) :
    Summable fun n ↦ ‖normPowHom K w n‖ := by
  rw [← (idealNat_injective K).summable_iff fun n hn ↦ by
    rw [normPowHom_eq_zero_of_not_mem_range K w n hn, norm_zero]]
  refine (summable_ideal_absNorm_neg_rpow K hw).congr fun I ↦ ?_
  simp only [Function.comp_apply, normPowHom_idealNat K w I.2]
  rw [Complex.norm_natCast_cpow_of_pos (fractional_ideal_abs_norm_pos K I), Complex.neg_re]

theorem tsum_normPowHom_eq (w : ℂ) :
    ∑' n, normPowHom K w n = ∑' I : {I : Ideal (𝓞 K) // I ≠ ⊥}, (absNorm I.1 : ℂ) ^ (-w) := by
  rw [← (idealNat_injective K).tsum_eq (f := fun n ↦ normPowHom K w n) fun n hn ↦ by
    by_contra h
    exact hn (normPowHom_eq_zero_of_not_mem_range K w n h)]
  exact tsum_congr fun I ↦ normPowHom_idealNat K w I.2

theorem tsum_log_primes_eq (w : ℂ) :
    ∑' p : Nat.Primes, -Complex.log (1 - normPowHom K w p) =
      ∑' P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥},
        -Complex.log (1 - (absNorm P.1 : ℂ) ^ (-w)) := by
  have hg : Function.Injective fun P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥} ↦
      (⟨idealPrime K P.1, idealPrime_prime K P.1⟩ : Nat.Primes) := fun P Q h ↦
    Subtype.ext (idealPrime_injective K (congrArg Subtype.val h))
  refine Eq.trans (hg.tsum_eq (f := fun p : Nat.Primes ↦ -Complex.log (1 - normPowHom K w p))
    fun p hp ↦ ?_).symm ?_
  rotate_left
  · refine tsum_congr fun P ↦ ?_
    simp only
    rw [normPowHom_prime K w (idealPrime_prime K P.1), primeNormPow_idealPrime]
  · have h1 : primeNormPow K w p ≠ 0 := by
      intro h
      apply hp
      simp only
      rw [normPowHom_prime K w p.2, h, sub_zero, Complex.log_one, neg_zero]
    obtain ⟨P, hP⟩ := exists_prime_of_primeNormPow_ne_zero K h1
    exact ⟨P, Subtype.ext hP⟩

theorem exp_tsum_log_eq_dedekindZeta {w : ℂ} (hw : 1 < w.re) :
    Complex.exp (∑' P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥},
      -Complex.log (1 - (absNorm P.1 : ℂ) ^ (-w))) = dedekindZeta K w := by
  rw [← tsum_log_primes_eq K w,
    EulerProduct.exp_tsum_primes_log_eq_tsum (summable_norm_normPowHom K hw), tsum_normPowHom_eq K w,
    dedekindZeta_eq_tsum_ideals K hw]

end ZeroEstimates
