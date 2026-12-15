/- Reading edition
Establishes unramified prime ideal splitting in rings of algebraic integers, constructs
approximate idempotent sequences separating primes over a rational prime, and
characterizes prime valuations and residue field cardinalities.
-/

module
public import P.ZeroEstimates.R.RegularRepresentationIdempotents
public import P.ZeroEstimates.P.PrimeIdealApproxIdempotentExistence

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace ZeroEstimates.Field
open AuxiliaryTheory

variable {L : Type} [Field L] [NumberField L] {P : Nat.Primes}

theorem prime_natPrime_cast_int (P : Nat.Primes) : Prime ((P : ℕ) : ℤ) :=
  Nat.prime_iff_prime_int.mp P.2

instance instIsMaximalSpanPrimeInt (P : Nat.Primes) : (Ideal.span {((P : ℕ) : ℤ)}).IsMaximal :=
  PrincipalIdealRing.isMaximal_of_irreducible (prime_natPrime_cast_int P).irreducible

theorem liesOver_span_prime_iff_mem (𝔔 : Ideal (𝓞 L)) [𝔔.IsPrime] :
    𝔔.LiesOver (Ideal.span {((P : ℕ) : ℤ)}) ↔ ((P : ℕ) : 𝓞 L) ∈ 𝔔 := by
  rw [Ideal.liesOver_span_iff ‹𝔔.IsPrime›.ne_top (prime_natPrime_cast_int P)]
  simp

theorem ramificationIdx_eq_one_of_unramified (hP : Good L P) (𝔔 : Ideal (𝓞 L)) [𝔔.IsPrime]
    (h : ((P : ℕ) : 𝓞 L) ∈ 𝔔) : 𝔔.ramificationIdx ℤ = 1 := by
  haveI : Algebra.IsUnramifiedAt ℤ 𝔔 :=
    (NumberField.not_dvd_discr_iff_forall_mem L (𝓞 L) (prime_natPrime_cast_int P)).mp hP 𝔔 inferInstance
      (by simpa using h)
  exact Ideal.ramificationIdx_eq_one 𝔔 ℤ

theorem span_prime_eq_prod_primesOver (hP : Good L P) :
    Ideal.span {((P : ℕ) : 𝓞 L)} = ∏ 𝔔 ∈ (Ideal.span {((P : ℕ) : ℤ)}).primesOver (𝓞 L), 𝔔 := by
  have hNonzero : Ideal.span {((P : ℕ) : ℤ)} ≠ 0 := by
    simpa [Ideal.zero_eq_bot] using (prime_natPrime_cast_int P).ne_zero
  have hMapSpan3 := Ideal.map_algebraMap_eq_finsetProd_pow (R := 𝓞 L) hNonzero
  rw [Ideal.map_span, Set.image_singleton, map_natCast] at hMapSpan3
  rw [hMapSpan3]
  refine Finset.prod_congr rfl fun 𝔔 hPrime16 => ?_
  have hQPrimesOver : 𝔔 ∈ (Ideal.span {((P : ℕ) : ℤ)}).primesOver (𝓞 L) := by simpa using hPrime16
  haveI := hQPrimesOver.1
  haveI := hQPrimesOver.2
  rw [ramificationIdx_eq_one_of_unramified hP 𝔔 ((liesOver_span_prime_iff_mem 𝔔).mp hQPrimesOver.2), pow_one]

theorem isMaximal_of_prime_mem (𝔔 : Ideal (𝓞 L)) [hPrime16 : 𝔔.IsPrime] (h : ((P : ℕ) : 𝓞 L) ∈ 𝔔) : 𝔔.IsMaximal :=
  hPrime16.isMaximal fun hb => Nat.cast_ne_zero.mpr P.2.ne_zero (Ideal.mem_bot.mp (hb ▸ h))

theorem prime_not_mem_sq_of_unramified2 (hP : Good L P) (𝔓 : Ideal (𝓞 L)) [𝔓.IsPrime] (hPMem2 : ((P : ℕ) : 𝓞 L) ∈ 𝔓) :
    ((P : ℕ) : 𝓞 L) ∉ 𝔓 ^ 2 := by
  intro h2
  haveI : 𝔓.LiesOver (Ideal.span {((P : ℕ) : ℤ)}) := (liesOver_span_prime_iff_mem 𝔓).mpr hPMem2
  have hNonzero : Ideal.span {((P : ℕ) : ℤ)} ≠ ⊥ := by simpa using (prime_natPrime_cast_int P).ne_zero
  have he := Ideal.ramificationIdx'_eq_ramificationIdx (p := Ideal.span {((P : ℕ) : ℤ)}) (q := 𝔓) hNonzero
  rw [ramificationIdx_eq_one_of_unramified hP 𝔓 hPMem2] at he
  have hMapSpan3 : (Ideal.span {((P : ℕ) : ℤ)}).map (algebraMap ℤ (𝓞 L)) = Ideal.span {((P : ℕ) : 𝓞 L)} := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
  have hle : (Ideal.span {((P : ℕ) : ℤ)}).map (algebraMap ℤ (𝓞 L)) ≤ 𝔓 := by
    rw [hMapSpan3, Ideal.span_le, Set.singleton_subset_iff]
    exact hPMem2
  have hMappedSpanLePrimeSq : (Ideal.span {((P : ℕ) : ℤ)}).map (algebraMap ℤ (𝓞 L)) ≤ 𝔓 ^ 2 := by
    rw [hMapSpan3, Ideal.span_le, Set.singleton_subset_iff]
    exact h2
  exact (Ideal.ramificationIdx'_ne_one_iff hle).mpr hMappedSpanLePrimeSq he

theorem mem_span_prime_pow_of_mem_primes_pow (hP : Good L P) (N : ℕ) (a : 𝓞 L)
    (ha : ∀ 𝔔 : Ideal (𝓞 L), 𝔔.IsPrime → ((P : ℕ) : 𝓞 L) ∈ 𝔔 → a ∈ 𝔔 ^ N) :
    a ∈ Ideal.span {((P : ℕ) : 𝓞 L) ^ N} := by
  classical
  rw [← Ideal.span_singleton_pow, span_prime_eq_prod_primesOver hP, ← Finset.prod_pow,
    Ideal.prod_eq_iInf_of_pairwise_isCoprime]
  · simp only [Submodule.mem_iInf]
    intro 𝔔 hPrime16
    have hQPrimesOver : 𝔔 ∈ (Ideal.span {((P : ℕ) : ℤ)}).primesOver (𝓞 L) := by simpa using hPrime16
    haveI := hQPrimesOver.1
    exact ha 𝔔 hQPrimesOver.1 ((liesOver_span_prime_iff_mem 𝔔).mp hQPrimesOver.2)
  · intro 𝔔 hPrime16 primeQ hQPrimesOver hNonzero
    have h1 : 𝔔 ∈ (Ideal.span {((P : ℕ) : ℤ)}).primesOver (𝓞 L) := by simpa using hPrime16
    have h2 : primeQ ∈ (Ideal.span {((P : ℕ) : ℤ)}).primesOver (𝓞 L) := by simpa using hQPrimesOver
    haveI := h1.1
    haveI := h2.1
    haveI := isMaximal_of_prime_mem 𝔔 ((liesOver_span_prime_iff_mem 𝔔).mp h1.2)
    haveI := isMaximal_of_prime_mem primeQ ((liesOver_span_prime_iff_mem primeQ).mp h2.2)
    exact (Ideal.isCoprime_of_isMaximal hNonzero).pow

theorem exists_approxIdempotentSeq_of_prime (hP : Good L P) (𝔓 : Ideal (𝓞 L)) [𝔓.IsPrime] (hPMem2 : ((P : ℕ) : 𝓞 L) ∈ 𝔓) :
    ∃ ε : ℕ → 𝓞 L, IsApproxIdempotentSeq P ε ∧ (∀ N : ℕ, ε N - 1 ∈ 𝔓 ^ N) ∧
      ∀ (N : ℕ) (𝔔 : Ideal (𝓞 L)), 𝔔.IsPrime → ((P : ℕ) : 𝓞 L) ∈ 𝔔 → 𝔔 ≠ 𝔓 → ε N ∈ 𝔔 ^ N := by
  choose ε hkAux4 hε0 using fun N => exists_approx_idempotent_at_prime (L := L) P.2 𝔓 hPMem2 N
  refine ⟨ε, fun N => ⟨?_, ?_⟩, hkAux4, hε0⟩
  · refine mem_span_prime_pow_of_mem_primes_pow hP N _ fun 𝔔 hPrime16 hPMemQ => ?_
    rcases eq_or_ne 𝔔 𝔓 with rfl | hNonzero
    · rw [show ε N * ε N - ε N = (ε N - 1) * ε N by ring]
      exact Ideal.mul_mem_right _ _ (hkAux4 N)
    · rw [show ε N * ε N - ε N = ε N * (ε N - 1) by ring]
      exact Ideal.mul_mem_right _ _ (hε0 N 𝔔 hPrime16 hPMemQ hNonzero)
  · refine mem_span_prime_pow_of_mem_primes_pow hP N _ fun 𝔔 hPrime16 hPMemQ => ?_
    rcases eq_or_ne 𝔔 𝔓 with rfl | hNonzero
    · rw [show ε (N + 1) - ε N = (ε (N + 1) - 1) - (ε N - 1) by ring]
      exact Ideal.sub_mem _ (Ideal.pow_le_pow_right (Nat.le_succ N) (hkAux4 (N + 1))) (hkAux4 N)
    · exact Ideal.sub_mem _ (Ideal.pow_le_pow_right (Nat.le_succ N) (hε0 (N + 1) 𝔔 hPrime16 hPMemQ hNonzero))
        (hε0 N 𝔔 hPrime16 hPMemQ hNonzero)

theorem exists_valuation_prime_eq_one (hP : Good L P) (𝔓 : Ideal (𝓞 L)) [𝔓.IsPrime] (hPMem2 : ((P : ℕ) : 𝓞 L) ∈ 𝔓) :
    ∃ val : 𝓞 L → ℕ, (∀ a : 𝓞 L, a ≠ 0 → ∀ n : ℕ, a ∈ 𝔓 ^ n ↔ n ≤ val a) ∧ val ((P : ℕ) : 𝓞 L) = 1 := by
  classical
  have hex : ∀ a : 𝓞 L, a ≠ 0 → ∃ n, a ∉ 𝔓 ^ (n + 1) := by
    intro a ha
    by_contra imported_bound_spec
    push_neg at imported_bound_spec
    apply ha
    have hmem : a ∈ ⨅ i : ℕ, 𝔓 ^ i := by
      rw [Submodule.mem_iInf]
      intro i
      cases i with
      | zero => simp
      | succ n => exact imported_bound_spec n
    have hbot := Ideal.iInf_pow_eq_bot_of_isDomain (I := 𝔓) ‹𝔓.IsPrime›.ne_top
    exact Ideal.mem_bot.mp (hbot ▸ hmem)
  have key : ∀ (a : 𝓞 L) (ha : a ≠ 0) (n : ℕ), a ∈ 𝔓 ^ n ↔ n ≤ Nat.find (hex a ha) := by
    intro a ha n
    constructor
    · intro hn
      by_contra hlt
      push_neg at hlt
      exact Nat.find_spec (hex a ha) (Ideal.pow_le_pow_right (Nat.succ_le_of_lt hlt) hn)
    · intro hn
      cases n with
      | zero => simp
      | succ m => exact not_not.mp (Nat.find_min (hex a ha) (show m < Nat.find (hex a ha) by omega))
  have hP0 : ((P : ℕ) : 𝓞 L) ≠ 0 := Nat.cast_ne_zero.mpr P.2.ne_zero
  refine ⟨fun a => if ha : a ≠ 0 then Nat.find (hex a ha) else 0, fun a ha n => ?_, ?_⟩
  · dsimp only
    rw [dif_pos ha]
    exact key a ha n
  · dsimp only
    rw [dif_pos hP0]
    have h1 := (key _ hP0 1).mp (by simpa using hPMem2)
    have h2 := mt (key _ hP0 2).mpr (prime_not_mem_sq_of_unramified2 hP 𝔓 hPMem2)
    omega

theorem residueDegree_pos_and_card_quotient (𝔓 : Ideal (𝓞 L)) [𝔓.IsPrime] (hPMem2 : ((P : ℕ) : 𝓞 L) ∈ 𝔓) :
    0 < residueDegree2 L P 𝔓 ∧ Nat.card (𝓞 L ⧸ 𝔓) = (P : ℕ) ^ residueDegree2 L P 𝔓 := by
  haveI : 𝔓.LiesOver (Ideal.span {((P : ℕ) : ℤ)}) := (liesOver_span_prime_iff_mem 𝔓).mpr hPMem2
  have hN := Ideal.natAbs_pow_inertiaDeg ((P : ℕ) : ℤ) 𝔓
  rw [Int.natAbs_natCast] at hN
  have hf : residueDegree2 L P 𝔓 = 𝔓.inertiaDeg ℤ := by
    unfold residueDegree2
    rw [← hN, Nat.log_pow P.2.one_lt]
  have hcard : Nat.card (𝓞 L ⧸ 𝔓) = Ideal.absNorm 𝔓 := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
  refine ⟨?_, ?_⟩
  · rw [hf]
    exact Ideal.inertiaDeg_pos 𝔓 ℤ
  · rw [hcard, hf, hN]

end ZeroEstimates.Field
