import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.RingTheory.Trace.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Valuation.ValuationSubring

open Finset Module

namespace PowerTraces

variable {F L Γ : Type*} [Field F] [Field L] [LinearOrderedCommGroupWithZero Γ]

/-- Newton's recursion. It expresses `k * e k` by earlier coefficients and power sums. -/
def Newton (N : ℕ) (e t : ℕ → F) : Prop :=
  e 0 = 1 ∧ ∀ k, 0 < k → k ≤ N →
    (k : F) * e k = (-1) ^ (k + 1) * ∑ a ∈ antidiagonal k with a.1 < k, (-1) ^ a.1 * e a.1 * t a.2

-- Project 02 · P.M31009 · lines 55–68 · adapted
-- Only the integers 1, …, N have to be units.
theorem coefficients_small (w : Valuation F Γ) {N : ℕ} {e t : ℕ → F} (newton : Newton N e t)
    (units : ∀ k : ℕ, 0 < k → k ≤ N → w k = 1) (small : ∀ k, 0 < k → k ≤ N → w (t k) < 1) :
    ∀ k, 0 < k → k ≤ N → w (e k) < 1 := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk hN
    have sign (j : ℕ) : w ((-1) ^ j) = 1 := by simp
    have bound : w ((k : F) * e k) < 1 := by
      rw [newton.2 k hk hN, map_mul, sign, one_mul]
      refine w.map_sum_lt one_ne_zero fun a ha => ?_
      obtain ⟨sum, lt⟩ := mem_filter.1 ha
      have sum := mem_antidiagonal.1 sum
      have earlier : w (e a.1) ≤ 1 := by
        rcases Nat.eq_zero_or_pos a.1 with zero | pos
        · simp [zero, newton.1]
        · exact (ih a.1 lt pos (by omega)).le
      rw [map_mul, map_mul, sign, one_mul]
      exact (mul_le_of_le_one_left' earlier).trans_lt (small a.2 (by omega) (by omega))
    rwa [map_mul, units k hk hN, one_mul] at bound

-- Project 02 · P.M31009 · lines 90–99 · adapted
-- A value at least 1 would make the leading term strictly larger than every other term.
theorem root_small (v : Valuation L Γ) {N : ℕ} {e : ℕ → L} {y : L}
    (equation : y ^ N = -∑ j ∈ range N, (-1) ^ (j + 1) * e (j + 1) * y ^ (N - (j + 1)))
    (small : ∀ k, 0 < k → k ≤ N → v (e k) < 1) : v y < 1 := by
  by_contra! large
  have power : v (y ^ N) < v (y ^ N) := by
    conv_lhs => rw [equation, Valuation.map_neg]
    have positive : v (y ^ N) ≠ 0 := by
      rw [map_pow]; exact pow_ne_zero _ (zero_lt_one.trans_le large).ne'
    refine v.map_sum_lt positive fun j hj => ?_
    have hj := mem_range.1 hj
    have lower : v (y ^ (N - (j + 1))) ≤ v (y ^ N) := by
      rw [map_pow, map_pow]; exact pow_le_pow_right₀ large (by omega)
    have coefficient := small (j + 1) (by omega) (by omega)
    calc v ((-1) ^ (j + 1) * e (j + 1) * y ^ (N - (j + 1)))
        = v (e (j + 1)) * v (y ^ (N - (j + 1))) := by simp
      _ ≤ v (e (j + 1)) * v (y ^ N) := mul_le_mul_right lower _
      _ < v (y ^ N) := mul_lt_of_lt_one_left (zero_lt_iff.2 positive) coefficient
  exact power.false

variable [Algebra F L] [FiniteDimensional F L] [CharZero F]

-- Project 02 · P.M31009 · lines 24–54 and 69–89 · adapted
-- The coefficients of the characteristic polynomial satisfy Newton's recursion.
theorem exists_coefficients (y : L) : ∃ e : ℕ → F,
    Newton (finrank F L) e (fun k => Algebra.trace F L (y ^ k)) ∧
    y ^ finrank F L = -∑ j ∈ range (finrank F L),
      (-1) ^ (j + 1) * algebraMap F L (e (j + 1)) * y ^ (finrank F L - (j + 1)) := by
  classical
  let Ω := AlgebraicClosure F
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap F Ω).injective
  let z : (L →ₐ[F] Ω) → Ω := fun σ => σ y
  let E (k : ℕ) : Ω := MvPolynomial.aeval z (MvPolynomial.esymm (L →ₐ[F] Ω) F k)
  have traces (k : ℕ) : MvPolynomial.aeval z (MvPolynomial.psum (L →ₐ[F] Ω) F k) =
      algebraMap F Ω (Algebra.trace F L (y ^ k)) := by
    rw [trace_eq_sum_embeddings (E := Ω)]
    simp [MvPolynomial.psum, z]
  have recursion (k : ℕ) : (k : Ω) * E k = (-1) ^ (k + 1) * ∑ a ∈ antidiagonal k with a.1 < k,
      (-1) ^ a.1 * E a.1 * algebraMap F Ω (Algebra.trace F L (y ^ a.2)) := by
    simpa [E, traces] using congrArg (MvPolynomial.aeval z)
      (MvPolynomial.mul_esymm_eq_sum (L →ₐ[F] Ω) F k)
  -- Dividing the recursion by `k` keeps each coefficient in `F`.
  have descend (k : ℕ) : ∃ e : F, algebraMap F Ω e = E k := by
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · exact ⟨1, by simp [E]⟩
      choose! e he using ih
      refine ⟨(k : F)⁻¹ * ((-1) ^ (k + 1) * ∑ a ∈ antidiagonal k with a.1 < k,
        (-1) ^ a.1 * e a.1 * Algebra.trace F L (y ^ a.2)), ?_⟩
      have hk' : (k : Ω) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
      rw [map_mul, map_inv₀, map_natCast, inv_mul_eq_iff_eq_mul₀ hk', recursion]
      simp only [map_mul, map_pow, map_neg, map_one, map_sum]
      congr 1
      exact sum_congr rfl fun a ha => by rw [he a.1 (mem_filter.1 ha).2]
  choose e he using descend
  have zero : e 0 = 1 := (algebraMap F Ω).injective (by simp [he, E])
  refine ⟨e, ⟨zero, fun k _ _ => (algebraMap F Ω).injective ?_⟩, ?_⟩
  · simp [he, recursion]
  obtain σ : L →ₐ[F] Ω := IsAlgClosed.lift
  have card : Multiset.card ((univ : Finset (L →ₐ[F] Ω)).val.map z) = finrank F L := by
    simp [AlgHom.card]
  have vieta := congrArg (Polynomial.eval (σ y))
    (Multiset.prod_X_sub_X_eq_sum_esymm ((univ : Finset (L →ₐ[F] Ω)).val.map z))
  rw [Polynomial.eval_multiset_prod, Multiset.prod_eq_zero (Multiset.mem_map.2
    ⟨Polynomial.X - Polynomial.C (σ y), Multiset.mem_map.2
      ⟨σ y, Multiset.mem_map.2 ⟨σ, mem_univ _, rfl⟩, rfl⟩, by simp⟩), card,
    Polynomial.eval_finsetSum, sum_range_succ'] at vieta
  have roots (k : ℕ) : E k = ((univ : Finset (L →ₐ[F] Ω)).val.map z).esymm k :=
    MvPolynomial.aeval_esymm_eq_multiset_esymm _ _ _ z
  apply σ.injective
  simp only [map_neg, map_sum, map_mul, map_pow, map_one]
  rw [eq_neg_iff_add_eq_zero, add_comm]
  simpa [mul_assoc, he, roots] using vieta.symm

-- Project 02 · P.M31009 · lines 20–99 · adapted
-- Powers up to the degree suffice, and `v y ≤ 1` is not assumed.
theorem small_of_traces (v : Valuation L Γ) (y : L)
    (units : ∀ k : ℕ, 0 < k → k ≤ finrank F L → v (k : L) = 1)
    (small : ∀ k, 0 < k → k ≤ finrank F L →
      v (algebraMap F L (Algebra.trace F L (y ^ k))) < 1) : v y < 1 := by
  obtain ⟨e, newton, equation⟩ := exists_coefficients (F := F) y
  refine root_small v (e := fun k => algebraMap F L (e k)) equation ?_
  exact coefficients_small (v.comap (algebraMap F L)) newton (by simpa using units) small

end PowerTraces

-- Project 02 · P.M31009 · lines 20–22 · adapted
-- If every rational number is integral, then every positive integer is a unit.
theorem PowerTraces.source {F L : Type*} [Field F] [Field L] [Algebra F L]
    (V : ValuationSubring L) [FiniteDimensional F L] [CharZero F]
    (rationals : ∀ q : ℚ, (q : L) ∈ V) {y : L} (_ : y ∈ V)
    (small : ∀ k, 0 < k → V.valuation (algebraMap F L (Algebra.trace F L (y ^ k))) < 1) :
    V.valuation y < 1 := by
  refine small_of_traces V.valuation y (fun k hk _ => ?_) fun k hk _ => small k hk
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap F L).injective
  have nonzero : V.valuation (k : L) ≠ 0 := by simpa using hk.ne'
  have upper := (V.valuation_le_one_iff _).2 (rationals k)
  have inverse := (V.valuation_le_one_iff _).2 (rationals (k : ℚ)⁻¹)
  rw [Rat.cast_inv, map_inv₀, inv_le_one₀ (zero_lt_iff.2 (by simpa using nonzero))] at inverse
  simpa using le_antisymm upper inverse
