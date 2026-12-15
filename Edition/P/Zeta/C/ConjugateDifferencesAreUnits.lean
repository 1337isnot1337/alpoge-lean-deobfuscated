/- Reading edition
Shows that for distinct Galois conjugates of a separating integer, their reductions modulo
prime powers differ by a unit once the prime is sufficiently large.
-/

module
public import P.ZeroEstimates.Q.QuantitativeLimitData
public import P.ZeroEstimates.P.PrimePowerReductionAndNonvanishing

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ZetaTheory.GridApproximation.DigitLifting

open ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem conj_diff_isUnit_of_large_prime (ϖ : 𝓞 L) (hconj : ∀ τ τ' : L ≃ₐ[ℚ] L, τ ≠ τ' → τ • ϖ ≠ τ' • ϖ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ w : Setup2 L, ∀ P : Nat.Primes, P ∈ w.SubFamily → C ≤ ((P : ℕ) : ℝ) → ∀ n : ℕ,
      ∀ τ τ' : L ≃ₐ[ℚ] L, τ ≠ τ' → IsUnit (w.evalOrZero P n (τ • ϖ) - w.evalOrZero P n (τ' • ϖ)) := by
  classical
  refine ⟨1 + ∑ τ : L ≃ₐ[ℚ] L, ∑ τ' : L ≃ₐ[ℚ] L, ((Algebra.norm ℤ (τ • ϖ - τ' • ϖ)).natAbs : ℝ), ?_, ?_⟩
  · have h : 0 ≤ ∑ τ : L ≃ₐ[ℚ] L, ∑ τ' : L ≃ₐ[ℚ] L, ((Algebra.norm ℤ (τ • ϖ - τ' • ϖ)).natAbs : ℝ) := by
      positivity
    linarith
  intro w P hP hC n τ τ' hTauHyp
  rw [← map_sub]
  set x : 𝓞 L := τ • ϖ - τ' • ϖ with hx
  have hx0 : x ≠ 0 := sub_ne_zero.2 (hconj τ τ' hTauHyp)
  have hNormNeZero : Algebra.norm ℤ x ≠ 0 := Algebra.norm_ne_zero_iff.2 hx0
  have hAbsNormLtP : ((Algebra.norm ℤ x).natAbs : ℝ) < ((P : ℕ) : ℝ) := by
    have hTermLeSum := Finset.single_le_sum (f := fun τ'' : L ≃ₐ[ℚ] L => ((Algebra.norm ℤ (τ • ϖ - τ'' • ϖ)).natAbs : ℝ))
      (fun _ _ => by positivity) (Finset.mem_univ τ')
    have hout := Finset.single_le_sum
      (f := fun τ'' : L ≃ₐ[ℚ] L => ∑ tauPrime : L ≃ₐ[ℚ] L, ((Algebra.norm ℤ (τ'' • ϖ - tauPrime • ϖ)).natAbs : ℝ))
      (fun _ _ => by positivity) (Finset.mem_univ τ)
    have h1 : ((Algebra.norm ℤ x).natAbs : ℝ) ≤
        ∑ τ : L ≃ₐ[ℚ] L, ∑ τ' : L ≃ₐ[ℚ] L, ((Algebra.norm ℤ (τ • ϖ - τ' • ϖ)).natAbs : ℝ) := hTermLeSum.trans hout
    linarith
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · haveI : Subsingleton (ZMod ((P : ℕ) ^ 0)) := by rw [pow_zero]; infer_instance
    exact isUnit_of_subsingleton _
  · by_contra hUnit
    haveI : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
    have hdvd := Divisibility2.prime_dvd_val_of_not_isUnit P n _ hUnit
    have h1 : w.evalOrZero P 1 x = 0 := by
      rw [← w.castHom_gatherAt hP hn x, ← ZMod.natCast_zmod_val (w.evalOrZero P n x), map_natCast]
      exact (CharP.cast_eq_zero_iff (ZMod ((P : ℕ) ^ 1)) ((P : ℕ) ^ 1) _).2 (by rw [pow_one]; exact hdvd)
    have hd := w.prime_dvd_norm_of_gatherAt_eq_zero hP h1
    have hle : (P : ℕ) ≤ (Algebra.norm ℤ x).natAbs :=
      Nat.le_of_dvd (Int.natAbs_pos.2 hNormNeZero) (Int.natCast_dvd.1 hd)
    have hle' : ((P : ℕ) : ℝ) ≤ (Algebra.norm ℤ x).natAbs := by exact_mod_cast hle
    linarith

end ZetaTheory.GridApproximation.DigitLifting
