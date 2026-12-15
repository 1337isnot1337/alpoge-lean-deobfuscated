import RationalAbc.LocalEstimate.NormalizedComparison
import RationalAbc.SelectionExceptions

/-!
# Exceptional primes from the reduction error and node differences

Project 11, P.M70770:31–105, specialized to (−s,1). Discard primes
with error above η, and prime divisors of each nonzero difference
−s−Nᵥ. The homogeneous coordinates (χ,β) = (−s,1) give row coefficients
(β,χ) = (1,−s). Since β is a unit, the budget retains 2T of slack.

The arithmetic sum bound and the squared-distance estimate off the
nodes are inputs from P.M69642:110–117 and P.M55885:73–88.
-/

noncomputable section
open scoped NNReal Real
namespace RationalAbcReading.LocalGeometry.PrimeCosts.Congruence
open Preliminary Preliminary.Selection

variable {A : ArithmeticData} {n k H : ℕ}

/-- P.M70770:94–101. Equality of two reduced labels forces their
difference, of absolute value at most 2H, to vanish over ℤ. -/
theorem nodes_injective (N : Fin k → ℤ) (inj : Function.Injective N)
    (bound : ∀ v, |N v| ≤ H) (P : Nat.Primes) (large : 2 * H < (P : ℕ)) :
    Function.Injective fun v => (N v : ZMod (P : ℕ)) := by
  intro v w e
  have hdvd := (ZMod.intCast_eq_intCast_iff_dvd_sub (N v) (N w) P).1 e
  obtain ⟨a₁, a₂⟩ := abs_le.1 (bound v)
  obtain ⟨b₁, b₂⟩ := abs_le.1 (bound w)
  exact inj (Int.eq_of_sub_eq_zero
    (Int.eq_zero_of_abs_lt_dvd hdvd (abs_lt.2 ⟨by omega, by omega⟩))).symm

/-- The cost of reducing the translated family comes from two independent
estimates. The nonnegative error τ controls squared distance away from
the nodes, and its prime-logarithm sum controls how often τ exceeds η. -/
theorem good_of_errors (S : SizeWitness A n) (ρ : ℕ) (d : ℝ)
    (N : Fin k → ℤ) (inj : Function.Injective N) (bound : ∀ v, |N v| ≤ H)
    (s : ℕ) (off : ∀ v, -(s : ℤ) ≠ N v)
    (τ distance : Nat.Primes → ℝ) (nonneg : ∀ P, 0 ≤ τ P)
    (mass : ∀ t : Finset Nat.Primes, ∑ P ∈ t, τ P * Real.log (P : ℕ) ≤
      2 * ((k : ℝ) * ρ) * nodeBudget S k ρ H d)
    (comparison : ∀ P ∈ S.primes, Function.Injective (fun v => (N v : ZMod (P : ℕ))) →
      (∀ v, ((-(s : ℤ) - N v : ℤ) : ZMod (P : ℕ)) ≠ 0) →
      distance P ^ 2 ≤ 4 * ((k : ℝ) * ρ) * τ P) :
    ∀ T : ℝ, 2 * H < S.minPrime → Real.log ((max s 1 : ℕ) : ℝ) + Real.log (H + 1) ≤ T →
      S.exceptAtMost (4 * ((k : ℝ) * ρ) * nodeBudget S k ρ H d / S.η + 2 * ((k : ℝ) + 1) * T)
        fun P => Function.Injective (fun v => (N v : ZMod (P : ℕ))) ∧
          distance P ≤ √(4 * ((k : ℝ) * ρ) * S.η) := by
  intro T hH hT
  have hs : (1 : ℝ) ≤ ((max s 1 : ℕ) : ℝ) := by exact_mod_cast le_max_right s 1
  have zero : 0 ≤ T := (add_nonneg (Real.log_nonneg hs)
    (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) H]))).trans hT
  have product : ((max s 1 : ℕ) : ℝ) * (H + 1) ≤ Real.exp T := by
    simpa only [Real.exp_add, Real.exp_log (by linarith : 0 < ((max s 1 : ℕ) : ℝ)),
      Real.exp_log (by positivity : (0 : ℝ) < H + 1)] using Real.exp_le_exp.mpr hT
  have size (v : Fin k) : (|-(s : ℤ) - N v| : ℝ) ≤ Real.exp T := by
    have b : |((N v : ℤ) : ℝ)| ≤ H := by exact_mod_cast bound v
    have sm : (s : ℝ) ≤ ((max s 1 : ℕ) : ℝ) := by exact_mod_cast le_max_left s 1
    push_cast
    refine (abs_sub _ _).trans ?_
    rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
    nlinarith [Nat.cast_nonneg (α := ℝ) H]
  have excluded := exception_family S (Finset.univ : Finset (Fin k)) (2 * T)
    (fun v P => ¬ ((P : ℕ) : ℤ) ∣ (-(s : ℤ) - N v) ∧
      IsUnit ((-(s : ℤ) - N v : ℤ) : ZMod ((P : ℕ) ^ n)))
    (fun v _ => exception_divisor S _ T (sub_ne_zero.2 (off v)) (by rw [Int.cast_sub, Int.cast_neg]; exact size v))
  rw [Finset.card_univ, Fintype.card_fin] at excluded
  have large := exception_large S τ _ S.η nonneg S.eta_pos mass
  refine exception_mono S _ _ _ _ (exception_and S _ _ _ _ large excluded) ?_ ?_
  · rw [show 2 * (2 * ((k : ℝ) * ρ) * nodeBudget S k ρ H d) =
        4 * ((k : ℝ) * ρ) * nodeBudget S k ρ H d by ring]
    linarith only [zero]
  · rintro P hp ⟨small, away⟩
    have inject := nodes_injective N inj bound P (hH.trans_le (S.prime_bounds P hp).1)
    have clear (v : Fin k) : ((-(s : ℤ) - N v : ℤ) : ZMod (P : ℕ)) ≠ 0 := fun e =>
      (away v (Finset.mem_univ _)).1 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 e)
    exact ⟨inject, Real.le_sqrt_of_sq_le ((comparison P hp inject clear).trans
      (mul_le_mul_of_nonneg_left small (by positivity)))⟩

end RationalAbcReading.LocalGeometry.PrimeCosts.Congruence
