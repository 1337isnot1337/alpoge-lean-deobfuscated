import RationalAbc.LocalEstimate.InterpolationReduction
import RationalAbc.LocalEstimate.CutReduction

/-!
# Summing the reduction cost over the active levels

Project 11, P.M58553:70–86,98–114 and P.M70770:57–79. For a family
of k translates, each node has degree d and radius ρ. The total
radius is R = kρ. At level R−j one uses sections of order j+1.

The degree estimate of P.M40518:88–94 is an input here, specialized
to the k equal degrees. At each level assume a bound on the directed
relative value of the two filtration steps. For the distance estimate
it suffices to sum these upper bounds over all active levels.
The resulting bound does not assert the norm identity of P.M35098:61.
-/

noncomputable section
open scoped Real
namespace RationalAbcReading.LocalGeometry.PrimeCosts.Congruence
open Preliminary Preliminary.Selection Preliminary.Exchange.ProjectiveInterpolation
open LinearSystems LinearSystems.ValuedLattice

variable {A : ArithmeticData} {n k ρ H : ℕ} {d : ℝ}

/-- The degree and local penalties of each section space. We only use
orders 1 through 2R. The bound at C = 90 is enough. -/
structure SectionCosts (k ρ H : ℕ) (d : ℝ) where
  penalty : ℕ → Nat.Primes → ℝ
  degree : ℕ → ℝ
  nonneg : ∀ e P, 0 ≤ penalty e P
  nonpos : ∀ e, degree e ≤ 0
  bound : ∀ j < 2 * (k * ρ), ∀ F : Finset Nat.Primes,
    -(k * d) + ∑ P ∈ F, penalty (j + 1) P * Real.log (P : ℕ) -
      90 * ((k : ℝ) * ρ) ^ 2 * Real.log (2 * H * ((k : ℝ) * ρ)) ≤ degree (j + 1)

namespace SectionCosts
variable (D : SectionCosts k ρ H d)

def total (P : Nat.Primes) : ℝ :=
  ∑ j ∈ Finset.range (2 * (k * ρ)), D.penalty (j + 1) P

theorem total_nonneg (P : Nat.Primes) : 0 ≤ D.total P :=
  Finset.sum_nonneg fun j _ => D.nonneg (j + 1) P

theorem weighted (S : SizeWitness A n) (cost : 90 ≤ S.c₀) (F : Finset Nat.Primes) :
    ∑ P ∈ F, D.total P * Real.log (P : ℕ) ≤
      2 * ((k : ℝ) * ρ) * nodeBudget S k ρ H d := by
  have log : 0 ≤ Real.log (2 * H * ((k : ℝ) * ρ)) := by
    exact_mod_cast Real.log_natCast_nonneg (2 * H * (k * ρ))
  have increase : 90 * ((k : ℝ) * ρ) ^ 2 * Real.log (2 * H * ((k : ℝ) * ρ)) ≤
      S.c₀ * ((k : ℝ) * ρ) ^ 2 * Real.log (2 * H * ((k : ℝ) * ρ)) := by gcongr
  simp only [total, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine (Finset.sum_le_card_nsmul _ _ (nodeBudget S k ρ H d) ?_).trans_eq ?_
  · intro j hj
    unfold nodeBudget
    linarith only [D.bound j (Finset.mem_range.mp hj) F, D.nonpos (j + 1), increase]
  · rw [Finset.card_range, nsmul_eq_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_two]

/-- At an off-node prime, assume the output distance equals the distance
between the given filtrations. The cut inequality is the input
from P.M35098:70–87 combined with P.M40518:60–63. -/
theorem good_of_cuts (S : SizeWitness A n) (cost : 90 ≤ S.c₀)
    (N : Fin k → ℤ) (inj : Function.Injective N) (bound : ∀ v, |N v| ≤ H)
    (s : ℕ) (off : ∀ v, -(s : ℤ) ≠ N v) (distance : Nat.Primes → ℝ)
    (L : Nat.Primes → Type) [∀ P, CompleteValuedLattice (L P)]
    (cuts : ∀ P ∈ S.primes, Function.Injective (fun v => (N v : ZMod (P : ℕ))) →
      (∀ v, ((-(s : ℤ) - N v : ℤ) : ZMod (P : ℕ)) ≠ 0) →
      ∃ x y : LatticeFiltration (L P), IntegralLevels x (k * ρ) ∧ IntegralLevels y (k * ρ) ∧
        x.firstMoment = y.firstMoment ∧ distance P = dist y x ∧
        ∀ j < 2 * (k * ρ), rel (x.step (((k * ρ : ℕ) : ℝ) - j))
          (y.step (((k * ρ : ℕ) : ℝ) - j)) ≤ D.penalty (j + 1) P) :
    ∀ T : ℝ, 2 * H < S.minPrime → Real.log ((max s 1 : ℕ) : ℝ) + Real.log (H + 1) ≤ T →
      S.exceptAtMost (4 * ((k : ℝ) * ρ) * nodeBudget S k ρ H d / S.η + 2 * ((k : ℝ) + 1) * T)
        fun P => Function.Injective (fun v => (N v : ZMod (P : ℕ))) ∧
          distance P ≤ √(4 * ((k : ℝ) * ρ) * S.η) := by
  refine good_of_errors S ρ d N inj bound s off D.total distance D.total_nonneg (D.weighted S cost) ?_
  intro P hp distinct away
  obtain ⟨x, y, hx, hy, mean, eq, cut⟩ := cuts P hp distinct away
  rw [eq]
  simpa only [total, Nat.cast_mul] using distance_of_cuts hx hy mean (fun e => D.penalty e P) cut

end SectionCosts
end RationalAbcReading.LocalGeometry.PrimeCosts.Congruence
