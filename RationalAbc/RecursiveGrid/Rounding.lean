import RationalAbc.RecursiveGrid.Assembly

/-!
# Rounding two different weight tests

Project 11, P.M19792. Reading of Alpöge–Anonymous–Claude.
For a common depth n, forgetting the depth certificate multiplies every
monomial weight by pⁿ/p. The upper bound is weak. The lower bound is
strict, so its integer version gains one even at an integral threshold.

The archived existential cutoff follows from the explicit P.M81580 bound.
The replay also checks the original argument using Q.M77866 to choose an
unspecified degree before the prime, field and polynomial are supplied.
-/

open MvPolynomial
open RationalAbcReading.WeightedCount.Support RationalAbcReading.Auxiliary
open RationalAbcReading.WeightedPoint RationalAbcReading.LocalEstimate
open RationalAbcReading.Membership

namespace RationalAbcReading.Preliminary.RecursiveGrid

variable {p : ℕ} [Fact p.Prime] {d n : ℕ} {K : Type} [Field K]

-- P.M19792:39–45. Every exponent comes from the finite set of digits.
theorem rounded_degree {N : ℝ} {Q : WittCoordinatePolynomial K (constantDepth d n)}
    (hQ : Q ∈ weightAtMost p _ K 1 N) :
    DegreeLE p ⌊N * ((p : ℝ) ^ n / p)⌋₊ (rename digit Q) := by
  intro b hb
  obtain ⟨a, ha, rfl⟩ := support_lift hb
  refine Nat.le_floor ?_
  rw [rescale]
  exact mul_le_mul_of_nonneg_right (mem_weightAtMost_iff.1 hQ a ha) (by positivity)

-- P.M19792:47–54. Here the positive threshold lets us use Nat.floor_lt.
theorem rounded_order {θ : ℝ} (hθ : 0 < θ) {Q : WittCoordinatePolynomial K (constantDepth d n)}
    (hQ : Q ∈ weightAbove p _ K 1 θ) :
    OrderGE p (⌊θ * ((p : ℝ) ^ n / p)⌋₊ + 1) (rename digit Q) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  intro b hb
  obtain ⟨a, ha, rfl⟩ := support_lift hb
  refine Nat.succ_le_of_lt ((Nat.floor_lt (by positivity)).2 ?_)
  rw [rescale]
  exact mul_lt_mul_of_pos_right (mem_weightAbove_iff.1 hQ a ha) (by positivity)

-- P.M19792:105–131. The cutoff depends only on d, n and M.
theorem exists_grid_cutoff (d n M : ℕ) : ∃ B : ℕ, ∀ (p : ℕ) [Fact p.Prime], B < p →
    ∀ (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (N θ : ℝ)
      (Q : WittCoordinatePolynomial K (constantDepth d n)),
      0 < θ → N ≤ M * θ → Q ∈ weightAtMost p _ K 1 N →
      (∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ B) →
        Q ∈ translatedWeightAbove _ K (integerWittPoint p K ω) 1 θ) → Q = 0 := by
  refine ⟨recursiveGridBound d n M, ?_⟩
  intro p _ hp
  exact zero_on_recursive_grid d n M p hp

end RationalAbcReading.Preliminary.RecursiveGrid
