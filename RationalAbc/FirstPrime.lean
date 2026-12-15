import RationalAbc.FirstPrimeBounds

/-!
# One prime for the grid and all requested directions

A transfer can fail on one exceptional set per grid edge. A weight
direction costs a separate exceptional set. The union still misses
a prime that avoids M. Rounding only after this choice lets a single
integer increment serve every edge.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open scoped NNReal Real
open RationalAbcReading.LocalEstimate RationalAbcReading.UniformTransfer
open RationalAbcReading.WeightedCount.Support

noncomputable section

namespace RationalAbcReading.Preliminary

namespace Selection

variable {A : ArithmeticData} {T : RuleSystem} {S : SizeWitness A T.n}
  {J t : ℝ} {b C Q : ℕ}

-- Project 11 · P.M97351 · lines 25–38, 54–56
abbrev GridEdge (T : RuleSystem) (Q : ℕ) := WittCoordIdx T.dep × Fin (Q ^ 13 + 1)
abbrev GridIndex (T : RuleSystem) (Q : ℕ) := GridEdge T Q ⊕ Label T.dep

def endpoint (T : RuleSystem) (Q : ℕ) : Label T.dep → GridIndex T Q
  | (β, false) => .inl (β, Fin.ofNat _ ⌈(T.τ (slotOf β) : ℝ) * (Q : ℝ) ^ 13⌉₊)
  | (β, true) => .inr (β, true)

def gridSize (J t : ℝ) (Q : ℕ) : GridIndex T Q → ℝ
  | .inl x => firstSize J t Q + (((x.2 : ℕ) + 1 : ℕ) : ℝ) * (J / (Q : ℝ) ^ 13)
  | .inr (_, false) => firstSize J t Q
  | .inr (_, true) => t ^ 2

-- Project 11 · P.M97351 · lines 82–99, 111–123
-- Each step predicate describes the arithmetic transfer across one edge.
-- A direction predicate describes reduction of a single weight vector.
-- The preparation records their exceptional sets separately.
structure IntegerGrid (T : RuleSystem) (S : SizeWitness A T.n) (J t : ℝ) (Q : ℕ) where
  Z : GridIndex T Q → A.Ω → ℤ
  step : GridEdge T Q → Nat.Primes → ℕ → Prop
  direction : (T.ι → ℝ≥0) → Nat.Primes → Prop
  on_edge : ∀ x : GridEdge T Q,
    (x.2 : ℕ) + 1 ≤ gridHeight Q (T.τ (slotOf x.1)) →
    S.exceptAtMost (J ^ 6) fun P => ∀ m : ℕ,
      m * Real.log (P : ℕ) + t ^ 2 ≤ J / (Q : ℝ) ^ 13 →
      m * Real.log (P : ℕ) ≤ J → step x P m
  on_direction : ∀ ω, S.exceptAtMost S.exceptionBudget (direction ω)

namespace IntegerGrid
variable (R : IntegerGrid T S J t Q)

-- Project 11 · P.M97351 · line 102
def sample : Label T.dep → A.Ω → ℤ := R.Z ∘ endpoint T Q

theorem size_lower (pre : Preconditions S b C J t Q) (x : GridIndex T Q) :
    t ^ 2 ≤ gridSize J t Q x := by
  have hJ : 0 < J := by linarith [pre.scale.J_large]
  have h : 0 ≤ J / (Q : ℝ) ^ 12 := by positivity
  have hbase : t ^ 2 ≤ firstSize J t Q := by unfold firstSize; linarith [sq_nonneg t]
  rcases x with x | ⟨β, b⟩
  · rw [gridSize]
    exact hbase.trans (le_add_of_nonneg_right (by positivity))
  · cases b
    · exact hbase
    · exact le_rfl

def Ready (q : Nat.Primes) (m : ℕ) (directions : List (T.ι → ℝ≥0)) : Prop :=
  PrimeStep S J t Q q m ∧
    (∀ x : GridEdge T Q, (x.2 : ℕ) + 1 ≤ gridHeight Q (T.τ (slotOf x.1)) → R.step x q m) ∧
    ∀ ω ∈ directions, R.direction ω q

-- Project 11 · P.M17789 · lines 103–176
-- Adjacent grid sizes differ by J / Q¹³, so the step inequality
-- is independent of the position along an edge.
theorem choose_prime (pre : Preconditions S b C J t Q) (bounds : FrameBounds T Q)
    (directions : List (T.ι → ℝ≥0)) (M : ℤ) (hd : directions.length ≤ Q)
    (hM : M ≠ 0) (hsize : |(M : ℝ)| ≤ Real.exp (Q * J)) :
    ∃ q m, R.Ready q m directions ∧ ¬ ((q : ℕ) : ℤ) ∣ M := by
  classical
  have hQ := pre.large
  have hJ : 0 < J := by linarith [pre.scale.J_large]
  have hedges := exception_family S (Finset.univ : Finset (GridEdge T Q)) (J ^ 6)
    (fun x P => (x.2 : ℕ) + 1 ≤ gridHeight Q (T.τ (slotOf x.1)) → ∀ m : ℕ,
      m * Real.log (P : ℕ) + t ^ 2 ≤ J / (Q : ℝ) ^ 13 →
      m * Real.log (P : ℕ) ≤ J → R.step x P m)
    fun x _ => by
      by_cases hx : (x.2 : ℕ) + 1 ≤ gridHeight Q (T.τ (slotOf x.1))
      · exact exception_mono S _ _ _ _ (R.on_edge x hx) le_rfl fun P _ hP _ => hP
      · exact exception_mono S _ _ (fun _ => True) _ (exception_none S _ fun _ _ => trivial)
          (by positivity) fun P _ _ h => absurd h hx
  have hdirs := exception_family S directions.toFinset S.exceptionBudget R.direction
    fun ω _ => R.on_direction ω
  have hdiv := exception_divisor S M (Q * J) hM (by simpa [Int.cast_abs] using hsize)
  have hcard : (Finset.univ : Finset (GridEdge T Q)).card ≤ Q ^ 15 := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    have hp : 1 ≤ Q ^ 13 := one_le_pow₀ (by omega)
    calc
      _ ≤ Q * (Q ^ 13 + 1) := Nat.mul_le_mul_right _ bounds.count
      _ ≤ Q * (Q * Q ^ 13) := Nat.mul_le_mul_left _ (by
        have := Nat.mul_le_mul_right (Q ^ 13) (show 2 ≤ Q by omega)
        omega)
      _ = Q ^ 15 := by ring
  have room := pre.first_room hcard ((List.toFinset_card_le directions).trans hd)
  obtain ⟨q, hq, ⟨he, hw⟩, hn, -⟩ := exception_exists S _ _
    (exception_and S _ _ _ _ (exception_and S _ _ _ _ hedges hdirs) hdiv) room
  obtain ⟨m, hm⟩ := choose_step pre hq
  refine ⟨q, m, ⟨hm, fun x hx => ?_, fun ω hω => hw ω (List.mem_toFinset.2 hω)⟩, hn⟩
  have hq1 : (1 : ℝ) ≤ Q := by exact_mod_cast (show 1 ≤ Q by omega)
  have hsmall : J / (Q : ℝ) ^ 13 ≤ J := div_le_self hJ.le (one_le_pow₀ hq1)
  exact he x (Finset.mem_univ _) hx m (by linarith [hm.hi]) (by linarith [hm.hi, sq_nonneg t])

end IntegerGrid

end Selection

end RationalAbcReading.Preliminary
