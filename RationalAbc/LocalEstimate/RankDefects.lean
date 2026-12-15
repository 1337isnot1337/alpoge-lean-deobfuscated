import RationalAbc.LocalEstimate.PrimeCuts

/-!
# The cost of reducing a join also controls a meet

The local rank is a valuation and reduction preserves rank. Thus the
loss when a join is reduced equals the gain when a meet is reduced.
Monotonicity fixes the two signs. This supplies both lattice distances
from the one-sided estimate of P.M60654:14–27.

On the global side sum the reduction defects with weights log p.
The degree inequality for a pair of unit subspaces has constant 4.
The nonpositive degrees of the resulting join and meet give the total
defect bound and the two lower bounds used by rank selection. These
degrees of subspaces are distinct from the degree on filtrations.
Project 11, P.M33283:7–16 and P.M60654:10–37. Here ⊤.toReal = 0.
P.M60654:17–24 proves finiteness before taking real values.
-/

noncomputable section
open scoped ENNReal
namespace RationalAbcReading.LocalGeometry
open LinearSystems Preliminary
namespace PrimeGeometry.Estimates.PrimeArithmetic

local instance (P : Nat.Primes) : Fact (P : ℕ).Prime := ⟨P.property⟩

variable (A : PrimeArithmetic)

/-- Unit subspaces and the arithmetic facts used from the global model.
The step identity is what ties this lattice to the chosen filtrations. -/
structure UnitSpaces where
  space : Type
  [lattice : CompleteValuedLattice space]
  step : A.Global → ℝ → space
  red : ∀ P, space →o (A.W P).M.Sub Unit
  step_eq : ∀ P y u, red P (step y u) = (A.reduce P y).step u
  rank_eq : ∀ P x, val (red P x) = val x
  regular : space → Prop
  degree : space → ℝ
  regular_sup : ∀ x y, regular x → regular y → regular (x ⊔ y)
  regular_inf : ∀ x y, regular x → regular y → regular (x ⊓ y)
  nonpos : ∀ x, regular x → degree x ≤ 0
  index : Nat.Primes → space → space → ℝ≥0∞
  -- P.M78307:33–36 and P.M44989:175–180, with Fintype.card Unit = 1.
  summable : ∀ x y, regular x → regular y →
    Summable fun P : Nat.Primes => Real.log P * (index P x y).toReal
  degree_bound : ∀ x y, regular x → regular y →
    degree x + degree y + (∑' P : Nat.Primes, Real.log P * (index P x y).toReal) - 4 ≤
      degree (x ⊔ y) + degree (x ⊓ y)
  -- Assume the real bound of P.M60654:14–27. An infinite index would force zero loss.
  join_loss : ∀ P x y, regular x → regular y →
    val (red P (x ⊔ y)) - val (red P x ⊔ red P y) ≤ (index P x y).toReal

attribute [instance] UnitSpaces.lattice

namespace UnitSpaces
variable {A} (U : A.UnitSpaces)

def defect (P : Nat.Primes) (x y : U.space) : ℝ := (U.index P x y).toReal

def total (x y : U.space) : ℝ := ∑' P : Nat.Primes, Real.log P * U.defect P x y

-- P.M33283:7–16
theorem degree_estimates {x y : U.space} (hx : U.regular x) (hy : U.regular y) :
    0 ≤ U.total x y ∧ U.total x y ≤ 4 - U.degree x - U.degree y ∧
    U.degree x + U.degree y - 4 ≤ U.degree (x ⊔ y) ∧
    U.degree x + U.degree y - 4 ≤ U.degree (x ⊓ y) := by
  have bound : U.degree x + U.degree y + U.total x y - 4 ≤ U.degree (x ⊔ y) + U.degree (x ⊓ y) :=
    U.degree_bound x y hx hy
  have hs := U.nonpos _ (U.regular_sup x y hx hy)
  have hi := U.nonpos _ (U.regular_inf x y hx hy)
  have h₀ : 0 ≤ U.total x y :=
    tsum_nonneg fun _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  exact ⟨h₀, by linarith, by linarith, by linarith⟩

theorem sum_le (x y : U.space) (hx : U.regular x) (hy : U.regular y) (s : Finset Nat.Primes) :
    ∑ P ∈ s, U.defect P x y * Real.log (P : ℕ) ≤ 4 - U.degree x - U.degree y := by
  refine le_trans ?_ (U.degree_estimates hx hy).2.1
  simp only [mul_comm (U.defect _ x y)]
  exact (U.summable x y hx hy).sum_le_tsum s fun P _ =>
    mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg

-- P.M60654:29–37
theorem gap_bounds (P : Nat.Primes) {x y : U.space} (hx : U.regular x) (hy : U.regular y) :
    Selection.rankGap val (U.red P (x ⊔ y)) (U.red P x ⊔ U.red P y) ≤ U.defect P x y ∧
    Selection.rankGap val (U.red P (x ⊓ y)) (U.red P x ⊓ U.red P y) ≤ U.defect P x y := by
  have hsup := (U.red P).mono.le_map_sup x y
  have hinf := (U.red P).mono.map_inf_le x y
  have bound : val (U.red P (x ⊔ y)) - val (U.red P x ⊔ U.red P y) ≤ U.defect P x y :=
    U.join_loss P x y hx hy
  unfold Selection.rankGap
  rw [sup_eq_left.2 hsup, inf_eq_right.2 hsup, sup_eq_right.2 hinf, inf_eq_left.2 hinf]
  refine ⟨bound, ?_⟩
  have global_sum := ValuedLattice.valuation_sup_add_inf x y
  have local_sum := ValuedLattice.valuation_sup_add_inf (U.red P x) (U.red P y)
  simp only [U.rank_eq] at bound local_sum ⊢
  linarith

def reduction : Selection.RankReduction A.geometry where
  carrier := U.space
  lat := inferInstanceAs (Lattice U.space)
  rank := val
  red P := U.red P
  regular := U.regular
  degree := U.degree
  defect := U.defect
  localRank := A.local_rank
  rank_red := U.rank_eq
  regular_sup := U.regular_sup
  regular_inf := U.regular_inf
  degree_sup _ _ hx hy := (U.degree_estimates hx hy).2.2.1
  degree_inf _ _ hx hy := (U.degree_estimates hx hy).2.2.2
  nonneg _ _ _ := ENNReal.toReal_nonneg
  sum_le := U.sum_le
  gap_sup P _ _ hx hy := (U.gap_bounds P hx hy).1
  gap_inf P _ _ hx hy := (U.gap_bounds P hx hy).2

def steps : A.StepMap U.reduction where
  step := U.step
  commutes := U.step_eq

/-- At this stage the size witness and the integer grid are still needed. -/
theorem sampled_rules_of_units (normal : A.GaussianLaws)
    (sizes : SizeConstruction (CertifiedSizes A.arithmetic))
    (grid : Selection.GridSupply (A.cuts normal U.steps) A.experiment_eq) :
    RawRuleEstimate sampledLengthModel explicitGrowth :=
  A.sampled_rules_of_sizes normal U.steps sizes grid

end UnitSpaces
end PrimeGeometry.Estimates.PrimeArithmetic
end RationalAbcReading.LocalGeometry
