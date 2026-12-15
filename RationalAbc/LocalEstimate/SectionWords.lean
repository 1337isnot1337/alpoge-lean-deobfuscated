import RationalAbc.LocalEstimate.SectionZero
import RationalAbc.LocalEstimate.SectionNodeDegree
import RationalAbc.LocalEstimate.SectionCharges

/-!
# Word degrees supplied by the zero-query section

Project 11, P.M04268:13–52, P.M88585:15–57 and P.M40518:88–94
with |N v| ≤ k. For the sequence of global objects F, match the degree
of F 0 and the degrees of its steps to the jet at zero. Each loss
must be the integral image loss for the corresponding evaluation row.
We require distinct nodes with admissible steps and equal degrees,
away from zero. The local comparison for LocalLoss is separate.
-/

noncomputable section
open scoped ENNReal
namespace RationalAbcReading.LocalGeometry.PrimeCosts.Congruence.SectionCosts
open LinearSystems LinearSystems.LatticeFiltration PrimeGeometry.Estimates MeasureTheory
open Preliminary.Exchange.ProjectiveInterpolation

variable {G : ValuedSpace.{0} ℚ} {D : DegreeData G} {k ρ : ℕ} {N : Fin k → ℤ}

namespace DegreeData

theorem degree_steps (law : D.Laws) (prod : D.Products)
    {x : LatticeFiltration (G.Sub Unit)} {R : ℕ} (h : IntegralLevels x R) :
    D.nodeDegree x = -∑ i ∈ Finset.Ioc (-(R : ℤ)) R, D.degree (x.step i) := by
  let f := fun a : ℝ => D.degree (x.step a)
  have grid : ∀ a, f a = f (1 * ⌈a / 1⌉) := by
    intro a
    simp only [f, div_one, one_mul, ← h.1 a]
  have low : ∀ a ≤ -(R * (1 : ℝ)), f a = 0 := by
    intro a ha
    rw [mul_one] at ha
    rw [show f a = D.degree (x.step a) from rfl, h.bounded.low a ha, prod.top]
  have high : ∀ a > R * (1 : ℝ), f a = 0 := by
    intro a ha
    rw [mul_one] at ha
    rw [show f a = D.degree (x.step a) from rfl, h.bounded.high a ha, law.bottom]
  unfold nodeDegree
  exact congrArg Neg.neg (by
    simpa only [f, mul_one, one_mul] using integral_grid_steps (r := R) one_pos grid low high)

theorem summable_loss (law : D.Laws) {I J : Type} [Fintype I] [Fintype J]
    (t : Matrix J I ℤ) {S : G.Sub I} (adm : D.admissible S) :
    Summable fun P : Nat.Primes => Real.log (P : ℕ) * (D.loss t S P).toReal := by
  have term (P : Nat.Primes) :
      (ENNReal.ofReal (Real.log (P : ℕ)) * D.loss t S P).toReal =
        Real.log (P : ℕ) * (D.loss t S P).toReal := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _)]
  simpa only [term] using ENNReal.summable_toReal (law.finite t S adm)

end DegreeData

namespace AffineJet
variable (E : AffineJet G N ρ 0) {A : PrimeArithmetic} {U : UnitModel A} {F : ℕ → A.Global}

/-- The local loss for evaluation at zero on sections of order j+1. -/
def atZeroLoss (D : DegreeData G) (j : ℕ) : Nat.Primes → ℝ≥0∞ :=
  D.loss (valueRow 0 (j + 1)) (E.space (j + 1))

theorem atZeroLoss_finite (law : D.Laws) (adm : D.admissible (cutBox N ρ E.z))
    (j : ℕ) (P : Nat.Primes) : E.atZeroLoss D j P ≠ ⊤ :=
  DegreeData.loss_finite law (valueRow 0 (j + 1))
    (DegreeData.projection_bound law (rows N ρ (j + 1)) adm).1 P

/-- With 0 < kρ and node magnitudes at most k, the loss at level kρ−j
must match evaluation at length j+1. Match step degrees at every real level. -/
def wordDegrees (law : D.Laws) (prod : D.Products) (positive : 0 < k * ρ)
    (inj : Function.Injective (fun v => (N v : ℚ)))
    (away : ∀ v, ((0 : ℤ) : ℚ) ≠ (N v : ℚ)) (bound : ∀ v, |N v| ≤ k)
    (source : A.Global) (loss : LocalLoss U k (k * ρ) F)
    (adm : ∀ i a, D.admissible ((E.z (N i : ℚ)).step a))
    (same : ∀ i, D.nodeDegree (E.z (N i : ℚ)) = A.degree source)
    (initial : A.degree (F 0) = D.nodeDegree E.x)
    (steps : ∀ a, U.d.deg (U.step (F 0) a) = D.degree (E.x.step a))
    (loss_eq : ∀ j P, loss.loss j P = E.atZeroLoss D j P) :
    WordDegrees loss source := by
  obtain ⟨box, input⟩ := DegreeData.common_degree law prod N E.z E.levels adm same
  have hk : 1 ≤ k := Nat.pos_of_ne_zero (by intro hz; simp [hz] at positive)
  let C := DegreeData.section_costs law hk bound box input
  refine ⟨fun e => D.degree (E.space e), fun e => D.degree (E.vanish e),
    C.nonpos 0, C.terminal positive, ?_, ?_, ?_, E.shift_degree law box away⟩
  · rw [initial, DegreeData.degree_steps law prod (finite_levels inj E.cover E.levels E.read)]
    simp only [steps]
  · intro e
    simp only [loss_eq]
    exact DegreeData.summable_loss law (valueRow 0 (e + 1))
      (DegreeData.projection_bound law (rows N ρ (e + 1)) box).1
  · intro e
    simp only [steps, loss_eq]
    rw [output_cut N ρ 0 inj E.cover E.levels away E.read]
    exact E.zero_defect law box e

end AffineJet
end RationalAbcReading.LocalGeometry.PrimeCosts.Congruence.SectionCosts
