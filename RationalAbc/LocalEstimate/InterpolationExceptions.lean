import RationalAbc.LocalEstimate.RawInterpolation
import RationalAbc.SelectionExceptions

/-!
# Combining the two exceptional sets for the path

Project 11, P.M56624:73–87. One exceptional set covers all node
comparisons. A second allows for node collisions modulo the prime and
excess interpolation error. The union costs at most the sum of the two
budgets. No factor of k is charged on the first set.

The two bounds on exceptional sets are inputs. We only use the first
conclusion of the archive theorem, the one needed in P.M02979:149–150.
-/

noncomputable section
open scoped NNReal Real
namespace RationalAbcReading.LocalGeometry.PrimeCosts.Congruence
open RationalAbcReading.Lifts Preliminary Preliminary.Exchange Preliminary.Selection
open Preliminary.ResidueSampling Preliminary.Selection.IntegerFrame

variable {A : ArithmeticData} {n k : ℕ} {S : SizeWitness A n}
  {L : Levels.Geometry A} {σ : Type} [Fintype σ] [DecidableEq σ]
  {α γ : σ} {a : σ × Fin n → ℝ≥0} {Z : σ → A.Ω → ℤ} {e p m : ℝ}

/-- Compare y scaled by 1/k to every allowed sample at good primes.
The `good` hypothesis is the part of P.M70770:42–53 used at (−s,1).
The parameter h is free. At natural indices use log(max s 1). -/
theorem raw_comparison (exp : fromArithmetic A = Coordinates.experiment)
    (model : Levels.LocalModel L) [∀ P, MetricSpace (A.Fibre P)]
    [∀ P, MetricCone (A.Fibre P)] [∀ P, HadamardSpace (A.Fibre P)]
    (cone : ∀ P, ConeOperations (model.fibre P)) (I : ∀ P, Interpolation (model.fibre P))
    (hn : 0 < n) (hk : 0 < k)
    (ne : α ≠ γ) (hint : interlaced (fun j => a (α, j)) (fun j => a (γ, j)))
    (exchange : ∀ P ∈ S.primes, ∀ err, A.exchange P (S.ζ P) S.κ α γ a k err →
      IndexedExchange (I P) (S.ζ P) S.κ α γ a k err)
    (N : Fin k → ℤ) (s : ℤ) (u : ∀ P, Fin k → A.Fibre P) (y : A.Global)
    (ρ H : ℕ) (d h : ℝ)
    (nodes : S.exceptAtMost m fun P => ∀ v E,
      A.coupled ((P : ℕ) ^ n) (undo Z α γ (-N v)) E p →
        A.distance P (u P v) (S.ζ P E a) ≤ e)
    (good : ∀ T : ℝ, 2 * H < S.minPrime → h + Real.log (H + 1) ≤ T →
      S.exceptAtMost (4 * ((k : ℝ) * ρ) * nodeBudget S k ρ H d / S.η + 2 * ((k : ℝ) + 1) * T)
        fun P => Function.Injective (fun v => (N v : ZMod (P : ℕ))) ∧
          A.distance P (A.reduce P y)
            ((I P).indexed (fun v => (N v : ZMod (P : ℕ))) (u P) ((-s : ℤ) : ZMod (P : ℕ))) ≤
              √(4 * ((k : ℝ) * ρ) * S.η))
    (stable : ∀ P ∈ S.primes, Function.Injective (fun v => (N v : ZMod (P : ℕ))) →
      ∀ z : Fin k → A.Fibre P,
      A.distance P ((I P).indexed (fun v => (N v : ZMod (P : ℕ))) (u P) ((-s : ℤ) : ZMod (P : ℕ)))
        ((I P).indexed (fun v => (N v : ZMod (P : ℕ))) z ((-s : ℤ) : ZMod (P : ℕ))) ≤
          ∑ v, A.distance P (u P v) (z v)) :
    ∀ T : ℝ, 2 * k + 8 ≤ S.minPrime ∧ 2 * H < S.minPrime →
      h + Real.log (H + 1) ≤ T →
      CloseOn S (undo Z α γ s) a (L.scale (k : ℝ≥0)⁻¹ y)
        ((k * e + √(4 * ((k : ℝ) * ρ) * S.η)) / k +
          √(2 * (weightedMoment n S.κ (fun j => a (α, j)) -
            weightedMoment n S.κ (fun j => a (γ, j)) + S.exchangeError k (∑ q, (a q : ℝ))) / k))
        p (m + 4 * ((k : ℝ) * ρ) * nodeBudget S k ρ H d / S.η + 2 * ((k : ℝ) + 1) * T) := by
  intro T size height
  obtain ⟨bad, count, outside⟩ := exception_and S _ _ _ _ nodes (good T size.2 height)
  refine ⟨bad, count.trans (add_assoc _ _ _).symm.le, fun P hp hP => ?_⟩
  obtain ⟨atNodes, inj, output⟩ := outside P hp hP
  exact compare_at_prime exp model hp (cone P) (I P) hn hk size.1 ne hint
    (exchange P hp) N s (u P) y atNodes inj output (stable P hp inj)

end RationalAbcReading.LocalGeometry.PrimeCosts.Congruence
