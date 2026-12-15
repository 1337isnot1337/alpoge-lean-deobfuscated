import RationalAbc.LocalEstimate.BoxNodes
import RationalAbc.LocalEstimate.PrimeArithmetic
import RationalAbc.LocalEstimate.FiltrationIndicators
import RationalAbc.LevelSystems

/-!
# Moving both sides of a node comparison

P.M14673:93–101 moves the pulled-back test forward. Here we apply
the inverse symmetry to both sides of the distance at the new node.
Its effect on the residue family is supplied by the witness rules.
A valuation-preserving order isomorphism induces an isometry of
the corresponding filtrations.

For every permutation reindexing in both directions we need a lift
to a global object. At each P ∈ S.primes a compatible fibre symmetry
must send its reduction back to the original reduction.
-/

noncomputable section
open scoped NNReal
namespace RationalAbcReading.Preliminary.Selection
open ResidueSampling IntegerFrame LocalGeometry LocalGeometry.LinearSystems
open LocalGeometry.LinearSystems.LatticeFiltration LocalGeometry.PrimeGeometry.Estimates
open LocalGeometry.PrimeCosts.Congruence

local instance (P : Nat.Primes) : Fact (P : ℕ).Prime := ⟨P.property⟩

variable {A : PrimeArithmetic} {L : Levels.Geometry A.arithmetic} {n k : ℕ}
  {S : SizeWitness A.arithmetic n} {σ : Type} [Fintype σ] [DecidableEq σ]
  {Z : σ → A.arithmetic.Ω → ℤ} {z : σ → ℝ} {α γ : σ} {a : σ × Fin n → ℝ≥0}
  {e p m : ℝ} {y : A.Global}

/-- Applying the inverse local symmetry preserves distances for every
uniform test family, even before choosing a box or an exceptional set. -/
theorem test_distance_of_motion (model : Levels.LocalModel L)
    (lift : Equiv.Perm A.arithmetic.Ω → A.Global)
    (motion : ∀ r : Equiv.Perm A.arithmetic.Ω,
      Reindexes A.experiment_eq r → Reindexes A.experiment_eq r.symm →
      ∀ P ∈ S.primes, ∃ (g : (model.fibre P).Symmetry)
        (f : (A.W P).M.Sub Unit ≃o (A.W P).M.Sub Unit),
        (model.fibre P).reindex g = ⇑r.symm ∧
        (∀ V, val (f V) = val V) ∧
        (∀ (X : (A.W P).M.UnitFiltration) c,
          ((model.fibre P).act g X : (A.W P).M.UnitFiltration).step c = f (X.step c)) ∧
        (model.fibre P).act g (A.reduce P (lift r)) = A.reduce P y)
    (r : Equiv.Perm A.arithmetic.Ω)
    (hr : Reindexes A.experiment_eq r) (hi : Reindexes A.experiment_eq r.symm)
    (P : Nat.Primes) (hP : P ∈ S.primes)
    (E : σ → A.arithmetic.Ω → ZMod ((P : ℕ) ^ n))
    (uniform : A.arithmetic.uniform (fun ω i => E i ω)) :
    A.arithmetic.distance P (A.reduce P (lift r)) (S.ζ P E a) =
      A.arithmetic.distance P (A.reduce P y) (S.ζ P (fun i => E i ∘ r.symm) a) := by
  obtain ⟨g, f, reindex, preserves, step, back⟩ := motion r hr hi P hP
  let F : (A.W P).M.Sub Unit →o (A.W P).M.Sub Unit := ⟨f, f.monotone⟩
  have top : F ⊤ = ⊤ := map_top f
  have act (X : (A.W P).M.UnitFiltration) :
      (model.fibre P).act g X = mapPreserving F preserves top X := by
    apply LatticeFiltration.ext
    funext c
    rw [step_map]
    exact step X c
  have eq := (model.witness_rules S hP).equivariant E a g uniform
  rw [reindex] at eq
  rw [← back, ← eq]
  refine (dist_mapPreserving F preserves top (fun V W => f.map_inf V W)
    (A.reduce P (lift r)) (S.ζ P E a)).symm.trans ?_
  exact congrArg₂ (A.arithmetic.distance P) (act (A.reduce P (lift r))).symm
    (act (S.ζ P E a)).symm

theorem BoxTuple.node_comparison_of_motion
    (box : BoxTuple A.experiment_eq Z z) (ne : α ≠ γ) (close : CloseOn S Z a y e p m)
    (model : Levels.LocalModel L) (lift : Equiv.Perm A.arithmetic.Ω → A.Global)
    (motion : ∀ r : Equiv.Perm A.arithmetic.Ω,
      Reindexes A.experiment_eq r → Reindexes A.experiment_eq r.symm →
      ∀ P ∈ S.primes, ∃ (g : (model.fibre P).Symmetry)
        (f : (A.W P).M.Sub Unit ≃o (A.W P).M.Sub Unit),
        (model.fibre P).reindex g = ⇑r.symm ∧
        (∀ V, val (f V) = val V) ∧
        (∀ (X : (A.W P).M.UnitFiltration) c,
          ((model.fibre P).act g X : (A.W P).M.UnitFiltration).step c = f (X.step c)) ∧
        (model.fibre P).act g (A.reduce P (lift r)) = A.reduce P y)
    (N : Fin k → ℤ) (bound : ∀ v, |N v| ≤ k) :
    ∃ r : Fin k → Equiv.Perm A.arithmetic.Ω,
      (∀ v, Reindexes A.experiment_eq (r v) ∧ Reindexes A.experiment_eq (r v).symm) ∧
      S.exceptAtMost m fun P => ∀ v E,
        A.arithmetic.coupled ((P : ℕ) ^ n) (undo Z α γ (-N v)) E
          (p - 2 * k * Real.exp (z γ - z α)) →
        A.arithmetic.distance P (A.reduce P (lift (r v))) (S.ζ P E a) ≤ e := by
  refine BoxTuple.node_comparison (A := A.arithmetic) box ne close lift ?_ N bound
  exact test_distance_of_motion (A := A) (S := S) (a := a) (y := y) model lift motion

end RationalAbcReading.Preliminary.Selection
