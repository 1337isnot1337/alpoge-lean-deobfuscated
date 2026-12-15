import RationalAbc.LocalEstimate.CongruencePath
import RationalAbc.FiniteRenaming

/-!
# One exceptional set for all translated nodes

Project 11, P.M14673:78–100 and P.M56624:65–71,76–79. The source
comparison already holds at every coupling outside one exceptional
set. At each good prime pull the sample back by a coordinate renaming.
The witness family is equivariant, so isometries carry the resulting
comparison to each node at tolerance p−δ on this same set of good primes.

At every prime of S, require renamings agreeing with the shears up to
probability δ and isometries taking u P v to the reduced source.
-/

noncomputable section
open scoped NNReal
namespace RationalAbcReading.LocalGeometry.PrimeCosts.Congruence
open Preliminary Preliminary.Selection Preliminary.ResidueSampling
open Preliminary.Selection.IntegerFrame

private theorem local_undo {X : Experiment} (h : X = Coordinates.experiment)
    {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → X.Ω → ℤ}
    (loc : ∀ i, X.localMap (Z i)) (α γ : σ) (m : ℤ) (i : σ) :
    X.localMap (undo Z α γ m i) := by
  subst X
  change Coordinates.IsLocal (undo Z α γ m i)
  by_cases hi : i = α
  · subst i
    rw [undo, Function.update_self]
    have tuple : Coordinates.IsLocal (fun ω j => Z j ω) := Coordinates.IsLocal.tuple loc
    exact tuple.comp (fun z => z α - m * z γ)
  · rw [undo, Function.update_of_ne hi]
    exact loc i

variable {A : ArithmeticData} {σ : Type} [Fintype σ] [DecidableEq σ]
  {Z : σ → A.Ω → ℤ} {n k : ℕ} {S : SizeWitness A n} {L : Levels.Geometry A}
  {a : σ × Fin n → ℝ≥0} {y : A.Global} {e p m δ : ℝ}

/-- Transport at all nodes after fixing the good-prime set.
Here g acts in the direction from a node back to the source. -/
theorem compare_nodes (h : fromArithmetic A = Coordinates.experiment)
    (model : Levels.LocalModel L) (α γ : σ) (N : Fin k → ℤ)
    (u : ∀ P, Fin k → A.Fibre P) (g : ∀ P, Fin k → (model.fibre P).Symmetry)
    (loc : ∀ i, A.localMap (Z i)) (close : CloseOn S Z a y e p m)
    (valid : ∀ P ∈ S.primes, ∀ v, Reindexes h ((model.fibre P).reindex (g P v)))
    (agree : ∀ P ∈ S.primes, ∀ v, Agrees A
      (fun i => undo Z α γ (-N v) i ∘ (model.fibre P).reindex (g P v)) Z δ)
    (move : ∀ P ∈ S.primes, ∀ v, (model.fibre P).act (g P v) (u P v) = A.reduce P y)
    (iso : ∀ P ∈ S.primes, ∀ v x x', A.distance P ((model.fibre P).act (g P v) x)
      ((model.fibre P).act (g P v) x') = A.distance P x x') :
    S.exceptAtMost m fun P => ∀ v E,
      A.coupled ((P : ℕ) ^ n) (undo Z α γ (-N v)) E (p - δ) →
        A.distance P (u P v) (S.ζ P E a) ≤ e := by
  have union : ∀ U V R : A.Ω → Prop, (∀ ω, U ω → V ω ∨ R ω) →
      A.probability U ≤ A.probability V + A.probability R := by
    change ∀ U V R : (fromArithmetic A).Ω → Prop, (∀ ω, U ω → V ω ∨ R ω) →
      (fromArithmetic A).probability U ≤ (fromArithmetic A).probability V + (fromArithmetic A).probability R
    rw [h]
    intro U V R sub
    exact (Coordinates.probability_mono sub).trans
      (MeasureTheory.measureReal_union_le {ω | V ω} {ω | R ω})
  obtain ⟨bad, count, outside⟩ := close
  refine ⟨bad, count, fun P hp good v E hE => ?_⟩
  let r := (model.fibre P).reindex (g P v)
  have pulled := (valid P hp v).coupled (Z := undo Z α γ (-N v)) (E := E)
    (local_undo h (Z := Z) loc α γ (-N v)) hE.1 hE.2
  have back : A.coupled ((P : ℕ) ^ n) Z (fun i => E i ∘ r) p := by
    refine ⟨pulled.1, le_trans ?_ ((add_le_add pulled.2 (agree P hp v)).trans_eq (sub_add_cancel p δ))⟩
    apply union
    rintro ω ⟨i, mismatch⟩
    by_cases hi : undo Z α γ (-N v) i (r ω) = Z i ω
    · left
      exact ⟨i, fun eq => mismatch (eq.trans (congrArg (Int.cast : ℤ → ZMod ((P : ℕ) ^ n)) hi))⟩
    · exact Or.inr ⟨i, hi⟩
  rw [← iso P hp v, move P hp v, (model.witness_rules S hp).equivariant E a (g P v) hE.1]
  exact outside P hp good _ back

end RationalAbcReading.LocalGeometry.PrimeCosts.Congruence
