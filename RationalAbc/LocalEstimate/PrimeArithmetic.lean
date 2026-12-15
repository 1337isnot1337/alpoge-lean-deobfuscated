import RationalAbc.LocalEstimate.RankWords
import RationalAbc.IntegerSupply

/-!
# Which arithmetic model gives the sampled lengths?

For each prime the fibre is the metric space of unit filtrations of W.
A cut is a step in the lattice of unit subspaces, where its valuation
gives the rank. Use the product experiment from CoordinateExperiment,
so the labels in the arithmetic and geometric arguments have the same law.

The statement about an exact family includes the sampling data required
by the local estimate. The other exact-family laws may be needed to
control cuts and changes of coordinates in the prime selection argument.
The global arithmetic data and their existence are separate inputs.

Reading of project 11, P.M38138:43–88 and P.M67108:69–76.
-/

noncomputable section
open scoped NNReal
namespace RationalAbcReading.LocalGeometry
open LinearSystems LinearSystems.Coordinates Preliminary
open Preliminary.ResidueSampling
namespace PrimeGeometry.Estimates

local instance (P : Nat.Primes) : Fact (P : ℕ).Prime := ⟨P.property⟩

/-- Choose the valued space of a prime before choosing a residue family. -/
abbrev PrimeSpaces := ∀ P : Nat.Primes, @Sampling.PrimeModel P ⟨P.property⟩

abbrev PrimeFamily (W : PrimeSpaces) (P : Nat.Primes) (n : ℕ) :=
  Preliminary.ResidueFamily Coordinates.Outcome (W P).M.UnitFiltration P n

/-- The geometric part of an exact family, specialized to a prime. -/
def HasSamples (W : PrimeSpaces) (P : Nat.Primes) {n : ℕ} (ζ : PrimeFamily W P n) (κ : ℝ) : Prop :=
  letI : Fact (P : ℕ).Prime := ⟨P.property⟩
  letI : NeZero (P : ℕ) := ⟨P.property.ne_zero⟩
  SamplingHypothesis (p := (P : ℕ)) (W := W P) (n := n) ζ κ

/-- Supply the global data, prime spaces W, family and exactness rules,
exchange and level lifts. The metric and sample space are fixed. -/
structure PrimeArithmetic where
  W : PrimeSpaces
  Global : Type
  regular : Global → Prop
  stepBound : Global → ℕ → Prop
  degree : Global → ℝ
  reduce : ∀ P, Global → (W P).M.UnitFiltration
  heightBound : ℝ → Prop
  height_nonneg : ∀ {c}, heightBound c → 0 ≤ c
  familyRules : ∀ (P : Nat.Primes) {n : ℕ}, PrimeFamily W P n → ℝ → ℝ → ℝ≥0 → Prop
  exactLaws : ∀ (P : Nat.Primes) {n : ℕ}, PrimeFamily W P n → ℝ → Prop
  exchange : ∀ (P : Nat.Primes) {n : ℕ}, PrimeFamily W P n → ℝ →
    ∀ {σ : Type} [Fintype σ] [DecidableEq σ], σ → σ → (σ × Fin n → ℝ≥0) → ℕ → ℝ → Prop
  levelLifts : ∀ {n : ℕ}, ℕ → ℝ → ℝ → Finset ℝ → (∀ P, PrimeFamily W P n) → Prop

namespace PrimeArithmetic

variable (A : PrimeArithmetic)

def arithmetic : ArithmeticData where
  Global := A.Global
  Fibre P := (A.W P).M.UnitFiltration
  Ω := Coordinates.Outcome
  regular := A.regular
  stepBound := A.stepBound
  degree := A.degree
  reduce := A.reduce
  distance _ := dist
  heightBound := A.heightBound
  height_nonneg := A.height_nonneg
  localMap := Coordinates.IsLocal
  probability := Coordinates.probability
  integerSample := Coordinates.centered
  familyRules := A.familyRules
  exactFamily := by
    intro P n ζ κ
    exact A.exactLaws P (n := n) ζ κ ∧ HasSamples A.W P (n := n) ζ κ
  exchange := A.exchange
  levelLifts := A.levelLifts

theorem experiment_eq : fromArithmetic A.arithmetic = Coordinates.experiment := rfl

def geometry : Selection.ResidueGeometry A.arithmetic where
  Space P := (A.W P).M.Sub Unit
  lat P := inferInstanceAs (Lattice ((A.W P).M.Sub Unit))
  step P x := LatticeFiltration.step (L := (A.W P).M.Sub Unit) x
  rank P := ValuedLattice.val (L := (A.W P).M.Sub Unit)

section Comparison
-- The exact family uses κ = scale², while both length witnesses use scale.
variable {ι V : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] [NeZero p]
  {n : ℕ} {dep : ι → ℕ} {scale : ℝ}

def toSample (w : Selection.LocalWitness A.arithmetic p n dep scale) :
    SampledResidues p n dep scale where
  W := A.W (Selection.primeOf p)
  ζ := w.ζ
  X := w.E
  sampling := w.exactness.2
  uniform := w.uniform

theorem eval_eq (s : LocalEstimate.LocalParameters) (w : Selection.LocalWitness A.arithmetic p n dep scale)
    (y : V → ι → ℤ) (x : LocalEstimate.LatticeExpression (LocalEstimate.Constraint ι V)) :
    ResidueEvaluation.evalWord (geometryScales s) (A.toSample w).ζ (A.toSample w).X scale y (readWord x) =
      (Selection.localTest dep s p n y x).eval (A.geometry.localAtom w.ζ w.E scale) := by
  unfold ResidueEvaluation.evalWord
  rw [← read_local_test, read_rank_eval]
  rfl

theorem length_eq (s : LocalEstimate.LocalParameters) (w : Selection.LocalWitness A.arithmetic p n dep scale)
    (y : V → ι → ℤ) (x x' : LocalEstimate.LatticeExpression (LocalEstimate.Constraint ι V)) :
    sampledLengthModel.length s (A.toSample w) y x x' = A.geometry.model.length s w y x x' :=
  congrArg₂ ValuedLattice.rel (A.eval_eq s w y x) (A.eval_eq s w y x')

end Comparison

/-- Keep both primes, all bounds and the same witness for every representative. -/
theorem sampled_rules {L : ℕ → ℕ → ℕ} (rules : RawRuleEstimate A.geometry.model L) :
    RawRuleEstimate sampledLengthModel L := by
  intro T t s m J hm ht hJ M hM hsize
  obtain ⟨q, hq, hqM, hqJ, choose⟩ := rules T t s m J hm ht hJ M hM hsize
  refine ⟨q, hq, hqM, hqJ, ?_⟩
  intro y e admissible
  obtain ⟨p, hp, hp₀, scale, w, hpM, hScale, hScalePrime, laws⟩ := choose y e admissible
  refine ⟨p, hp, hp₀, scale, A.toSample w, hpM, hScale, hScalePrime, ?_⟩
  intro y' hy'
  rw [show sampledLengthModel.length s (A.toSample w) y' = A.geometry.model.length s w y' by
    funext x x'
    exact A.length_eq s w y' x x']
  exact laws y' hy'

/-- Apply the arithmetic grid argument to this precise model. -/
theorem sampled_rules_of_grid {D : Selection.RankReduction A.geometry}
    {H : Selection.CutGeometry D} (hc : A.arithmetic.heightBound 2000)
    (supply : ArithmeticSupply A.arithmetic)
    (degree_nn : ∀ {y}, A.arithmetic.regular y → 0 ≤ A.arithmetic.degree y)
    (lift : LevelLiftEstimate A.arithmetic) (model : Exchange.LevelRealization A.arithmetic)
    (grid : Selection.GridSupply H A.experiment_eq) :
    RawRuleEstimate sampledLengthModel explicitGrowth :=
  A.sampled_rules (Selection.raw_rule_estimate_of_grid hc supply degree_nn lift model grid)

end PrimeArithmetic
end PrimeGeometry.Estimates
end RationalAbcReading.LocalGeometry
