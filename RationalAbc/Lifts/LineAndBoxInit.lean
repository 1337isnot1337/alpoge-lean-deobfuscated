import RationalAbc.Lifts.MetricCone
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Line averages and initialization of the lift box

Reading edition of Alpöge–Anonymous–Claude, Project 11.

* `P.M16024`, lines 11–55, gives the line-average distance estimate.
* `P.M48471`, lines 12–16, gives the scaled coordinate properties.
* `P.M48471`, lines 18–20, gives box equivariance.
* `P.M48471`, lines 22–45, gives cone domination.
* `P.M48471`, lines 49–57, gives the initial box witness.

The metric-cone API supplies the metric and radial scaling. The source
packets also use a filtration calculus, independence, finite averages,
and a one-step lift estimate. Those interfaces are explicit hypotheses
below. This keeps the reduction to the one-step estimates separate from
the construction of the filtration calculus.

The line argument transports both distance estimates along an injective
label map. The box argument assembles the coordinate estimates and then
restricts independence to the coordinates used by the channel.
-/

open scoped NNReal BigOperators

noncomputable section

namespace RationalAbcReading.Lifts

/-- A map factors through another map if it is constant on its fibers. -/
def FactorsThrough {Ω A B : Type*} (f : Ω → A) (g : Ω → B) : Prop :=
  ∀ ω ω', g ω = g ω' → f ω = f ω'

namespace FactorsThrough

theorem refl {Ω A : Type*} (f : Ω → A) : FactorsThrough f f :=
  fun _ _ h => h

theorem trans {Ω A B C : Type*} {f : Ω → A} {g : Ω → B} {h : Ω → C}
    (hfg : FactorsThrough f g) (hgh : FactorsThrough g h) :
    FactorsThrough f h :=
  fun ω ω' e => hfg ω ω' (hgh ω ω' e)

theorem comp {Ω A B C : Type*} {f : Ω → A} {g : Ω → B}
    (hfg : FactorsThrough f g) (u : A → C) :
    FactorsThrough (u ∘ f) g :=
  fun ω ω' e => congrArg u (hfg ω ω' e)

theorem fst {Ω A B : Type*} (f : Ω → A) (g : Ω → B) :
    FactorsThrough f (fun ω => (f ω, g ω)) :=
  fun _ _ e => congrArg Prod.fst e

theorem snd {Ω A B : Type*} (f : Ω → A) (g : Ω → B) :
    FactorsThrough g (fun ω => (f ω, g ω)) :=
  fun _ _ e => congrArg Prod.snd e

theorem add {Ω A : Type*} [Add A] (f g : Ω → A) :
    FactorsThrough (fun ω => f ω + g ω) (fun ω => (f ω, g ω)) := by
  intro ω ω' e
  exact congrArg₂ (· + ·) (congrArg Prod.fst e) (congrArg Prod.snd e)

end FactorsThrough

/-! ## Line averages -/

namespace LineAverage

variable {p k : ℕ} [NeZero p]
variable {X : Type*}

/-- The residue label of a point on an integer line. -/
def label (p : ℕ) (c : Fin k → ℤ) (i : Fin k) : ZMod p :=
  (c i : ZMod p)

/-- The finite set of residue labels used by a line. -/
def support (p : ℕ) [NeZero p] (c : Fin k → ℤ) : Finset (ZMod p) :=
  Finset.univ.image (label p c)

-- Project 11 · P.M16024 · lines 37–43
theorem mem_support_iff (c : Fin k → ℤ) (z : ZMod p) :
    z ∈ support p c ↔ ∃ i, label p c i = z := by
  simp [support]

-- Project 11 · P.M16024 · lines 39–44
theorem card_support (c : Fin k → ℤ) (hc : Function.Injective (label p c)) :
    (support p c).card = k := by
  unfold support
  rw [Finset.card_image_of_injective _ hc, Finset.card_univ, Fintype.card_fin]

/-- Extend a family from an injectively labelled line to all residues. -/
def extend (c : Fin k → ℤ) (y : Fin k → X) (default : X)
    (z : ZMod p) : X := by
  classical
  exact if h : ∃ i, label p c i = z then y (Classical.choose h) else default

-- Project 11 · P.M16024 · line 30
theorem extend_apply (c : Fin k → ℤ)
    (hc : Function.Injective (label p c)) (y : Fin k → X) (default : X)
    (i : Fin k) :
    extend c y default (label p c i) = y i := by
  classical
  have h : ∃ j, label p c j = label p c i := ⟨i, rfl⟩
  unfold extend
  rw [dite_eq_left h]
  exact congrArg y (hc (Classical.choose_spec h))

-- Project 11 · P.M16024 · lines 36–38
theorem extend_on_support (c : Fin k → ℤ)
    (hc : Function.Injective (label p c)) (y : Fin k → X) (default : X)
    (Good : X → Prop) (hy : ∀ i, Good (y i)) :
    ∀ z ∈ support p c, Good (extend c y default z) := by
  intro z hz
  obtain ⟨i, rfl⟩ := (mem_support_iff c z).mp hz
  rw [extend_apply c hc y default i]
  exact hy i

-- Project 11 · P.M16024 · lines 39–44
theorem cardinality_threshold (c : Fin k → ℤ)
    (hc : Function.Injective (label p c)) (hk : 3 ≤ k)
    (ε : ℝ) (hε : 2 * Real.exp ε ≤ 3) :
    2 * Real.exp ε ≤ ((support p c).card : ℝ) * ((1 : ℝ≥0) : ℝ) := by
  have hk' : (3 : ℝ) ≤ (k : ℝ) := by
    exact_mod_cast hk
  rw [card_support c hc, NNReal.coe_one, mul_one]
  exact hε.trans hk'

-- Project 11 · P.M16024 · lines 27–29
theorem reduced_pair_factors {Ω A B : Type*}
    (reduce : A → B) (E₁ E₂ : Ω → A) :
    FactorsThrough (fun ω => (reduce (E₁ ω), reduce (E₂ ω)))
      (fun ω => (E₁ ω, E₂ ω)) := by
  intro ω ω' e
  exact congrArg (fun a : A × A => (reduce a.1, reduce a.2)) e

/-- Compatibility of a finite average with injective reindexing. -/
def Reindexes (p k : ℕ) [NeZero p]
    (average : Finset (ZMod p) → (ZMod p → X) → X)
    (lineMean : (Fin k → X) → X) : Prop :=
  ∀ (c : Fin k → ℤ), Function.Injective (label p c) →
    ∀ f : ZMod p → X,
      lineMean (fun i => f (label p c i)) = average (support p c) f

-- Project 11 · P.M16024 · lines 34–35
theorem average_of_labels
    (average : Finset (ZMod p) → (ZMod p → X) → X)
    (lineMean : (Fin k → X) → X)
    (hreindex : Reindexes p k average lineMean)
    (c : Fin k → ℤ) (hc : Function.Injective (label p c))
    (f : ZMod p → X) (x : Fin k → X)
    (hx : ∀ i, f (label p c i) = x i) :
    lineMean x = average (support p c) f := by
  have heq : x = fun i => f (label p c i) :=
    funext fun i => (hx i).symm
  rw [heq]
  exact hreindex c hc f

end LineAverage

section LineDistance

open LineAverage

variable {p k : ℕ} [NeZero p]
variable {Ω A B C X : Type}
variable [MetricSpace X] [MetricCone X]

/--
The lower-level estimates used in the line argument.

The first estimate controls the error in distributing the average over
the cone combination. The second controls the distance from the average
to a specified residue label. The cardinality condition is part of the
second estimate.
-/
structure LineStepEstimates
    (average : Finset (ZMod p) → (ZMod p → X) → X)
    (combine : X → X → X)
    (base : (Ω → B) → (Ω → B) → ZMod p → X)
    (a : ℝ≥0) (ε : ℝ)
    (Uniform : (Ω → B × B) → Prop)
    (Independent : (Ω → B × B) → (Ω → C) → Prop)
    (Good : X → Prop)
    (splitError radius : ℕ → ℝ) : Prop where
  split :
    ∀ (U V : Ω → B) (Z : Ω → C),
      Uniform (fun ω => (U ω, V ω)) →
      Independent (fun ω => (U ω, V ω)) Z →
      ∀ (S : Finset (ZMod p)) (y : ZMod p → X),
        (∀ z ∈ S, Good (y z)) →
        dist
          (average S (fun z => combine (a • base U V z) (y z)))
          (combine (average S (fun z => a • base U V z)) (average S y))
          ≤ splitError S.card
  point :
    ∀ (U V : Ω → B),
      Uniform (fun ω => (U ω, V ω)) →
      ∀ (S : Finset (ZMod p)),
        2 * Real.exp ε ≤ (S.card : ℝ) * ((1 : ℝ≥0) : ℝ) →
        ∀ z : ZMod p,
          dist (average S (fun t => a • base U V t)) (a • base U V z)
            ≤ radius S.card

-- Project 11 · P.M16024 · lines 11–55
/--
Transport the two one-step distance estimates to an integer line.

`hlabel` identifies the integer family with its residue labels.
`hdown` identifies the lifted family with the scaled lower-level family.
The hypotheses `huniform` and `hindependent` express the corresponding
reduction laws for uniformity and independence.
-/
theorem line_average_distance
    (average : Finset (ZMod p) → (ZMod p → X) → X)
    (lineMean : (Fin k → X) → X)
    (combine : X → X → X)
    (base : (Ω → B) → (Ω → B) → ZMod p → X)
    (a : ℝ≥0) (ε : ℝ)
    (UniformHigh : (Ω → A × A) → Prop)
    (UniformLow : (Ω → B × B) → Prop)
    (IndependentHigh : (Ω → A × A) → (Ω → C) → Prop)
    (IndependentLow : (Ω → B × B) → (Ω → C) → Prop)
    (Good : X → Prop)
    (splitError radius : ℕ → ℝ)
    (step : LineStepEstimates average combine base a ε
      UniformLow IndependentLow Good splitError radius)
    (hreindex : Reindexes p k average lineMean)
    (reduce : A → B) (E₁ E₂ : Ω → A) (Z : Ω → C)
    (c : Fin k → ℤ) (y : Fin k → X) (x : ℤ → X)
    (lifted : ZMod p → X)
    (hk : 3 ≤ k) (hc : Function.Injective (label p c))
    (hε : 2 * Real.exp ε ≤ 3)
    (hE : UniformHigh (fun ω => (E₁ ω, E₂ ω)))
    (hi : IndependentHigh (fun ω => (E₁ ω, E₂ ω)) Z)
    (huniform :
      UniformHigh (fun ω => (E₁ ω, E₂ ω)) →
      UniformLow (fun ω => (reduce (E₁ ω), reduce (E₂ ω))))
    (hindependent :
      ∀ (F : Ω → B × B) (G : Ω → A × A),
        FactorsThrough F G →
        IndependentHigh G Z → IndependentLow F Z)
    (hy : ∀ i, Good (y i))
    (hlabel : ∀ t : ℤ, lifted (t : ZMod p) = x t)
    (hdown : lifted =
      fun z => a • base (reduce ∘ E₁) (reduce ∘ E₂) z)
    (s : ℤ) :
    dist
        (lineMean (fun i => combine (x (c i)) (y i)))
        (combine (lineMean (fun i => x (c i))) (lineMean y))
        ≤ splitError k ∧
      dist (lineMean (fun i => x (c i))) (x s) ≤ radius k := by
  classical
  let U : Ω → B := reduce ∘ E₁
  let V : Ω → B := reduce ∘ E₂
  let S : Finset (ZMod p) := support p c
  let extended : ZMod p → X := extend c y 0
  let scaled : ZMod p → X := fun z => a • base U V z
  have hU : UniformLow (fun ω => (U ω, V ω)) :=
    huniform hE
  have hI : IndependentLow (fun ω => (U ω, V ω)) Z :=
    hindependent _ _ (reduced_pair_factors reduce E₁ E₂) hi
  have hscaled : lifted = scaled := hdown
  have hx : ∀ t : ℤ, scaled (t : ZMod p) = x t := by
    intro t
    rw [← hscaled]
    exact hlabel t
  have hxline : ∀ i, scaled (label p c i) = x (c i) := by
    intro i
    exact hx (c i)
  have hext : ∀ i, extended (label p c i) = y i := by
    intro i
    exact extend_apply c hc y 0 i
  have hgood : ∀ z ∈ S, Good (extended z) :=
    extend_on_support c hc y 0 Good hy
  have hcard : S.card = k := card_support c hc
  have hmeanX :
      lineMean (fun i => x (c i)) = average S scaled :=
    average_of_labels average lineMean hreindex c hc scaled _ hxline
  have hmeanY : lineMean y = average S extended :=
    average_of_labels average lineMean hreindex c hc extended y hext
  have hmeanCombined :
      lineMean (fun i => combine (x (c i)) (y i)) =
        average S (fun z => combine (scaled z) (extended z)) := by
    refine average_of_labels average lineMean hreindex c hc
      (fun z => combine (scaled z) (extended z)) _ ?_
    intro i
    exact congrArg₂ combine (hxline i) (hext i)
  constructor
  · rw [hmeanCombined, hmeanX, hmeanY]
    have hsplit := step.split U V Z hU hI S extended hgood
    rw [hcard] at hsplit
    exact hsplit
  · have hthreshold :
        2 * Real.exp ε ≤ (S.card : ℝ) * ((1 : ℝ≥0) : ℝ) :=
      cardinality_threshold c hc hk ε hε
    have hpoint := step.point U V hU S hthreshold (s : ZMod p)
    rw [hcard] at hpoint
    rw [hmeanX, ← hx s]
    exact hpoint

end LineDistance

/-! ## Box initialization -/

namespace BoxInit

variable {Ω A G X : Type} {n : ℕ}

/-- A box input consists of `n` coordinate maps on the sample space. -/
abbrev Input (Ω A : Type) (n : ℕ) := Ω → Fin n → A

/-- Extract one coordinate of a box input. -/
def coordinate (E : Input Ω A n) (i : Fin n) : Ω → A :=
  fun ω => E ω i

/-- Extract the joint coordinate of two box inputs. -/
def coordinatePair (E E' : Input Ω A n) (i : Fin n) : Ω → A × A :=
  fun ω => (E ω i, E' ω i)

/-- Apply a sample-space transformation to a box input. -/
def transform (action : G → Ω → Ω) (g : G)
    (E : Input Ω A n) : Input Ω A n :=
  fun ω => E (action g ω)

theorem coordinate_transform (action : G → Ω → Ω) (g : G)
    (E : Input Ω A n) (i : Fin n) :
    coordinate (transform action g E) i = coordinate E i ∘ action g :=
  rfl

theorem coordinate_add [Add A] (E E' : Input Ω A n) (i : Fin n) :
    coordinate (E + E') i =
      fun ω => coordinate E i ω + coordinate E' i ω :=
  rfl

-- Project 11 · P.M48471 · lines 42–44
theorem shifted_coordinate_factors [Add A] (E E' : Input Ω A n)
    (i : Fin n) :
    FactorsThrough (coordinate (E + E') i) (coordinatePair E E' i) :=
  FactorsThrough.add (coordinate E i) (coordinate E' i)

-- Project 11 · P.M48471 · line 44
theorem original_coordinate_factors (E E' : Input Ω A n) (i : Fin n) :
    FactorsThrough (coordinate E i) (coordinatePair E E' i) :=
  FactorsThrough.fst (coordinate E i) (coordinate E' i)

/--
The filtration operations and the probabilistic laws used to assemble a
box. `aggregate` is the finite cone combination. `combine` is its binary
counterpart. `level j` is the lift from level `j` to the ambient level.

The predicates distinguish uniform inputs, uniform independent pairs,
and arbitrary independent auxiliary data.
-/
structure Calculus (Ω A G X : Type) (n : ℕ)
    [AddCommMonoid A] [MetricSpace X] [MetricCone X] where
  action : G → Ω → Ω
  move : G → X → X
  combine : X → X → X
  aggregate : (Fin n → X) → X
  level : ℕ → (Ω → A) → X
  reference : (Ω → A) → X
  boxReference : Input Ω A n → X
  Uniform : (Ω → A) → Prop
  Independent : (Ω → A) → (Ω → A) → Prop
  UniformBox : Input Ω A n → Prop
  JointBox : Input Ω A n → Input Ω A n → Prop
  AuxiliaryIndependent :
    {B : Type} → Input Ω A n → (Ω → B) → Prop
  move_smul :
    ∀ (g : G) (a : ℝ≥0) (x : X), move g (a • x) = a • move g x
  move_aggregate :
    ∀ (g : G) (f : Fin n → X),
      move g (aggregate f) = aggregate (fun i => move g (f i))
  smul_combine :
    ∀ (a : ℝ≥0) (x y : X),
      a • combine x y = combine (a • x) (a • y)
  uniform_coordinate :
    ∀ (E : Input Ω A n), UniformBox E →
      ∀ i, Uniform (coordinate E i)
  joint_coordinates :
    ∀ (E E' : Input Ω A n), JointBox E E' →
      ∀ i, Uniform (coordinate E i) ∧
        Uniform (coordinate E' i) ∧
        Independent (coordinate E i) (coordinate E' i)
  shift_uniform :
    ∀ (u t : Ω → A), Uniform u → Independent u t →
      Uniform (fun ω => u ω + t ω)
  shift_independent :
    ∀ (u t : Ω → A), Uniform u → Independent u t →
      Independent (fun ω => u ω + t ω) t
  auxiliary_mono :
    ∀ {B C : Type} (E : Input Ω A n) (f : Ω → B) (g : Ω → C),
      AuxiliaryIndependent E g →
      FactorsThrough f g →
      AuxiliaryIndependent E f
  level_equivariant :
    ∀ (j : ℕ), j ≤ n →
      ∀ (g : G) (u : Ω → A), Uniform u →
        level j (u ∘ action g) = move g (level j u)
  level_dominated :
    ∀ (j : ℕ), j ≤ n →
      ∀ (u t : Ω → A), Uniform u → Independent u t →
        combine (level j (fun ω => u ω + t ω)) (reference t) =
          combine (level j u) (reference t)
  reference_decomposition :
    ∀ (E E' : Input Ω A n), JointBox E E' →
      boxReference E' = aggregate (fun i => reference (coordinate E' i))
  split :
    ∀ (a : ℝ≥0) (E E' F : Input Ω A n), JointBox E E' →
      (∀ i, Uniform (coordinate F i) ∧
        Independent (coordinate F i) (coordinate E' i) ∧
        FactorsThrough (coordinate F i) (coordinatePair E E' i)) →
      combine
        (aggregate (fun i => a • level (n - i.val) (coordinate F i)))
        (a • aggregate (fun i => reference (coordinate E' i))) =
      aggregate (fun i =>
        combine (a • level (n - i.val) (coordinate F i))
          (a • reference (coordinate E' i)))

namespace Calculus

variable [AddCommMonoid A] [MetricSpace X] [MetricCone X]
variable (R : Calculus Ω A G X n)

/-- The scaled lift assigned to coordinate `i`. -/
def scaledLevel (a : ℝ≥0) (i : Fin n) (u : Ω → A) : X :=
  a • R.level (n - i.val) u

/-- The initial box formed from the scaled coordinate lifts. -/
def initial (a : ℝ≥0) (E : Input Ω A n) : X :=
  R.aggregate (fun i => R.scaledLevel a i (coordinate E i))

/-- Equivariance of a box family on uniform inputs. -/
def Equivariant (F : Input Ω A n → X) : Prop :=
  ∀ (g : G) (E : Input Ω A n), R.UniformBox E →
    F (transform R.action g E) = R.move g (F E)

/-- Cone domination expressed by invariance under an independent shift. -/
def Dominated (F H : Input Ω A n → X) : Prop :=
  ∀ (E E' : Input Ω A n), R.JointBox E E' →
    R.combine (F (E + E')) (H E') = R.combine (F E) (H E')

-- Project 11 · P.M48471 · lines 12–16
/-- The lifted level of a box coordinate is at most the ambient level. -/
theorem coordinate_level_le (i : Fin n) :
    n - i.val ≤ n :=
  Nat.sub_le n i.val

-- Project 11 · P.M48471 · lines 12–16
/-- Scaling preserves coordinate equivariance and cone domination. -/
theorem scaled_coordinate_properties (a : ℝ≥0) (i : Fin n) :
    (∀ (g : G) (u : Ω → A), R.Uniform u →
      R.scaledLevel a i (u ∘ R.action g) =
        R.move g (R.scaledLevel a i u)) ∧
    (∀ (u t : Ω → A), R.Uniform u → R.Independent u t →
      R.combine (R.scaledLevel a i (fun ω => u ω + t ω))
          (a • R.reference t) =
        R.combine (R.scaledLevel a i u) (a • R.reference t)) := by
  have hlevel : n - i.val ≤ n := coordinate_level_le i
  constructor
  · intro g u hu
    unfold scaledLevel
    rw [R.move_smul, R.level_equivariant _ hlevel g u hu]
  · intro u t hu hind
    unfold scaledLevel
    rw [← R.smul_combine, ← R.smul_combine,
      R.level_dominated _ hlevel u t hu hind]

-- Project 11 · P.M48471 · lines 18–20
/-- The initial box is equivariant. -/
theorem box_equivariant (a : ℝ≥0) :
    R.Equivariant (R.initial a) := by
  intro g E hE
  unfold initial
  rw [R.move_aggregate]
  apply congrArg R.aggregate
  funext i
  rw [coordinate_transform]
  exact (R.scaled_coordinate_properties a i).1 g _
    (R.uniform_coordinate E hE i)

-- Project 11 · P.M48471 · lines 24–29
/-- Independent translation preserves the required coordinate laws. -/
theorem shifted_coordinate_properties (E E' : Input Ω A n)
    (hE : R.JointBox E E') (i : Fin n) :
    R.Uniform (coordinate (E + E') i) ∧
      R.Independent (coordinate (E + E') i) (coordinate E' i) ∧
      FactorsThrough (coordinate (E + E') i) (coordinatePair E E' i) := by
  obtain ⟨hu, _, hind⟩ := R.joint_coordinates E E' hE i
  exact ⟨R.shift_uniform _ _ hu hind,
    R.shift_independent _ _ hu hind,
    shifted_coordinate_factors E E' i⟩

-- Project 11 · P.M48471 · lines 32–41
/-- Split a box combination into its coordinate combinations. -/
theorem split_initial (a : ℝ≥0) (E E' F : Input Ω A n)
    (hE : R.JointBox E E')
    (hF : ∀ i, R.Uniform (coordinate F i) ∧
      R.Independent (coordinate F i) (coordinate E' i) ∧
      FactorsThrough (coordinate F i) (coordinatePair E E' i)) :
    R.combine (R.initial a F)
        (a • R.aggregate (fun i => R.reference (coordinate E' i))) =
      R.aggregate (fun i =>
        R.combine (R.scaledLevel a i (coordinate F i))
          (a • R.reference (coordinate E' i))) := by
  exact R.split a E E' F hE hF

-- Project 11 · P.M48471 · lines 22–45
/-- The scaled reference cone dominates the initial box. -/
theorem box_dominated (a : ℝ≥0) :
    R.Dominated (R.initial a) (fun E => a • R.boxReference E) := by
  intro E E' hE
  have horiginal :
      ∀ i, R.Uniform (coordinate E i) ∧
        R.Independent (coordinate E i) (coordinate E' i) ∧
        FactorsThrough (coordinate E i) (coordinatePair E E' i) := by
    intro i
    obtain ⟨hu, _, hind⟩ := R.joint_coordinates E E' hE i
    exact ⟨hu, hind, original_coordinate_factors E E' i⟩
  have hshifted :
      ∀ i, R.Uniform (coordinate (E + E') i) ∧
        R.Independent (coordinate (E + E') i) (coordinate E' i) ∧
        FactorsThrough (coordinate (E + E') i) (coordinatePair E E' i) :=
    R.shifted_coordinate_properties E E' hE
  change R.combine (R.initial a (E + E')) (a • R.boxReference E') =
    R.combine (R.initial a E) (a • R.boxReference E')
  rw [R.reference_decomposition E E' hE,
    R.split_initial a E E' (E + E') hE hshifted,
    R.split_initial a E E' E hE horiginal]
  apply congrArg R.aggregate
  funext i
  obtain ⟨hu, _, hind⟩ := R.joint_coordinates E E' hE i
  rw [coordinate_add]
  exact (R.scaled_coordinate_properties a i).2 _ _ hu hind

/--
The shift principle for an equivariant dominated family.

The source applies this principle to an arbitrary function of independent
auxiliary data. Its proof belongs to the ambient filtration calculus.
-/
def ShiftPrinciple : Prop :=
  ∀ (F H : Input Ω A n → X), R.Equivariant F → R.Dominated F H →
    ∀ {B : Type} (E : Input Ω A n) (Y : Ω → B),
      R.UniformBox E → R.AuxiliaryIndependent E Y →
      ∀ φ : B → Fin n → A,
        R.combine (F (fun ω => E ω + φ (Y ω))) (H (fun ω => φ (Y ω))) =
          R.combine (F E) (H (fun ω => φ (Y ω)))

-- Project 11 · P.M48471 · lines 55–57
/-- The initial box has zero shift error for independent auxiliary data. -/
theorem initial_shift_distance (a : ℝ≥0) (hshift : R.ShiftPrinciple)
    {B : Type} (E : Input Ω A n) (Y : Ω → B)
    (hE : R.UniformBox E) (hind : R.AuxiliaryIndependent E Y)
    (φ : B → Fin n → A) :
    dist
      (R.combine (R.initial a (fun ω => E ω + φ (Y ω)))
        (a • R.boxReference (fun ω => φ (Y ω))))
      (R.combine (R.initial a E)
        (a • R.boxReference (fun ω => φ (Y ω)))) = 0 := by
  apply dist_eq_zero.mpr
  exact hshift (R.initial a) (fun F => a • R.boxReference F)
    (R.box_equivariant a) (R.box_dominated a) E Y hE hind φ

end Calculus

/-! ## Channel coordinates and the initial witness -/

section Channel

variable {ι : Type} {m : ι → ℕ} {q : Fin n → ℕ}

/-- The coordinates of a sample restricted to a set of names. -/
def restrictedSample (sample : Ω → (j : ι) → ZMod (m j))
    (I : Set ι) (ω : Ω) : (j : I) → ZMod (m j.val) :=
  fun j => sample ω j.val

/-- Read the named coordinates and reduce them to the channel moduli. -/
def channelSample [∀ j, NeZero (m j)]
    (sample : Ω → (j : ι) → ZMod (m j))
    (name : Fin n → ι) (q : Fin n → ℕ) (ω : Ω) :
    (i : Fin n) → ZMod (q i) :=
  fun i => ((sample ω (name i)).val : ZMod (q i))

-- Project 11 · P.M48471 · lines 51–54
/-- Every channel coordinate depends only on its specified name. -/
theorem channel_factors [∀ j, NeZero (m j)]
    (sample : Ω → (j : ι) → ZMod (m j))
    (name : Fin n → ι) (q : Fin n → ℕ)
    (I : Set ι) (hI : ∀ i, name i ∈ I) :
    FactorsThrough (channelSample sample name q) (restrictedSample sample I) := by
  intro ω ω' e
  funext i
  have hi : sample ω (name i) = sample ω' (name i) :=
    congrFun e ⟨name i, hI i⟩
  change ((sample ω (name i)).val : ZMod (q i)) =
    ((sample ω' (name i)).val : ZMod (q i))
  rw [hi]

/-- Convert the channel representatives to the ambient residue ring. -/
def channelShift (p : ℕ) (q : Fin n → ℕ) [∀ i, NeZero (q i)]
    (z : (i : Fin n) → ZMod (q i)) : Fin n → ZMod (p ^ n) :=
  fun i => (((z i).val : ℤ) : ZMod (p ^ n))

-- Project 11 · P.M48471 · lines 49–57
/--
Initialize the box with the independent channel shift.

The channel factors through the restricted sample. Independence therefore
passes to the channel. Equivariance and cone domination then give the
initial distance bound with error zero.
-/
theorem initialize_box
    {p : ℕ} [NeZero p]
    [MetricSpace X] [MetricCone X]
    [∀ j, NeZero (m j)] [∀ i, NeZero (q i)]
    (R : Calculus Ω (ZMod (p ^ n)) G X n)
    (a : ℝ≥0) (hshift : R.ShiftPrinciple)
    (sample : Ω → (j : ι) → ZMod (m j))
    (name : Fin n → ι)
    (I : Set ι) (hI : ∀ i, name i ∈ I)
    (E : Input Ω (ZMod (p ^ n)) n)
    (hE : R.UniformBox E)
    (hind : R.AuxiliaryIndependent E (restrictedSample sample I)) :
    dist
      (R.combine
        (R.initial a
          (fun ω => E ω + channelShift p q (channelSample sample name q ω)))
        (a • R.boxReference
          (fun ω => channelShift p q (channelSample sample name q ω))))
      (R.combine
        (R.initial a E)
        (a • R.boxReference
          (fun ω => channelShift p q (channelSample sample name q ω)))) ≤ 0 := by
  have hnames :
      FactorsThrough (channelSample sample name q) (restrictedSample sample I) :=
    channel_factors sample name q I hI
  have hchannel :
      R.AuxiliaryIndependent E (channelSample sample name q) :=
    R.auxiliary_mono E _ _ hind hnames
  exact (R.initial_shift_distance a hshift E
    (channelSample sample name q) hE hchannel (channelShift p q)).le

end Channel

end BoxInit

end RationalAbcReading.Lifts
