import Mathlib.Topology.Compactification.OnePoint.Basic
import RationalAbc.LocalEstimate.FrameSplitting
import RationalAbc.LocalEstimate.DyadicLimits

/-!
# The block data needed by a coordinate projection

For P.M22993 we retain the modularity and pairing formulas in P.M30832:62–70
and the action and equivariance at lines 82 and 85. We use neither the
additional laws at lines 72–79 nor the extension at lines 86–89.

Let A be finitely generated and B contain a tail, with A and B complementary.
Their filtrations are opposite by disjoint additivity and normalization at ⊤.
When N splits over A and B, P.M00706:318–331 gives two index identities.
Use the first when N is finitely generated and the second when it contains
a tail. Both give the inner product cancellation used in P.M22993.
-/

noncomputable section
open RationalAbcReading.Lifts
open MetricCone
namespace RationalAbcReading.LocalGeometry.LinearSystems.Coordinates.GaussianGrid
open BlockSubmodule ValuedSpace SlotTransport

variable {p m : ℕ}

abbrev vectorSpan (v : BlockVector p m) : BlockSubmodule p m := Submodule.span _ {v}

variable [Fact p.Prime] {Ω : ValuedSpace.{0} (PrimeFieldClosure p)} {κ : ℝ}

/-- The action, assignment and equivariance of P.M30832:81–85 with the block laws at lines 62–70. -/
structure FrameSystem (m : ℕ) (Ω : ValuedSpace.{0} (PrimeFieldClosure p)) (κ : ℝ) where
  assign : BlockSubmodule p m → Ω.UnitFiltration
  laws : BlockLaws m κ assign
  action : BlockLaws.FrameAction assign

namespace FrameSystem
variable (X : FrameSystem m Ω κ)
  {A B N : BlockSubmodule p m}

-- P.M12741:17–26 and P.M92575:59–63
def complementaryPair (ha : A.FG) (hb : ContainsTail B) (c : IsCompl A B) : OppositePair Ω :=
  ⟨X.assign A, X.assign B, by
    rw [LatticeFiltration.IsOpposite, X.laws.sum_of_disjoint (.inl ha) (.inr hb) c.disjoint,
      c.sup_eq_top, X.laws.top]⟩

theorem cancels_of_split (ha : A.FG) (hb : ContainsTail B) (c : IsCompl A B) (hn : Admissible N)
    (e : N = N ⊓ A ⊔ N ⊓ B) : (X.complementaryPair ha hb c).CancelsOnSteps (X.assign N) := by
  refine ((X.complementaryPair ha hb c).opposite.cancelsOnSteps_iff _).2 ?_
  change coneInner (X.assign N) (X.assign A) + coneInner (X.assign N) (X.assign B) = 0
  obtain ⟨e₁, e₂⟩ := logIndex_split c e
  rcases hn with hn | hn
  · rw [X.laws.finite N A hn ha, X.laws.mixed N B hn hb, e₁, add_neg_cancel]
  · rw [coneInner_comm, X.laws.mixed A N ha hn, X.laws.tails N B hn hb, e₂, neg_add_cancel]

theorem assign_sup {N' : BlockSubmodule p m} (h : Admissible N) (h' : Admissible N')
    (d : Disjoint N N') : X.assign (N ⊔ N') = X.assign N ⊞₂ X.assign N' :=
  (X.laws.sum_of_disjoint h h' d).symm

def coordinatePair (i : ℕ) : OppositePair Ω :=
  ⟨_, _, X.laws.coordinate_opposite i⟩

abbrev linePair (v : BlockVector p m) : OppositePair Ω := X.laws.perturbedPair v

-- P.M92575:66–74. Both distributions are the reflected distribution
-- of the common opposite hyperplane. Then line_distribution uses e₀ + eₐ when a ≠ 0.
private theorem same_distribution {a : ℕ} {v w : BlockVector p m} (hv : v a = 1) (hw : w a = 1) :
    (X.assign (vectorSpan v)).distribution = (X.assign (vectorSpan w)).distribution := by
  have opposite := fun {u : BlockVector p m} (h : u a = 1) =>
    (X.complementaryPair (Submodule.fg_span_singleton u) (tail_hyperplane p m a)
      (BlockSupport.isCompl_of_coord_one h)).opposite
  exact (opposite hv).symm.distribution.trans (opposite hw).symm.distribution.symm

theorem line_distribution {a : ℕ} {v : BlockVector p m} (h : v a = 1) :
    (X.assign (vectorSpan v)).distribution = (X.assign (vectorSpan (basisVector 0))).distribution := by
  rcases eq_or_ne a 0 with rfl | ne
  · exact X.same_distribution h (by simp [basisVector])
  · exact (X.same_distribution (w := basisVector 0 + basisVector a) h (by simp [basisVector, ne, ne.symm])).trans
      (X.same_distribution (a := 0) (by simp [basisVector, ne, ne.symm]) (by simp [basisVector]))

-- P.M92575:162
theorem linePair_zero : X.linePair 0 = X.coordinatePair 0 := by
  apply OppositePair.ext
  · change X.assign (.span _ {basisVector 0 + (0 : BlockVector p m).erase 0}) =
      X.assign (.span _ {basisVector 0})
    rw [Finsupp.erase_zero, add_zero]
  · rfl

-- P.M92575:253–254. A submodule in the hyperplane splits over the pair.
theorem line_cancels (v : BlockVector p m) (hn : Admissible N) (le : N ≤ hyperplane p m 0) :
    (X.linePair v).CancelsOnSteps (X.assign N) := by
  refine X.cancels_of_split (Submodule.fg_span_singleton _) (tail_hyperplane _ _ _)
    (erased_complement v) hn ?_
  exact le_antisymm (le_sup_of_le_right (le_inf le_rfl le)) (sup_le inf_le_left inf_le_left)

-- P.M92575:49–51
def actionHom := lengthActionHom X.action.act

def transport (g : BlockFrame p m) (n : OppositePair Ω) : OppositePair Ω :=
  SlotTransport.pair (X.action.act.preservesLength g) n

theorem equivariant (g : BlockFrame p m) (hn : Admissible N) :
    X.actionHom g • X.assign N = X.assign (BlockFrame.image g N) :=
  X.action.equivariant g N hn

-- P.M92575:242–252
theorem transport_linePair {g : BlockFrame p m}
    (h : BlockFrame.image g (hyperplane p m 0) = hyperplane p m 0)
    {u : BlockVector p m} (hu : g.1 (basisVector 0) = basisVector 0 + u.erase 0)
    (v : BlockVector p m) : X.transport g (X.linePair v) = X.linePair (u + g.1 (v.erase 0)) := by
  have off : g.1 (v.erase 0) 0 = 0 :=
    BlockSupport.mem_hyperplane.1 (h.le (Submodule.mem_map_of_mem (BlockSupport.mem_hyperplane.2 Finsupp.erase_same)))
  have e : g.1 (basisVector 0 + v.erase 0) = basisVector 0 + (u + g.1 (v.erase 0)).erase 0 := by
    rw [map_add, hu, Finsupp.erase_add, Finsupp.erase_of_notMem_support (f := g.1 _) (by simpa using off), add_assoc]
  apply OppositePair.ext
  · refine (X.action.equivariant g _ (.inl (Submodule.fg_span_singleton _))).trans (congrArg X.assign ?_)
    rw [BlockFrame.image, Submodule.map_span, Set.image_singleton]
    exact congrArg vectorSpan e
  · exact (X.action.equivariant g _ (.inr (tail_hyperplane _ _ _))).trans (congrArg X.assign h)

-- P.M39982:16–19 and P.M30984:16–17
open Classical in
def letterAt (a : ℕ) (u : BlockVector p m) (D : ℕ) (t : PrimeFieldClosure p) :
    valuePreservingAutos (Ω.Sub Unit) :=
  if h : t = 0 then 1 else
    unitAction ((X.coordinatePair a).torus p D (Units.mk0 t h))⁻¹ *
      X.actionHom (BlockFrame.shear a u) * unitAction ((X.coordinatePair a).torus p D (Units.mk0 t h))

def wordAction (D : ℕ) (w : List (BlockVector p m × PrimeFieldClosure p)) :=
  (w.map fun l => X.letterAt 0 l.1 D l.2).prod

def wordOrbit (D : ℕ) (w : List (BlockVector p m × PrimeFieldClosure p)) :=
  X.wordAction D w • X.assign (vectorSpan (basisVector 0))

end FrameSystem
end RationalAbcReading.LocalGeometry.LinearSystems.Coordinates.GaussianGrid
