import RationalAbc.LocalEstimate.TwoCoordinates

/-!
# The slope-one span is fixed at the middle node

Archive P.M11445:14–49. A two-coordinate plane gives a pair P. Its upper
filtration is the value assigned to the plane. Adding that filtration to
the lower filtration of the first coordinate pair gives the value on the
second coordinate line, by the modular identity for the frame.

In P.M87166:43–44, shift adds the same upper filtration at infinity and
at the output. At node one the residue law identifies that new output.
The cancels law supplies the side condition for removing the common
summand with box_right_injective. Both interpolation laws are explicit inputs.
-/

noncomputable section
open RationalAbcReading.Lifts
open MetricCone
namespace RationalAbcReading.LocalGeometry.LinearSystems.Coordinates.GaussianGrid
open BlockSubmodule

variable {p m : ℕ} [Fact p.Prime] {Ω : ValuedSpace.{0} (PrimeFieldClosure p)}
    {κ : ℝ} {ops : FrameOperations Ω}

namespace FrameOperations

/-- The three-node evaluation of P.M87166:19. -/
abbrev triple (ops : FrameOperations Ω) (a b c : Ω.UnitFiltration)
    (s : OnePoint (PrimeFieldClosure p)) : Ω.UnitFiltration :=
  ops.evaluate (threeNodes p) (atThreeNodes a b c) s

/-- Exactly the two properties used here from P.M87166:43–44. -/
structure TripleCompatibility (ops : FrameOperations Ω) : Prop where
  cancels : ∀ {a b c : Ω.UnitFiltration} {N : OppositePair Ω},
    N.CancelsOnSteps a → N.CancelsOnSteps b → N.CancelsOnSteps c →
    ∀ s, N.CancelsOnSteps (ops.triple a b c s)
  shift : ∀ {a b c : Ω.UnitFiltration} {N : OppositePair Ω},
    N.CancelsOnSteps a → N.CancelsOnSteps b → N.CancelsOnSteps c →
    ∀ s, ops.triple a b (c ⊞₂ N.up) s = ops.triple a b c s ⊞₂ N.up

end FrameOperations

namespace TwoCoordinates
variable (X : WeightedFrame m Ω κ ops) {a b : ℕ} (h : a ≠ b)

abbrev planePair (a b : ℕ) : OppositePair Ω := X.weightPair (pairWeight a b)
abbrev slopeSpan (a b : ℕ) (s : ZMod (p ^ (m + 1))) : Ω.UnitFiltration := X.assign (twoLevelSpan 0 a b s)
abbrev axisEvaluation (a b : ℕ) (s : OnePoint (PrimeFieldClosure p)) : Ω.UnitFiltration := ops.triple (X.singlePair a).up (slopeSpan X a b 1) (X.singlePair a).down s
abbrev lineEvaluation (a b : ℕ) (s : OnePoint (PrimeFieldClosure p)) : Ω.UnitFiltration := ops.triple (X.assign (vectorSpan (basisVector a))) (slopeSpan X a b 1) (X.assign (vectorSpan (basisVector b))) s

omit [Fact p.Prime] in
theorem vectorSpan_admissible (v : BlockVector p m) : Admissible (vectorSpan v) := .inl (Submodule.fg_span_singleton v)
theorem singlePair_no_atoms (a : ℕ) (c : ℝ) : (X.singlePair a).up.distribution {c} = 0 := by
  rw [X.singlePair_up, X.line_distribution (a := a) Finsupp.single_eq_same, X.basis_distribution_no_atoms]

include h
theorem planePair_up : (planePair X a b).up = X.assign (.span _ {basisVector a, basisVector b}) := by rw [(X.weightPair_zero_one _ (pairWeight_apply h)).1, weightSpace_pair_one h]
theorem planePair_cancels_slope (s : ZMod (p ^ (m + 1))) : (planePair X a b).CancelsOnSteps (slopeSpan X a b s) :=
  X.cancels_of_graded (.inl (twoLevelSpan_fg 0 s)) (gradedBy_of_le_weightSpace ((twoLevelSpan_le_plane 0 s).trans (weightSpace_pair_one h).ge))
theorem planePair_cancels_evaluation (laws : ops.TripleCompatibility) (s : OnePoint (PrimeFieldClosure p)) : (planePair X a b).CancelsOnSteps (axisEvaluation X a b s) :=
  laws.cancels (X.weightPair_cancels _ _).1 (planePair_cancels_slope X h 1) (X.weightPair_cancels _ _).2 s

theorem down_box_plane : (X.singlePair a).down ⊞₂ (planePair X a b).up = X.assign (vectorSpan (basisVector b)) := by
  rw [X.singlePair_down, planePair_up X h, X.laws.modular _ _ (.inr (BlockSupport.hyperplane_containsTail a)) (.inl (plane_fg _ _)), show hyperplane p m a = frameHyperplane 1 a from rfl, hyperplane_sup_plane, hyperplane_inf_plane h,
    X.laws.top, box_comm, box_zero]

theorem lineEvaluation_eq_shift (laws : ops.TripleCompatibility) (s : OnePoint (PrimeFieldClosure p)) : lineEvaluation X a b s = axisEvaluation X a b s ⊞₂ (planePair X a b).up := by
  rw [lineEvaluation, ← down_box_plane X h, ← X.singlePair_up]
  exact laws.shift (X.weightPair_cancels _ _).1 (planePair_cancels_slope X h 1) (X.weightPair_cancels _ _).2 s

theorem lineEvaluation_one : lineEvaluation X a b (1 : PrimeFieldClosure p) = slopeSpan X a b 1 ⊞₂ (planePair X a b).up := by
  obtain ⟨g, h₀, h₁⟩ := exists_frame_two_coordinates (p := p) (m := m) h
  have fib := X.laws.residue g 1
  rw [twistedPlane_eq h₀ h₁, twistedPlane_eq h₀ h₁, h₀, h₁, ZMod.val_one, Nat.cast_one, box_comm, ← planePair_up X h] at fib
  have one : primeFrameNode p ((1 : ZMod p) : OnePoint (ZMod p)) = (1 : PrimeFieldClosure p) :=
    congrArg OnePoint.some (map_one (algebraMap (ZMod p) (PrimeFieldClosure p)))
  rwa [one] at fib

theorem axisEvaluation_one (laws : ops.TripleCompatibility) : axisEvaluation X a b (1 : PrimeFieldClosure p) = slopeSpan X a b 1 :=
  (planePair X a b).opposite.box_right_injective (planePair_cancels_evaluation X h laws _) (planePair_cancels_slope X h 1) ((lineEvaluation_eq_shift X h laws _).symm.trans (lineEvaluation_one X h))

end TwoCoordinates
end RationalAbcReading.LocalGeometry.LinearSystems.Coordinates.GaussianGrid
end
