import RationalAbc.LocalEstimate.AxisWindows
import RationalAbc.LocalEstimate.JetCovariance
import RationalAbc.LocalEstimate.LetterDefects

/-!
# Comparing two slopes whose parameters add to one

We adapt P.M11445:51–85 and P.M82057:22–30 with explicit inputs.
The matrix sending t to 1 − t exchanges the finite nodes and fixes
infinity. In the frame action the sign change acts first, then the
shear. Reflecting the first estimate
makes the two interpolants agree, leaving two errors of size 3 / p^D.
The window bound supplies periodicity independently for each pair.
A change of coordinates then covers every unit slope.

Given a weighted frame, motionOfWindows assumes jet limits, the
integral step formula, the four-point probe, three-node compatibility,
equivariance of three-node interpolation at all queries (P.M87166:54–61)
and the error bound with constant 3 (P.M54925:89–110). Covariance
under changes of parameter follows from the jet limits.
-/

noncomputable section
open Filter Matrix RationalAbcReading.Lifts RationalAbcReading.Lifts.MetricCone
open RationalAbcReading.Preliminary.Exchange
open RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation
open scoped OnePoint
namespace RationalAbcReading.LocalGeometry.LinearSystems.Coordinates.GaussianGrid
open BlockSubmodule ValuedSpace OppositePair PeriodTests

variable {p m : ℕ} [Fact p.Prime] {Ω : ValuedSpace.{0} (PrimeFieldClosure p)}
    {κ : ℝ} {Y : Type} [MetricSpace Y] [MetricCone Y]
    (J : ProjectiveInterpolation (PrimeFieldClosure p) (LatticeFiltration (Ω.Sub Unit)) Y)
    (X : WeightedFrame m Ω κ (interpolationOperations J))

namespace FrameOperations

/-- P.M54925:89–110, used at both parameters in P.M11445:79–81. -/
def TwistedEstimate (ops : FrameOperations Ω) : Prop :=
  ∀ {N : OppositePair Ω} {y : Ω.UnitFiltration}, (∀ c, N.up.distribution {c} = 0) →
    ops.triple N.up y N.down (1 : PrimeFieldClosure p) = y →
    ∀ (D : ℕ) (t : (PrimeFieldClosure p)ˣ),
      StepError (ops.triple N.up y N.down ((t : PrimeFieldClosure p) ^ p ^ D : PrimeFieldClosure p))
        (unitAction (N.torus p D t)⁻¹ • y) (3 / (p : ℝ) ^ D)

end FrameOperations

/-- Equivariance for the action on filtrations in the given frame. -/
def WeightedFrame.TripleEquivariance {ops : FrameOperations Ω} (F : WeightedFrame m Ω κ ops) : Prop :=
  ∀ (g : BlockFrame p m) (a b c : Ω.UnitFiltration) (s : OnePoint (PrimeFieldClosure p)),
    F.actionHom g • ops.triple a b c s =
      ops.triple (F.actionHom g • a) (F.actionHom g • b) (F.actionHom g • c) s

variable [DecidableEq (PrimeFieldClosure p)] [DecidableEq (OnePoint (PrimeFieldClosure p))]
    (limits : J.HasJetLimits (M := Ω) ⊥ id p (inverseFrobenius (PrimeFieldClosure p) p))
    (integral : J.IntegralJetSteps) (four : J.FourPointProbe)
    (laws : (interpolationOperations J).TripleCompatibility)
    (equivariant : X.TripleEquivariance)
    (approximation : (interpolationOperations J).TwistedEstimate)

namespace TwoCoordinates

include limits in
theorem swap_triple (x y z : Ω.UnitFiltration) (s : PrimeFieldClosure p) :
    (interpolationOperations J).triple y x z (1 - s : PrimeFieldClosure p) =
      (interpolationOperations J).triple x y z s := by
  let γ : GL (Fin 2) (PrimeFieldClosure p) := Matrix.GeneralLinearGroup.mkOfDetNeZero !![-1, 1; 0, 1] (by simp)
  have fin : ∀ t : PrimeFieldClosure p, γ • (t : OnePoint (PrimeFieldClosure p)) = (1 - t : PrimeFieldClosure p) :=
    fun t => by simp [γ, OnePoint.smul_some_eq_ite, neg_add_eq_sub]
  have e₀ : γ • ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) = (1 : PrimeFieldClosure p) := by rw [fin, sub_zero]
  have e₁ : γ • ((1 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) = (0 : PrimeFieldClosure p) := by rw [fin, sub_self]
  have e : γ • (∞ : OnePoint (PrimeFieldClosure p)) = ∞ := by simp [γ, OnePoint.smul_infty_eq_ite]
  have nodes : (threeNodes p).image (γ • ·) = threeNodes p := by
    ext v
    simp only [Finset.mem_image, threeNodes, Finset.mem_insert, Finset.mem_singleton,
      or_and_right, exists_or, exists_eq_left, e₀, e₁, e]
    tauto
  change J.interpolate (threeNodes p) (atThreeNodes y x z) (1 - s : PrimeFieldClosure p) =
    J.interpolate (threeNodes p) (atThreeNodes x y z) s
  rw [← limits.projectiveCovariance _ (atThreeNodes x y z) s γ, nodes, fin]
  apply J.interpolate_congr
  intro v hv
  simp only [threeNodes, Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl
  · rw [inv_smul_eq_iff.2 e₁.symm]
    simp [atThreeNodes]
  · rw [inv_smul_eq_iff.2 e₀.symm]
    simp [atThreeNodes]
  · rw [inv_smul_eq_iff.2 e.symm]
    simp [atThreeNodes]

variable {a b : ℕ} (h : a ≠ b)
include h

include limits equivariant in
theorem line_reflection (s : PrimeFieldClosure p) :
    X.actionHom (reflectSlope p m a b) • lineEvaluation X a b s =
      lineEvaluation X a b (1 - s : PrimeFieldClosure p) := by
  obtain ⟨g, h₀, h₁⟩ := exists_frame_two_coordinates (p := p) (m := m) h
  have eq := congrArg (J.evaluate ((1 - s : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p))) (X.laws.base g)
  simp only [twistedPlane_eq h₀ h₁, h₀, h₁] at eq
  rw [lineEvaluation, equivariant, slopeSpan, X.action_assign _ (vectorSpan_admissible _),
    X.action_assign _ (vectorSpan_admissible _), X.action_assign _ (.inl (twoLevelSpan_fg 0 1)),
    frameImage_span, frameImage_span, reflectSlope_image_one h, reflectSlope_left h,
    reflectSlope_right h, vectorSpan_neg, ← swap_triple J limits]
  exact eq.symm

include limits laws equivariant in
theorem axis_reflection (s : PrimeFieldClosure p) :
    X.actionHom (reflectSlope p m a b) • axisEvaluation X a b s =
      axisEvaluation X a b (1 - s : PrimeFieldClosure p) := by
  have fix := X.transport_weightPair (reflectSlope_preserves_pair (p := p) (m := m) h)
  have up : X.actionHom (reflectSlope p m a b) • (planePair X a b).up = (planePair X a b).up :=
    congrArg OppositePair.up fix
  have down : X.actionHom (reflectSlope p m a b) • (planePair X a b).down = (planePair X a b).down :=
    congrArg OppositePair.down fix
  have cancels := valuePreservingAutos.cancelsOnSteps_smul (X.actionHom (reflectSlope p m a b))
    (planePair_cancels_evaluation X h laws s)
  rw [up, down] at cancels
  refine (planePair X a b).opposite.box_right_injective cancels (planePair_cancels_evaluation X h laws _) ?_
  rw [← lineEvaluation_eq_shift X h laws, ← line_reflection J X limits equivariant h,
    lineEvaluation_eq_shift X h laws, valuePreservingAutos.smul_box, up]

theorem reflection_action (D : ℕ) (t : (PrimeFieldClosure p)ˣ) :
    X.actionHom (reflectSlope p m a b) • unitAction ((X.singlePair a).torus p D t)⁻¹ • slopeSpan X a b 1 =
      X.actionHom (BlockFrame.shear a (basisVector b)) • unitAction ((X.singlePair a).torus p D t)⁻¹ •
        slopeSpan X a b (-1) := by
  have fix : X.transport (scaleCoordinate b (-1)) (X.singlePair a) = X.singlePair a :=
    X.transport_weightPair (scaleCoordinate_preserves_weights _ b _)
  rw [reflectSlope, map_mul, mul_smul, AxisLift.action_inverse_torus, fix, slopeSpan,
    X.action_assign _ (.inl (twoLevelSpan_fg 0 1)), scaleCoordinate_image h, one_mul,
    Units.val_neg, Units.val_one] <;> rfl

include limits laws equivariant approximation in
theorem two_slope_bound (D : ℕ) {σ τ : (PrimeFieldClosure p)ˣ}
    (e : (σ : PrimeFieldClosure p) + τ = 1) :
    StepError (X.actionHom (BlockFrame.shear a (basisVector b)) • X.slopeTest 0 a b (-1) D σ)
      (X.slopeTest 0 a b 1 D τ) (6 / (p : ℝ) ^ D) := by
  have pow : 1 - (σ : PrimeFieldClosure p) ^ p ^ D = (τ : PrimeFieldClosure p) ^ p ^ D := by
    rw [sub_eq_iff_eq_add', ← add_pow_char_pow, e, one_pow]
  have estimate (t : (PrimeFieldClosure p)ˣ) :
      StepError (axisEvaluation X a b ((t : PrimeFieldClosure p) ^ p ^ D : PrimeFieldClosure p))
        (unitAction ((X.singlePair a).torus p D t)⁻¹ • slopeSpan X a b 1) (3 / (p : ℝ) ^ D) :=
    approximation (singlePair_no_atoms X a) (axisEvaluation_one X h laws) D t
  have left := (estimate σ).smul (X.actionHom (reflectSlope p m a b))
  rw [axis_reflection J X limits laws equivariant h, reflection_action J X h, pow] at left
  have both := left.symm.trans (estimate τ)
  rw [← add_div, show (3 : ℝ) + 3 = 6 by norm_num] at both
  exact both

end TwoCoordinates

namespace WeightedFrame
open TwoCoordinates

include limits integral four laws in
theorem regularSlopes_of_windows : X.RegularSlopes := by
  intro a b h s hs
  obtain ⟨u, rfl⟩ := hs
  have input := AxisWindows.binomial_bound J (X.singlePair a) (slopeSpan X a b 1)
    limits integral four (axisEvaluation_one X h laws) (singlePair_no_atoms X a)
  have one : X.RegularAt (Finsupp.single a 1) (twoLevelSpan 0 a b 1) :=
    ⟨1, .of_forall fun D _ => periodicBound_of_binomial p (N := X.singlePair a)
      (y := slopeSpan X a b 1) input D⟩
  have mapped := one.map (scaleCoordinate_preserves_weights u b _) (.inl (twoLevelSpan_fg 0 1))
  rwa [scaleCoordinate_image h, one_mul] at mapped

include limits laws equivariant approximation in
theorem baseComparison_of_reflection : X.BaseComparison :=
  fun h => ⟨6, .of_forall fun D q => two_slope_bound J X limits laws equivariant approximation h D q.2⟩

/-- The conditional block action with no further assumptions on word products. -/
def motionOfWindows
    (jet : J.HasJetLimits (M := Ω) ⊥ id p (inverseFrobenius (PrimeFieldClosure p) p))
    (steps : J.IntegralJetSteps) (probe : J.FourPointProbe)
    (compat : (interpolationOperations J).TripleCompatibility)
    (act : X.TripleEquivariance) (error : (interpolationOperations J).TwistedEstimate) :
    SlotTransport.BlockMotion (spectralCharacters Ω) m :=
  X.motionOfSlopes (X.regularSlopes_of_windows J jet steps probe compat)
    (X.baseComparison_of_reflection J jet compat act error)

end WeightedFrame
end RationalAbcReading.LocalGeometry.LinearSystems.Coordinates.GaussianGrid
end
