import RationalAbc.LocalEstimate.AxisError
import RationalAbc.LocalEstimate.FiltrationIndicators

/-!
# Adding three threshold changes

We prove monotonicity under threshold shifts (P.M45267:88–96).
The data a, b, c sit at 0, 1, ∞ respectively. A constant filtration
and its negative form an opposite pair that cancels on every step.
Thus the compatibility law moves a constant shift at ∞ to the
output. Projective covariance cycles the nodes, giving the same
argument at 0 and 1. Each contribution is counted exactly once.

Projective covariance and step monotonicity follow from jet limits.
AxisCompatibility supplies the other input, TripleCompatibility,
also used by TwoCoordinates.axisEvaluation_one in ThreeNodeAxis.
-/

noncomputable section
open Matrix RationalAbcReading.Lifts RationalAbcReading.Lifts.MetricCone
open RationalAbcReading.Preliminary.Exchange
open RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation
open scoped OnePoint
namespace RationalAbcReading.LocalGeometry.LinearSystems.Coordinates.GaussianGrid
open LatticeFiltration

variable {p : ℕ} [Fact p.Prime] {Ω : ValuedSpace.{0} (PrimeFieldClosure p)}

namespace FrameOperations

private def constantPair (Ω : ValuedSpace.{0} (PrimeFieldClosure p)) (r : ℝ) : OppositePair Ω where
  up := LatticeFiltration.const r
  down := LatticeFiltration.const (-r)
  opposite := by
    rw [IsOpposite, box_const, ← zero_translate_eq_const, translate_translate, add_neg_cancel, translate_zero]

private theorem constantPair_cancels (r : ℝ) (x : Ω.UnitFiltration) :
    (constantPair Ω r).CancelsOnSteps x := by
  intro a
  change coneInner (indicatorFiltration (x.step a)) (LatticeFiltration.const r) +
    coneInner (indicatorFiltration (x.step a)) (LatticeFiltration.const (-r)) = 0
  rw [coneInner_comm _ (LatticeFiltration.const r), coneInner_comm _ (LatticeFiltration.const (-r)),
    coneInner_const, coneInner_const, neg_mul, add_neg_cancel]

theorem TripleCompatibility.translate_last {ops : FrameOperations Ω} (laws : ops.TripleCompatibility)
    (a b c : Ω.UnitFiltration) (s : OnePoint (PrimeFieldClosure p)) (r : ℝ) :
    ops.triple a b (c.translate r) s = (ops.triple a b c s).translate r := by
  simpa only [constantPair, box_const] using laws.shift (constantPair_cancels r a)
    (constantPair_cancels r b) (constantPair_cancels r c) s

end FrameOperations

namespace AxisWindows

variable {Y : Type} [MetricSpace Y] [MetricCone Y]
    (J : ProjectiveInterpolation (PrimeFieldClosure p) (LatticeFiltration (Ω.Sub Unit)) Y)
    [DecidableEq (PrimeFieldClosure p)] [DecidableEq (OnePoint (PrimeFieldClosure p))]
    (limits : J.HasJetLimits (M := Ω) ⊥ id p (inverseFrobenius (PrimeFieldClosure p) p))
    (laws : (interpolationOperations J).TripleCompatibility)

private def cycleNodes (p : ℕ) [Fact p.Prime] : GL (Fin 2) (PrimeFieldClosure p) :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![0, 1; -1, 1] (by simp)

include limits
theorem cycle_triple (a b c : Ω.UnitFiltration) (s : OnePoint (PrimeFieldClosure p)) :
    (interpolationOperations J).triple c a b (cycleNodes p • s) =
      (interpolationOperations J).triple a b c s := by
  have e₀ : cycleNodes p • ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) =
      (1 : PrimeFieldClosure p) := by simp [cycleNodes, OnePoint.smul_some_eq_ite]
  have e₁ : cycleNodes p • ((1 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) =
      ∞ := by simp [cycleNodes, OnePoint.smul_some_eq_ite]
  have e : cycleNodes p • (∞ : OnePoint (PrimeFieldClosure p)) =
      (0 : PrimeFieldClosure p) := by simp [cycleNodes, OnePoint.smul_infty_eq_ite]
  have nodes : (threeNodes p).image (cycleNodes p • ·) = threeNodes p := by
    ext v
    simp only [Finset.mem_image, threeNodes, Finset.mem_insert, Finset.mem_singleton,
      or_and_right, exists_or, exists_eq_left, e₀, e₁, e]
    tauto
  change J.interpolate (threeNodes p) (atThreeNodes c a b) (cycleNodes p • s) =
    J.interpolate (threeNodes p) (atThreeNodes a b c) s
  rw [← limits.projectiveCovariance _ (atThreeNodes a b c) s (cycleNodes p), nodes]
  apply J.interpolate_congr
  intro v hv
  simp only [threeNodes, Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl
  · rw [inv_smul_eq_iff.2 e.symm]
    simp [atThreeNodes]
  · rw [inv_smul_eq_iff.2 e₀.symm]
    simp [atThreeNodes]
  · rw [inv_smul_eq_iff.2 e₁.symm]
    simp [atThreeNodes]

include laws
theorem translate_middle (a b c : Ω.UnitFiltration) (s : OnePoint (PrimeFieldClosure p)) (r : ℝ) :
    (interpolationOperations J).triple a (b.translate r) c s =
      ((interpolationOperations J).triple a b c s).translate r := by
  rw [← cycle_triple J limits a (b.translate r) c, laws.translate_last, cycle_triple J limits]

theorem translate_first (a b c : Ω.UnitFiltration) (s : OnePoint (PrimeFieldClosure p)) (r : ℝ) :
    (interpolationOperations J).triple (a.translate r) b c s =
      ((interpolationOperations J).triple a b c s).translate r := by
  rw [← cycle_triple J limits (a.translate r) b c, translate_middle J limits laws, cycle_triple J limits]

theorem tripleSteps : (interpolationOperations J).TripleSteps := by
  intro a b c a' b' c' α β γ ha hb hc s r
  have ordered : ((interpolationOperations J).triple a b c s).step r ≤
      ((interpolationOperations J).triple (a'.translate α) (b'.translate β) (c'.translate γ) s).step r := by
    refine limits.preservesSteps (Fact.out : p.Prime).one_lt (fun _ _ => Iff.rfl)
      (threeNodes p) (atThreeNodes a b c) (atThreeNodes (a'.translate α) (b'.translate β) (c'.translate γ))
      s (fun v _ => ?_) r
    unfold atThreeNodes
    split_ifs
    exacts [ha, hb, hc]
  rw [laws.translate_last, translate_middle J limits laws, translate_first J limits laws,
    translate_translate, translate_translate, step_translate, ← add_assoc] at ordered
  exact ordered

end AxisWindows
end RationalAbcReading.LocalGeometry.LinearSystems.Coordinates.GaussianGrid
end
