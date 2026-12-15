import RationalAbc.LocalEstimate.LevelTransport
import RationalAbc.LocalEstimate.DefectProducts
import RationalAbc.LocalEstimate.NormalizedLines

/-!
# A local relation for the three letters in an addition defect

Archive P.M39982. At unit labels, applying a letter and its inverse to
the zero-slope filtration gives the tests at slopes 1 and −1. For units
s,t with unit sum r, normalize by r. The lifted slope comparison applies
to the pair (s/r,t/r). Undo the normalization using the torus action.
If one summand is zero the three letters multiply to the identity, so
a finite partition gives a single estimate for all indices.

Only the level-zero regularity and slope comparison remain explicit in
this argument. The resulting estimate supplies LevelDefect for every
pair of distinct axes and each level through m.
-/

noncomputable section
open RationalAbcReading.Lifts Filter
namespace RationalAbcReading.LocalGeometry.LinearSystems.Coordinates.GaussianGrid
open MetricCone BlockSubmodule ValuedSpace

variable {p m : ℕ} [Fact p.Prime] {Ω : ValuedSpace.{0} (PrimeFieldClosure p)}
    {κ : ℝ} {ops : FrameOperations Ω} (X : WeightedFrame m Ω κ ops) {ι : Type}

namespace WeightedFrame

-- P.M39982:21–27. LetterLabels gives the underlying formula and
-- lines 28–40, and WordTotals covers the case off the axis (45–50).
private theorem letter_at_unit (a : ℕ) (u : BlockVector p m) (D : ℕ) (t : (PrimeFieldClosure p)ˣ) :
    X.project.letterAt a u D t = unitAction ((X.singlePair a).torus p D t)⁻¹ * X.actionHom (BlockFrame.shear a u) * unitAction ((X.singlePair a).torus p D t) := by
  rw [X.letter_formula, dite_eq_right t.ne_zero, Units.mk0_val]
theorem letter_zero_vector (a D : ℕ) (t : PrimeFieldClosure p) : X.project.letterAt a 0 D t = 1 := by
  rcases GroupWithZero.eq_zero_or_unit t with rfl | ⟨t, rfl⟩
  · exact X.project.letterAt_zero a 0 D
  · rw [letter_at_unit, BlockFrame.shear_zero, map_one, mul_one, map_inv, inv_mul_cancel]
private theorem letter_on_graded (a : ℕ) (u : BlockVector p m) (D : ℕ) (t : (PrimeFieldClosure p)ˣ) {N : BlockSubmodule p m} (h : Admissible N)
    (hN : GradedBy (Finsupp.single a 1) N) :
    X.project.letterAt a u D t • X.assign N = unitAction ((X.singlePair a).torus p D t)⁻¹ • X.assign (BlockFrame.image (BlockFrame.shear a u) N) := by
  rw [letter_at_unit, mul_smul, mul_smul, AxisLift.torus_fixes (n := X.singlePair a) (X.cancels_of_graded h hN), X.action_assign _ h]

variable (regular : X.RegularSlopes) (base : X.BaseComparison)
section LiftLetters
variable {i a b : ℕ} (hi : i ≤ m) (h : a ≠ b)
include h in
private theorem letter_on_zero_slope (D : ℕ) (t : (PrimeFieldClosure p)ˣ) : X.project.letterAt a (basisVector b) D t • X.assign (twoLevelSpan i a b 0) = X.slopeTest i a b 1 D t ∧
    (X.project.letterAt a (basisVector b) D t)⁻¹ • X.assign (twoLevelSpan i a b 0) = X.slopeTest i a b (-1) D t := by
  have key : ∀ q, X.project.letterAt a (q • basisVector b) D t • X.assign (twoLevelSpan i a b 0) = X.slopeTest i a b q D t := fun q => by
    rw [X.letter_on_graded _ _ _ _ (.inl (AxisLift.twoLevelSpan_fg _ _ _ _)) (AxisLift.graded_zero_slope _), AxisLift.shear_add_slope h, zero_add, slopeTest]
  refine ⟨by simpa only [one_smul] using key 1, ?_⟩
  rw [← key, neg_smul, one_smul, inv_eq_of_mul_eq_one_right]
  rw [← X.letter_add, add_neg_cancel, letter_zero_vector]
private theorem slopeTest_mul (s : ZMod (p ^ (m + 1))) (D : ℕ) (r t : (PrimeFieldClosure p)ˣ) :
    X.slopeTest i a b s D (t * r) = unitAction ((X.singlePair a).torus p D r)⁻¹ • X.slopeTest i a b s D t := by
  simp only [slopeTest, map_mul, mul_inv_rev, mul_smul]

include regular base hi h
private theorem defect_units (s t r : ι → (PrimeFieldClosure p)ˣ) (hr : ∀ x, (s x : PrimeFieldClosure p) + t x = r x) :
    UniformStepError p (fun D x => ((X.project.letterAt a (basisVector b) D (t x))⁻¹ * X.project.letterAt a (basisVector b) D (r x) * (X.project.letterAt a (basisVector b) D (s x))⁻¹) •
      X.assign (twoLevelSpan i a b 0)) fun _ _ => X.assign (twoLevelSpan i a b 0) := by
  have one : ∀ x, ((s x / r x : (PrimeFieldClosure p)ˣ) : PrimeFieldClosure p) + (t x / r x : (PrimeFieldClosure p)ˣ) = 1 := fun x => by
    rw [Units.val_div_eq_div_val, Units.val_div_eq_div_val, ← add_div, hr, div_self (r x).ne_zero]
  have normalized := (((AxisLift.comparison_at_level X regular base hi h).comp fun _ x => ⟨(s x / r x, t x / r x), one x⟩).smul
    fun D x => unitAction ((X.singlePair a).torus p D (r x))⁻¹).smul fun D x => (X.project.letterAt a (basisVector b) D (t x))⁻¹
  refine (UniformStepError.of_eq fun D x => ?_).trans (normalized.trans (.of_eq fun D x => ?_))
  · have e := X.slopeTest_mul (i := i) (a := a) (b := b) (-1) D (r x) (s x / r x)
    rw [div_mul_cancel] at e
    rw [mul_smul, mul_smul, (X.letter_on_zero_slope h D (s x)).2, e, X.letter_at_unit a _ D (r x), mul_smul, mul_smul, map_inv unitAction,
      smul_inv_smul]
  · rw [← slopeTest_mul, div_mul_cancel, ← (X.letter_on_zero_slope h D (t x)).1, inv_smul_smul]
theorem defect_general (s t : ι → PrimeFieldClosure p) (hst : ∀ x, s x + t x ≠ 0) :
    UniformStepError p (fun D x => ((X.project.letterAt a (basisVector b) D (t x))⁻¹ * X.project.letterAt a (basisVector b) D (s x + t x) * (X.project.letterAt a (basisVector b) D (s x))⁻¹) •
      X.assign (twoLevelSpan i a b 0)) fun _ _ => X.assign (twoLevelSpan i a b 0) := by
  refine UniformStepError.of_finite_partition (fun x => s x = 0 ∨ t x = 0) fun J => ?_
  by_cases has_zero : J
  · refine .of_eq fun D x => ?_
    rcases x.2.mpr has_zero with e | e <;> simp [e, FrameSystem.letterAt_zero]
  · have ne : ∀ x : {x // (s x = 0 ∨ t x = 0) = J}, s x ≠ 0 ∧ t x ≠ 0 := fun x => not_or.1 fun e => has_zero (x.2.mp e)
    exact X.defect_units regular base hi h (fun x => .mk0 _ (ne x).1) (fun x => .mk0 _ (ne x).2) (fun x => .mk0 _ (hst x))
      fun _ => rfl

end LiftLetters

include regular base in
/-- Supply the two-level input of P.M62968. -/
theorem levelDefect_of_base : X.LevelDefect :=
  fun hi h => X.defect_general regular base hi h

include regular in
/-- The same regularity input supplies the normalized-line seed. -/
theorem normalizedLines_of_regularSlopes : X.NormalizedLines :=
  fun h => X.regular_normalized_line (regular zero_ne_one isUnit_one.neg) h

/-- Both the permutation and product laws now follow from level-zero inputs. -/
def motionOfSlopes (slopes : X.RegularSlopes) (compare : X.BaseComparison) :
    SlotTransport.BlockMotion (spectralCharacters Ω) m :=
  X.motionOfLevels (X.normalizedLines_of_regularSlopes slopes) (X.levelDefect_of_base slopes compare)

end WeightedFrame
end RationalAbcReading.LocalGeometry.LinearSystems.Coordinates.GaussianGrid
end
