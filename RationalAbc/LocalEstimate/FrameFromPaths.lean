import RationalAbc.LocalEstimate.CongruencePath
import RationalAbc.LocalEstimate.GaussianFromSampling

/-!
# Filling the two arithmetic fields of the moving grid

Given paths and direction data at a fixed prime and grid step,
assemble the frame using one sample, motion and choice of levels.
The prime step controls the cap and the box law supplies coupled
samples. These bounds let us apply the two arithmetic estimates.

This is an assembly of the readings of project 11 P.M40186 and P.M99090.
The constructors of the motion, paths and comparison points, and the
upper control on the motion, are separate arithmetic inputs.
-/

noncomputable section
open scoped NNReal Real
namespace RationalAbcReading.LocalGeometry
open LinearSystems PrimeGeometry.Estimates Preliminary Preliminary.Selection
open LocalEstimate UniformTransfer WeightedCount.Support
open Preliminary.Selection.IntegerFrame
namespace PrimeCosts

variable {A : PrimeArithmetic} {U : UnitModel A} {L : Levels.Geometry A.arithmetic}
  {T : RuleSystem} {S : SizeWitness A.arithmetic T.n} {J t : ℝ} {Q b C m : ℕ}
  {q : Nat.Primes}

/-- Construct `U.FrameData` for the specified f. The map `point`
is fixed in advance. The auxiliary point `DirectionData.p` supplied
by `compare` may depend on both expressions. -/
def UnitModel.frame_of_paths (model : Levels.LocalModel L)
    (pre : Preconditions S b C J t Q) (bounds : FrameBounds T Q)
    (R : IntegerGrid T S J t Q)
    (box : BoxTuple A.experiment_eq R.sample (gridSize (T := T) J t Q ∘ endpoint T Q))
    (hm : PrimeStep S J t Q q m) (f : IntegerAtom T → U.P.space)
    (mass : totalValue U.P.space = 1)
    (rescale : ∀ (k : ℕ), 0 < k → ∀ (y : A.Global) (c : ℤ),
      U.step y c = U.step (L.scale (k : ℝ≥0)⁻¹ y) ((c : ℝ) / k)) :
    let B := R.toFrame U.units.reduction pre bounds hm f
    ∀ (M : MovingCuts B (A.cuts A.gaussian_laws U.units.steps) Q f),
    TopControl M → ∀ point : (T.ι → ℤ) → U.P.point B.q,
    (∀ z X, M.height (M.move z) X = U.P.height B.q X (point z)) →
    (∀ z l (s : WittCoordIdx T.dep → ℝ≥0),
      InBox B.q B.cap J Q z → T.dep l = 1 → 0 < z l →
      (∀ β, s β = if slotOf β = l then 1 else 0) →
      Nonempty (Congruence.Path U B Q z l s)) →
    (∀ z ω (γ : ℝ) (x y : LatticeExpression (IntegerAtom T)),
      InBox B.q B.cap J Q z → R.direction ω q → (∀ l, ω l = T.τ l ∨ ω l = 0) →
      (∀ l, ω l ≤ 1) → (∀ l, ω l ≠ T.τ l → z l = 0) →
      x.All (B.admissible Q) → y.All (B.admissible Q) → leafCount x + leafCount y ≤ Q →
      (∀ β, x.eval f ≤ f ⟨0, 0, Pi.single β 1, 0⟩) →
      let a : IntegerAtom T := ⟨0, 0, fun β => ω (slotOf β), γ⟩
      Nonempty (DirectionData U.P U.d B.q (point 0) (point z) (x.eval f) (y.eval f)
        (f a) (M.level a) J S.lam Q)) →
    U.FrameData A.gaussian_laws B Q f (fun ω => R.direction ω q) := by
  intro B M control point height paths compare
  have cap : ∀ l, (B.cap l : ℝ) * Real.log (B.q : ℕ) ≤ 2 * J :=
    fun l => (hm.cap_bounds pre (bounds.weights l)).2
  have samples : B.HasSamples :=
    IntegerFrame.samples_of_box pre bounds box fun α =>
      IntegerGrid.size_lower pre (endpoint T Q α)
  refine UnitModel.frame_of_directions (U := U) (supports := fun ω => R.direction ω q)
    pre mass M control point height
    (Congruence.cost_of_window pre bounds samples M cap ?_) compare
  intro z l s hz hl hp hs
  obtain ⟨D⟩ := paths z l s hz hl hp hs
  exact ⟨D.toWindow pre bounds A.gaussian_laws model rescale cap hz hl hp hs⟩

end PrimeCosts
end RationalAbcReading.LocalGeometry
