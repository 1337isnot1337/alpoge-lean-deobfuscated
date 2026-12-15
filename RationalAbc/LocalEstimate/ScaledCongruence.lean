import RationalAbc.LocalEstimate.CongruenceWindows

/-!
# Rescaling a global representative before comparing ranks

Project 11, P.M88351:67–194. Dividing both the path representative and
the residue weights by k turns an error kλ/Q⁵² into λ/Q⁵². The cut at
integer c becomes the cut at real c/k. This permits the same comparison
with the Gaussian law as in the unscaled case.

The selected-family scalar law already follows from the level model.
Compatibility with the global step, regularity, degree control, and
the paths' initial comparison with the selected family are explicit inputs.
-/

noncomputable section
open scoped NNReal Real
namespace RationalAbcReading.LocalGeometry
open LinearSystems PrimeGeometry.Estimates Preliminary Preliminary.Selection
open LocalEstimate UniformTransfer WeightedCount.Support
open Preliminary.Selection.IntegerFrame
namespace PrimeCosts
namespace Congruence

variable {A : PrimeArithmetic} {U : UnitModel A} {L : Levels.Geometry A.arithmetic}
  {T : RuleSystem} {S : SizeWitness A.arithmetic T.n} {J t : ℝ} {Q b C : ℕ}
  {B : IntegerFrame (T := T) S J}

-- P.M88351:110–130. Use homogeneity at the inverse scalar, then cancel.
theorem divide_close {D : ArithmeticData} {G : Levels.Geometry D}
    (model : Levels.LocalModel G) {n : ℕ} {W : SizeWitness D n}
    {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → D.Ω → ℤ}
    {a : σ × Fin n → ℝ≥0} {y : D.Global} {e p m : ℝ} {k : ℕ} (hk : 0 < k)
    (close : CloseOn W Z ((k : ℝ≥0) • a) y (k * e) p m) :
    CloseOn W Z a (G.scale (k : ℝ≥0)⁻¹ y) e p m := by
  obtain ⟨bad, count, good⟩ := close
  refine ⟨bad, count, fun P hP outside E hE => ?_⟩
  have h := good P hP outside E hE
  have pos : 0 < (k : ℝ≥0) := by exact_mod_cast hk
  have eq : W.ζ P E a = G.localScale P (k : ℝ≥0)⁻¹ (W.ζ P E ((k : ℝ≥0) • a)) := by
    rw [← model.scale_eq P, ← (model.witness_rules W hP).smul E _ _ hE.1,
      inv_smul_smul₀ pos.ne']
  rw [G.reduce_scale, eq, G.local_scale_dist]
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (((k : ℝ≥0)⁻¹ : ℝ≥0) : ℝ))).trans_eq ?_
  have kp : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  simp [inv_mul_cancel_left₀ kp]

/-- P.M88351 at N = k. The common coefficient 2 bounds the
degree loss at scale J² and the exceptional set at scale J⁶.
The comparison allows 4, in particular to include the extra prime q. -/
theorem scaled_cuts (pre : Preconditions S b C J t Q) (bounds : FrameBounds T Q)
    (normal : A.GaussianLaws) (model : Levels.LocalModel L) {k : ℕ} (hk : 0 < k)
    {z : T.ι → ℤ} {s : WittCoordIdx T.dep → ℝ≥0} (ha : B.admissible Q ⟨z, s, 0, 0⟩)
    (y : A.Global)
    (rescale : ∀ c : ℤ, U.step y c = U.step (L.scale (k : ℝ≥0)⁻¹ y) ((c : ℝ) / k))
    (regular : ∀ c : ℤ, U.P.regular (U.step y c))
    (degree : ∀ c : ℤ, -U.d.deg (U.step y c) ≤ 2 * J ^ 2)
    (close : CloseOn S (shearInteger z B.Z) ((k : ℝ≥0) • weights T.dep s 0) y
      (k * ((S.lam : ℝ) / (Q : ℝ) ^ 52)) (90 * tolerance J) (2 * J ^ 6)) :
    ScaledCuts U B Q k (fun c => U.step y c) z s := by
  intro c u δ hl
  refine approximation_of_reduction (D := U.units.reduction) (H := A.cuts normal U.units.steps)
    (X := U.step y c) (y := L.scale (k : ℝ≥0)⁻¹ y) A.experiment_eq pre bounds ha
    ((c : ℝ) / k) 2 (rescale c) (regular c) ?_ ?_ u δ hl
  · change -U.d.deg (U.step y c) ≤ ((2 : ℕ) : ℝ) * J ^ 2
    simpa using degree c
  · have h := divide_close model (a := weights (n := T.n) T.dep s 0) hk close
    simpa [CloseOn] using h

end Congruence
end PrimeCosts
end RationalAbcReading.LocalGeometry
