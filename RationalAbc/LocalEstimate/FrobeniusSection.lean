import RationalAbc.LocalEstimate.OneStepScale

/-!
# Frobenius scaling from the section cone

The shift in P.M77331:72–78 preserves inner products of sections.
At a shifted point it recovers the old evaluation. Cost is multiplied
by p, and so is the probe when its input is scaled by p.

Pull the new maximizing section back by this shift. The old support
inequality bounds its squared norm from above. The new support
inequality gives a lower bound on its pairing with the old maximizer.
Together the bounds force distance zero after evaluation. This proof
uses no convergence or finite-step interpolation hypothesis.
-/

open Function RationalAbcReading.Lifts RationalAbcReading.Lifts.MetricCone
open RationalAbcReading.LocalGeometry.LinearSystems
open scoped NNReal ENNReal

noncomputable section
namespace RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p] [PerfectRing K p]
  {M : ValuedSpace.{0} K} {Y : Type} [MetricSpace Y] [MetricCone Y]
  (J : ProjectiveInterpolation K M.UnitFiltration Y)

-- Project 11 · P.M41737 · lines 116–135, using one step and comparing
-- the two optimizers through their support inequalities.
theorem one_step_of_section_shift (move : Y ≃ Y)
    (inner : ∀ x y, coneInner (move x) (move y) = coneInner x y)
    (cost : ∀ x, J.cost (move x) = (p : ℝ≥0∞) * J.cost x)
    (probe : ∀ v z x, J.probe (fieldShift K p 1 v) ((p : ℝ≥0) • z) (move x) =
      (p : ℝ) * J.probe v z x)
    (eval : ∀ v x, J.evaluate (fieldShift K p 1 v) (move x) = J.evaluate v x) :
    J.OneStepScale p := by
  intro N z s
  let σ := fieldShift K p 1
  let D := N.map σ
  let w := fun v => (p : ℝ≥0) • z (invFun σ v)
  have gain (x : Y) :
      (∑ v ∈ D, J.probe v (w v) (move x)) - (J.cost (move x)).toReal =
        p * ((∑ v ∈ N, J.probe v (z v) x) - (J.cost x).toReal) := by
    rw [cost, ENNReal.toReal_mul, ENNReal.toReal_natCast, mul_sub, Finset.mul_sum]
    unfold D
    rw [Finset.sum_map]
    apply congrArg (fun a : ℝ => a - (p : ℝ) * (J.cost x).toReal)
    refine Finset.sum_congr rfl fun v _ => ?_
    unfold w
    rw [leftInverse_invFun σ.injective v]
    exact probe v (z v) x
  let x := J.sectionOf N z
  obtain ⟨y, hy⟩ := move.surjective (J.sectionOf D w)
  have finite : J.cost y ≠ ∞ := by
    intro h
    have nz : (p : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
    apply J.finite D w
    rw [← hy, cost, h, ENNReal.mul_top nz]
  have lower : (p : ℝ) * coneNorm x ^ 2 ≤ coneInner y x := by
    have hfin : J.cost (move x) ≠ ∞ := by
      rw [cost]
      exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (J.finite N z)
    have h := J.supports D w (move x) hfin
    rw [← hy, gain, J.attains, inner, coneInner_comm] at h
    exact h
  have upper : coneNorm y ^ 2 ≤ (p : ℝ) * coneInner y x := by
    have attained := J.attains D w
    rw [← hy, gain, ← coneInner_self, inner, coneInner_self] at attained
    exact attained.symm.le.trans
      (mul_le_mul_of_nonneg_left (J.supports N z y finite) (Nat.cast_nonneg p))
  change J.evaluate (fieldShift K p 1 s) (J.sectionOf D w) = (p : ℝ≥0) • J.evaluate s x
  rw [← hy, eval]
  apply dist_eq_zero.mp
  apply sq_eq_zero_iff.mp
  refine le_antisymm ?_ (sq_nonneg _)
  rw [dist_sq_eq, coneNorm_smul, coneInner_smul_right, J.eval_norm, J.eval_norm]
  push_cast
  linarith only [upper, mul_le_mul_of_nonneg_left lower (Nat.cast_nonneg p),
    mul_le_mul_of_nonneg_left (J.eval_inner s y x) (Nat.cast_nonneg p)]

end RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation
