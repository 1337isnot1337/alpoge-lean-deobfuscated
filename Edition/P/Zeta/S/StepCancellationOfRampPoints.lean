/- Reading edition
Shows step cancellation between opposite elements is preserved by finite sums. Every ramp table point cancels on steps between the tail part and the block filtration, under standard window conventions, an open window inside the admissible window, and the within-bounds hypothesis on the indicator weight.
-/

module
public import P.Zeta.S.StandardDigitCoordinatesAndPoints
public import P.Zeta.L.LevelZeroConeDecomposition

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.ProjectiveLineShells.StandardDigitPoints
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace LocalModels

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} (S : Scheme2 D) {r : ℕ}
  {U : Set ℝ} {lam : ℝ≥0} {ι : ℕ ↪ ℕ}

omit [W.IsDense] in
theorem cancels_on_steps_finset_sum2 {Ξ targetElement : W.M.F} (h : Filtration2.IsOpposite Ξ targetElement) {σ : Type} (s : Finset σ) (u : σ → W.M.F)
    (hu : ∀ i ∈ s, Filtration2.CancelsOnSteps Ξ targetElement (u i)) : Filtration2.CancelsOnSteps Ξ targetElement (coneSum s u) := by
  unfold coneSum
  have hl : ∀ i ∈ s.toList, Filtration2.CancelsOnSteps Ξ targetElement (u i) := fun i hi => hu i (Finset.mem_toList.mp hi)
  generalize s.toList = l at hl ⊢
  induction l with
  | nil => exact h.compatible_const 0
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact h.compatible_box (hl a (by simp)) (ih fun i hi => hl i (by simp [hi]))

theorem ramp_point_cancels_on_steps (hW : ZeroEstimates.StandardWindowConventions) (hUo : IsOpen U) (hUI : U ⊆ admissibleWindow p) (hWithin : withinBounds p (indicatorWeight U) lam) (v : IntegralProjectivePoint) :
    Filtration2.CancelsOnSteps (S.tailPart (indicatorWeight U) lam ι 0 (r + 1)) (S.finiteBlockFiltration (indicatorWeight U) ι (low p 0 (r + 1)))
      (nodeShellPoint S 1 (descendingProfileFamily r 1 (indicatorWeight U)) (digitIndex ι r) v) := by
  obtain ⟨c, N, hN, he⟩ := ZetaTheory.ProjectiveLineShells.LevelZeroDecomposition.exists_level_zero_decomposition S (ι := ι) (r := r) hW hUo hUI hWithin v
  rw [he]
  have hOpposite := (S.tail_props (ι := ι) hWithin 0 (r + 1)).1
  refine Filtration2.CancelsOnSteps.symm (cancels_on_steps_finset_sum2 hOpposite _ _ fun i _ => hOpposite.compatible_smul ?_ _)
  exact S.cancels_of_le_low (ι := ι) hWithin (hN i)

end ZetaTheory.ProjectiveLineShells.StandardDigitPoints
