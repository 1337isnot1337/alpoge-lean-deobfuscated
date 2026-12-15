/- Reading edition
Shows a ramp table plus its reversal equals the tangent table, and deduces that model
points with distinct residues are opposite, summing to zero.
-/

module
public import P.Zeta.S.StandardDigitCoordinatesAndPoints
public import P.Zeta.R.RampTableBasicProperties
public import P.Zeta.S.StepCancellationOfRampPoints
public import P.Zeta.S.ShellPointTriangularInvariance
public import P.Zeta.I.InvertibleMatrixFrameInvariance

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.ProjectiveLineShells.StandardDigitPoints
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace LocalModels

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} (S : Scheme2 D) {r : ℕ}
  {U : Set ℝ} {lam : ℝ≥0} {ι : ℕ ↪ ℕ}

theorem ramp_add_rev_eq_tangent (γ : ℝ → ℝ≥0) : descendingProfileFamily r 1 γ + descendingProfileFamily r 1 γ ∘ Fin.rev = constantProfileFamily r 1 γ := by
  funext i j μ
  have hi := i.isLt
  simp only [descendingProfileFamily, constantProfileFamily, Pi.add_apply, Function.comp_apply, Pi.smul_apply, Fin.val_rev]
  rw [← add_nsmul]
  congr 1
  omega

theorem point_models_opposite (hW : ZeroEstimates.StandardWindowConventions) (hUo : IsOpen U) (hUI : U ⊆ admissibleWindow p) (hWithin4 : withinBounds p (indicatorWeight U) lam) {u v : IntegralProjectivePoint} (huv : IntegralProjectivePoint.weightLevelSet p u ≠ IntegralProjectivePoint.weightLevelSet p v) :
    Filtration2.IsOpposite (point2 S U lam ι r u) (point2 S U lam ι r v) := by
  have hOpposite : Filtration2.IsOpposite (S.finiteBlockFiltration (indicatorWeight U) ι (low p 0 (r + 1))) (S.tailPart (indicatorWeight U) lam ι 0 (r + 1)) :=
    (S.tail_props hWithin4 0 (r + 1)).1
  have hEstimateAtU := ramp_point_cancels_on_steps S (r := r) (ι := ι) hW hUo hUI hWithin4 u
  have hEstimateAtV := ramp_point_cancels_on_steps S (r := r) (ι := ι) hW hUo hUI hWithin4 v
  have hsum : nodeShellPoint S 1 (descendingProfileFamily r 1 (indicatorWeight U)) (digitIndex ι r) v ⊞₂ nodeShellPoint S 1 (descendingProfileFamily r 1 (indicatorWeight U)) (digitIndex ι r) u =
      (r : ℝ≥0) • S.finiteBlockFiltration (indicatorWeight U) ι (low p 0 (r + 1)) := by
    obtain ⟨C, hC, e⟩ := ZetaTheory.ProjectiveLineShells.add_nodeShellPoint_distinct S (decreasing_profiles_descending_family hW hUo hUI) (decreasing_profiles_descending_family hW hUo hUI)
      ramp_table_dominated.1 ramp_table_dominated.1 digit_coords_nondegenerate huv
    rw [e, ramp_add_rev_eq_tangent]
    exact FrameFromInvertibleMatrix.shift_conjugate_cone_eq S hW hUo hUI hWithin4 hC
  unfold Filtration2.IsOpposite point2
  set N := S.tailPart (indicatorWeight U) lam ι 0 (r + 1) with hN
  set Z := S.finiteBlockFiltration (indicatorWeight U) ι (low p 0 (r + 1)) with hDataZ
  set A := nodeShellPoint S 1 (descendingProfileFamily r 1 (indicatorWeight U)) (digitIndex ι r) u with hA
  set B := nodeShellPoint S 1 (descendingProfileFamily r 1 (indicatorWeight U)) (digitIndex ι r) v with hB
  set t : ℝ≥0 := (r : ℝ≥0) / 2 with ht
  have h' : Filtration2.IsOpposite (t • N) (t • Z) := hOpposite.symm.smul t
  have hCancelsOnA : Filtration2.CancelsOnSteps (t • N) (t • Z) A := Filtration2.IsOpposite.compatible_smul_pair hOpposite.symm hEstimateAtU t
  have hCancelsOnB : Filtration2.CancelsOnSteps (t • N) (t • Z) B := Filtration2.IsOpposite.compatible_smul_pair hOpposite.symm hEstimateAtV t
  have hCancelsOnSmulN : Filtration2.CancelsOnSteps (t • N) (t • Z) (t • N) := Filtration2.IsOpposite.compatible_left h'
  calc A ⊞₂ t • N ⊞₂ (B ⊞₂ t • N) = A ⊞₂ t • N ⊞₂ B ⊞₂ t • N :=
        (Filtration2.IsOpposite.box_add_assoc h' (Filtration2.IsOpposite.compatible_box h' hCancelsOnA hCancelsOnSmulN) hCancelsOnB).symm
    _ = B ⊞₂ A ⊞₂ t • N ⊞₂ t • N := by
        rw [MetricCone.box_comm (A ⊞₂ t • N) B, ← Filtration2.IsOpposite.box_add_assoc h' hCancelsOnB hCancelsOnA]
    _ = B ⊞₂ A ⊞₂ (t • N ⊞₂ t • N) := Filtration2.IsOpposite.box_add_assoc h' (Filtration2.IsOpposite.compatible_box h' hCancelsOnB hCancelsOnA) hCancelsOnSmulN
    _ = (r : ℝ≥0) • Z ⊞₂ (r : ℝ≥0) • N := by
        rw [hsum, MetricCone.smul_box_smul_same, ht, add_halves]
    _ = 0 := by
        rw [← MetricCone.smul_box, show Z ⊞₂ N = 0 from hOpposite, MetricCone.smul_zero2]

end ZetaTheory.ProjectiveLineShells.StandardDigitPoints
