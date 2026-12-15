/- Reading edition
Analyses lifts compatible with growth actions, splitting fibre interpolations of shifted
steps into scaled generator parts and controlled pencil approximations, and bounding their
distance from scaled step values.
-/

module

public import P.AdditionalResults.S.SingleModuleReexportF
import P.PrimeCoordinates.W.WindowAndEnergyLiftInterpolation

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {j : ℕ} {D : WeightedSupportSystem W} {η l : ℝ} {G : LevelFunction W j}

namespace GrowthActionCompatibility
variable [W.IsDense] {O : GrowthActionCompatibility D η l G} (h : Orthogonal2 p η l) (hG : Good D η l j G)
variable {ϱ rhoPrime : ℝ≥0} {γ γ' : ℝ → ℝ≥0} {q q' : LevelFunction W (j + 1)}
include h hG
theorem Lift.matchesGrowth_and_image_eq (hq : O.Lift ϱ γ q) (g : LinearGroup p j) (s) :
    EventuallyMatchesGrowth G g (Finsupp.single 0 (ϱ : ℝ) + Finsupp.single 1 (ϱ : ℝ))
      (component2 q (fun E => ϱ • G.up (j + 1) E) (evenLinearForm (survives g 0)) (evenLinearForm (survives g 1)) s) ∧
    O.inducedMap (component2 q (fun E => ϱ • G.up (j + 1) E) (evenLinearForm (survives g 0)) (evenLinearForm (survives g 1)) s) =
      O.Z.F γ (pencilLine p (reduceCoeffs (survives g 0)) (reduceCoeffs (survives g 1)) s) ⊞₂ ϱ • (O.G' (survives g 0) ⊞₂ O.G' (survives g 1)) := by
  obtain ⟨mem, inducedMap⟩ := ProjectiveLifts.single_lift_shift_growth_and_image h hG hq g s
  exact ⟨mem, inducedMap⟩
theorem Lift.map_projective_evaluation (hq : O.Lift ϱ γ q) (g : LinearGroup p j) (C : Finset (OnePoint (ZMod p))) (s) :
    O.inducedMap (fibreInterp p C (component2 q (fun E => ϱ • G.up (j + 1) E) (evenLinearForm (survives g 0)) (evenLinearForm (survives g 1))) s) =
      ((C.card : ℝ≥0) * ϱ) • (O.G' (survives g 0) ⊞₂ O.G' (survives g 1)) ⊞₂
        fibreInterp p C (fun v => O.Z.F γ (pencilLine p (reduceCoeffs (survives g 0)) (reduceCoeffs (survives g 1)) v)) s :=
  (ProjectiveLifts.interpolated_shift_mem_and_image h hG hq g C s).2.trans (box_comm _ _)
variable {E₁ E₂ : SampleDomain → ZMod (p ^ (j + 1))} (hE : Uniform2 (pair2 E₁ E₂)) (C : Finset (OnePoint (ZMod p)))
include hE
theorem Lift.fibreInterp_add_fixed (hq : O.Lift ϱ γ q) {Δ : Type} {Z : SampleDomain → Δ} (hDataZ : Indep (pair2 E₁ E₂) Z)
    (y : OnePoint (ZMod p) → W.M.F) (hy : ∀ v ∈ C, Invariant2 Z (y v)) (s) :
    fibreInterp p C (fun v => component2 q (fun E => ϱ • G.up (j + 1) E) E₁ E₂ v ⊞₂ y v) s =
      fibreInterp p C (component2 q (fun E => ϱ • G.up (j + 1) E) E₁ E₂) s ⊞₂ fibreInterp p C y s := by
  obtain ⟨σ, e₁, e₂, I, hI, off⟩ := ProjectiveLifts.exists_rename_pair_and_independent hE hDataZ
  have move := ProjectiveLifts.smul_shifted_step_eq_rename hq.symmetric2.eqv (ProjectiveLifts.lift_smul_up_zero O h hG ϱ).symmetric2.eqv hE σ
  refine MulAction.injective σ ?_
  simp only [smul_box2, smul_projective_op, move, e₁, e₂]
  exact ProjectiveLifts.split h hG hq C (fun v hWitness => ⟨I, ((hy v hWitness).smul σ).supported_on_of_depends_on hI, off⟩) s
theorem Lift.controlledApprox_fibreInterp (hq : O.Lift ϱ γ q) (h3 : 3 ≤ C.card) {s} (hs : s ∉ C) :
    ControlledApprox (familyPrefixPartitionSum W (j + 1) ![E₁, E₂]) (fibreInterp p C (component2 q (fun E => ϱ • G.up (j + 1) E) E₁ E₂) s)
      (((C.card : ℝ≥0) * ϱ) • pairedWindowLift D η l j E₁ E₂ ⊞₂ projectiveEndpointSupport D η l j γ C E₁ E₂ s) ∧
    ∀ t : ℝ≥0, InFixedPolar (fibreInterp p C (component2 q (fun E => ϱ • G.up (j + 1) E) E₁ E₂) s ⊞₂ t • familyPrefixPartitionSum W (j + 1) ![E₁, E₂]) := by
  obtain ⟨σ, e₁, e₂⟩ := ProjectiveLifts.exists_renaming_of_fiberCount_eq hE
  have hy := ProjectiveLifts.lift_smul_up_zero O h hG ϱ
  refine (shiftedStep_norm_and_approx h hq.weight3 hq.symmetric2.eqv hy.symmetric2.eqv hq.controlled_approx_of_same_point hy.controlled_approx_of_same_point hE C s).2 (le_of_eq ?_) h3 hs
  rw [← ProjectiveLifts.norm_from_zero_rename σ, smul_projective_op]
  simp only [ProjectiveLifts.smul_shifted_step_eq_rename hq.symmetric2.eqv hy.symmetric2.eqv hE σ, e₁, e₂]
  rw [ProjectiveLifts.interpolated_shift_norm_sq h hG hq, (exists_projective_norm_integrand C).choose_spec.2.2 _ O.Z _ _ (ProjectiveLifts.generator_forms_independent 1) γ hq.weight3, O.extendedGroupLaw h hG]
theorem Lift.lift_levelStep_bound {G' : LevelFunction W (j + 1)} (hG' : O.Lift 1 (windowIndicator η l) G') {α : ℝ≥0} (hα : α ≤ 1)
    (hk : 2 * Real.exp (dyadicScale η) ≤ C.card * α) (s) :
    let interpolated : ℝ≥0 → LevelFunction W (j + 1) := fun α E => (1 - α) • G.up (j + 1) E ⊞₂ α • G' E
    let c : ℝ≥0 := (lo η l).toNNReal
    let x := fun v => c • component2 (interpolated α) (G.up (j + 1)) E₁ E₂ v
    norm2 (fibreInterp p C x s) ^ 2 = C.card ^ 2 * norm2 (x s) ^ 2 - 2 * C.card * α * lo η l * (hi2 η l - lo η l) +
      (hi2 η l ^ 2 - lo η l ^ 2) ∧
    dist (fibreInterp p C x s) ((C.card : ℝ≥0) • x s) ^ 2 = hi2 η l ^ 2 - lo η l ^ 2 ∧
    dist (((C.card : ℝ≥0) * c)⁻¹ • fibreInterp p C x s) (component2 (interpolated (α - (C.card : ℝ≥0)⁻¹)) (interpolated (C.card : ℝ≥0)⁻¹) E₁ E₂ s) ≤
      η * √(2 * dyadicScale η) / C.card := by
  intro interpolated c x
  obtain ⟨σ, e₁, e₂⟩ := ProjectiveLifts.exists_renaming_of_fiberCount_eq hE
  have eqv : ∀ α, Eqv (interpolated α) := fun α g E u => by
    simp only [interpolated, smul_box2, smul_comm g, ProjectiveLifts.up_successor_equivariant h hG g E u, hG'.symmetric2.eqv g E u]
  have move : ProjectiveLifts.scaledShiftFamily (fun E => c • interpolated α E) (fun E => c • G.up (j + 1) E) 1 = fun v => σ • x v := funext fun v => by
    rw [smul_comm σ, ProjectiveLifts.smul_shifted_step_eq_rename (eqv α) (ProjectiveLifts.up_successor_equivariant h hG) hE σ, e₁, e₂]
    exact (smul_box _ _ _).symm
  have last : ∀ a b, ProjectiveLifts.scaledShiftFamily (interpolated a) (interpolated b) 1 s = σ • component2 (interpolated a) (interpolated b) E₁ E₂ s := fun a b => by
    rw [ProjectiveLifts.smul_shifted_step_eq_rename (eqv a) (eqv b) hE σ, e₁, e₂]
  have ratio_height_double := ProjectiveLifts.level_step_projective_estimate h hG hG' hα 1 C hk s
  dsimp only at ratio_height_double
  rwa [move, last, ← smul_projective_op, ProjectiveLifts.norm_from_zero_rename, ProjectiveLifts.norm_from_zero_rename, ← smul_comm σ, ← smul_comm σ, _root_.dist_smul,
    _root_.dist_smul] at ratio_height_double
set_option linter.unusedVariables false in
theorem Lift.dist_fibreInterp_card_smul_le (hq : O.Lift (upperThreshold η l) (energy η l) q) (h3 : 3 ≤ C.card) (s) :
    let Φ := component2 q (fun E => upperThreshold η l • G.up (j + 1) E) E₁ E₂
    dist (fibreInterp p C Φ s) ((C.card : ℝ≥0) • Φ s) ≤ 7 * l * √(dyadicScale η) := by
  intro Φ
  obtain ⟨σ, e₁, e₂⟩ := ProjectiveLifts.exists_renaming_of_fiberCount_eq hE
  rw [← dist_smul σ, smul_comm σ, smul_projective_op]
  simp only [Φ, ProjectiveLifts.smul_shifted_step_eq_rename hq.symmetric2.eqv (ProjectiveLifts.lift_smul_up_zero O h hG _).symmetric2.eqv hE σ, e₁, e₂]
  exact ProjectiveLifts.energy_lift_projective_estimate h hG hq 1 C s
end GrowthActionCompatibility

end AuxiliaryTheory.PrimeCoordinates
