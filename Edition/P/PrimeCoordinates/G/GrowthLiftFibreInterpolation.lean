/- Reading edition
Compute the induced map on lifted steps and their interpolants. For uniform pairs,
split the independent sums, estimate the error when C contains at least three
elements and s ∉ C, and bound lifts of the tent weight by 7l√(windowLogWidth η).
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
variable [W.IsDense] {O : GrowthActionCompatibility D η l G} (h : WindowParams p η l) (hG : Good D η l j G)
variable {ϱ secondWeight : ℝ≥0} {γ γ' : ℝ → ℝ≥0} {q q' : LevelFunction W (j + 1)}
include h hG
theorem Lift.matchesGrowth_and_image_eq (hq : O.Lift ϱ γ q) (g : LinearGroup p j) (s) :
    EventuallyMatchesGrowth G g (Finsupp.single 0 (ϱ : ℝ) + Finsupp.single 1 (ϱ : ℝ))
      (projectivePairSum q (fun E => ϱ • G.up (j + 1) E) (evenLinearForm (basisImage g 0)) (evenLinearForm (basisImage g 1)) s) ∧
    O.inducedMap (projectivePairSum q (fun E => ϱ • G.up (j + 1) E) (evenLinearForm (basisImage g 0)) (evenLinearForm (basisImage g 1)) s) =
      O.Z.F γ (pencilLine p (reduceCoeffs (basisImage g 0)) (reduceCoeffs (basisImage g 1)) s) ⊞₂ ϱ • (O.G' (basisImage g 0) ⊞₂ O.G' (basisImage g 1)) := by
  obtain ⟨mem, inducedMap⟩ := ProjectiveLifts.single_lift_shift_growth_and_image h hG hq g s
  exact ⟨mem, inducedMap⟩
theorem Lift.inducedMap_fibreInterp (hq : O.Lift ϱ γ q) (g : LinearGroup p j) (C : Finset (OnePoint (ZMod p))) (s) :
    O.inducedMap (fibreInterp p C (projectivePairSum q (fun E => ϱ • G.up (j + 1) E) (evenLinearForm (basisImage g 0)) (evenLinearForm (basisImage g 1))) s) =
      ((C.card : ℝ≥0) * ϱ) • (O.G' (basisImage g 0) ⊞₂ O.G' (basisImage g 1)) ⊞₂
        fibreInterp p C (fun v => O.Z.F γ (pencilLine p (reduceCoeffs (basisImage g 0)) (reduceCoeffs (basisImage g 1)) v)) s :=
  (ProjectiveLifts.interpolated_shift_mem_and_image h hG hq g C s).2.trans (box_comm _ _)
variable {E₁ E₂ : SampleDomain → ZMod (p ^ (j + 1))} (hE : Uniform2 (pair2 E₁ E₂)) (C : Finset (OnePoint (ZMod p)))
include hE
theorem Lift.fibreInterp_add_fixed (hq : O.Lift ϱ γ q) {Δ : Type} {Z : SampleDomain → Δ} (hIndepZ : Indep (pair2 E₁ E₂) Z)
    (y : OnePoint (ZMod p) → W.M.F) (hy : ∀ v ∈ C, Invariant2 Z (y v)) (s) :
    fibreInterp p C (fun v => projectivePairSum q (fun E => ϱ • G.up (j + 1) E) E₁ E₂ v ⊞₂ y v) s =
      fibreInterp p C (projectivePairSum q (fun E => ϱ • G.up (j + 1) E) E₁ E₂) s ⊞₂ fibreInterp p C y s := by
  obtain ⟨σ, e₁, e₂, I, hI, off⟩ := ProjectiveLifts.exists_rename_pair_and_independent hE hIndepZ
  have move := ProjectiveLifts.smul_projectivePairSum_eq_rename hq.symmetric2.eqv (ProjectiveLifts.lift_smul_up_zero O h hG ϱ).symmetric2.eqv hE σ
  refine MulAction.injective σ ?_
  simp only [smul_box2, smul_projective_op, move, e₁, e₂]
  exact ProjectiveLifts.split h hG hq C (fun v hv => ⟨I, ((hy v hv).smul σ).supported_on_of_depends_on hI, off⟩) s
theorem Lift.controlledApprox_fibreInterp (hq : O.Lift ϱ γ q) (h3 : 3 ≤ C.card) {s} (hs : s ∉ C) :
    ControlledApprox (familyPrefixPartitionSum W (j + 1) ![E₁, E₂]) (fibreInterp p C (projectivePairSum q (fun E => ϱ • G.up (j + 1) E) E₁ E₂) s)
      (((C.card : ℝ≥0) * ϱ) • pairedWindowLift D η l j E₁ E₂ ⊞₂ projectiveEndpointSupport D η l j γ C E₁ E₂ s) ∧
    ∀ t : ℝ≥0, InFixedPolar (fibreInterp p C (projectivePairSum q (fun E => ϱ • G.up (j + 1) E) E₁ E₂) s ⊞₂ t • familyPrefixPartitionSum W (j + 1) ![E₁, E₂]) := by
  obtain ⟨σ, e₁, e₂⟩ := ProjectiveLifts.exists_rename_uniform_pair hE
  have hy := ProjectiveLifts.lift_smul_up_zero O h hG ϱ
  refine (shiftedStep_norm_and_approx h hq.admissible_weight hq.symmetric2.eqv hy.symmetric2.eqv hq.controlled_approx hy.controlled_approx hE C s).2 (le_of_eq ?_) h3 hs
  rw [← ProjectiveLifts.norm_from_zero_rename σ, smul_projective_op]
  simp only [ProjectiveLifts.smul_projectivePairSum_eq_rename hq.symmetric2.eqv hy.symmetric2.eqv hE σ, e₁, e₂]
  rw [ProjectiveLifts.interpolated_shift_norm_sq h hG hq, (exists_projective_norm_integrand C).choose_spec.2.2 _ O.Z _ _ (ProjectiveLifts.generator_forms_independent 1) γ hq.admissible_weight, O.measure_eq_logMeasure h hG]
theorem Lift.lift_levelStep_bound {G' : LevelFunction W (j + 1)} (hG' : O.Lift 1 (windowIndicator η l) G') {α : ℝ≥0} (hα : α ≤ 1)
    (hk : 2 * Real.exp (windowLogWidth η) ≤ C.card * α) (s) :
    let interpolated : ℝ≥0 → LevelFunction W (j + 1) := fun α E => (1 - α) • G.up (j + 1) E ⊞₂ α • G' E
    let c : ℝ≥0 := (lo η l).toNNReal
    let x := fun v => c • projectivePairSum (interpolated α) (G.up (j + 1)) E₁ E₂ v
    norm2 (fibreInterp p C x s) ^ 2 = C.card ^ 2 * norm2 (x s) ^ 2 - 2 * C.card * α * lo η l * (upperWindow η l - lo η l) +
      (upperWindow η l ^ 2 - lo η l ^ 2) ∧
    dist (fibreInterp p C x s) ((C.card : ℝ≥0) • x s) ^ 2 = upperWindow η l ^ 2 - lo η l ^ 2 ∧
    dist (((C.card : ℝ≥0) * c)⁻¹ • fibreInterp p C x s) (projectivePairSum (interpolated (α - (C.card : ℝ≥0)⁻¹)) (interpolated (C.card : ℝ≥0)⁻¹) E₁ E₂ s) ≤
      η * √(2 * windowLogWidth η) / C.card := by
  intro interpolated c x
  obtain ⟨σ, e₁, e₂⟩ := ProjectiveLifts.exists_rename_uniform_pair hE
  have eqv : ∀ α, Eqv (interpolated α) := fun α g E u => by
    simp only [interpolated, smul_box2, smul_comm g, ProjectiveLifts.up_successor_equivariant h hG g E u, hG'.symmetric2.eqv g E u]
  have move : ProjectiveLifts.scaledShiftFamily (fun E => c • interpolated α E) (fun E => c • G.up (j + 1) E) 1 = fun v => σ • x v := funext fun v => by
    rw [smul_comm σ, ProjectiveLifts.smul_projectivePairSum_eq_rename (eqv α) (ProjectiveLifts.up_successor_equivariant h hG) hE σ, e₁, e₂]
    exact (smul_box _ _ _).symm
  have last : ∀ a b, ProjectiveLifts.scaledShiftFamily (interpolated a) (interpolated b) 1 s = σ • projectivePairSum (interpolated a) (interpolated b) E₁ E₂ s := fun a b => by
    rw [ProjectiveLifts.smul_projectivePairSum_eq_rename (eqv a) (eqv b) hE σ, e₁, e₂]
  have hLift := ProjectiveLifts.level_step_projective_estimate h hG hG' hα 1 C hk s
  dsimp only at hLift
  rwa [move, last, ← smul_projective_op, ProjectiveLifts.norm_from_zero_rename, ProjectiveLifts.norm_from_zero_rename, ← smul_comm σ, ← smul_comm σ, _root_.dist_smul,
    _root_.dist_smul] at hLift
set_option linter.unusedVariables false in
theorem Lift.dist_fibreInterp_card_smul_le (hq : O.Lift (upperThreshold η l) (tentWeight η l) q) (h3 : 3 ≤ C.card) (s) :
    let Φ := projectivePairSum q (fun E => upperThreshold η l • G.up (j + 1) E) E₁ E₂
    dist (fibreInterp p C Φ s) ((C.card : ℝ≥0) • Φ s) ≤ 7 * l * √(windowLogWidth η) := by
  intro Φ
  obtain ⟨σ, e₁, e₂⟩ := ProjectiveLifts.exists_rename_uniform_pair hE
  rw [← dist_smul σ, smul_comm σ, smul_projective_op]
  simp only [Φ, ProjectiveLifts.smul_projectivePairSum_eq_rename hq.symmetric2.eqv (ProjectiveLifts.lift_smul_up_zero O h hG _).symmetric2.eqv hE σ, e₁, e₂]
  exact ProjectiveLifts.tentWeight_lift_projective_estimate h hG hq 1 C s
end GrowthActionCompatibility

end AuxiliaryTheory.PrimeCoordinates
