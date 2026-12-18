/- Reading edition
Relates lifted shifted steps to projective evaluations and derives controlled
approximation and distance bounds for their fibre interpolants.
-/

module

public import P.SpecialSubvarieties.S.SingleModuleReexportF

import P.PrimeCoordinates.W.WindowTruncationAndPencilLiftBounds

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace AuxiliaryTheory.PrimeCoordinates

open MetricCone CompleteCATZeroSpace

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {j : ℕ} {D : WeightedSupportSystem W} {η l : ℝ} {G : LevelFunction W j}

namespace GrowthActionCompatibility

variable [W.IsDense] {O : GrowthActionCompatibility D η l G} (h : WindowParameterBounds p η l) (hG : Good D η l j G)

variable {ϱ secondWeight : ℝ≥0} {γ γ' : ℝ → ℝ≥0} {q q' : LevelFunction W (j + 1)}

include h hG

theorem Lift.matchesGrowth_and_image_eq (hq : O.Lift ϱ γ q) (g : LinearGroup p j) (s) :
    EventuallyMatchesGrowth G g (Finsupp.single 0 (ϱ : ℝ) + Finsupp.single 1 (ϱ : ℝ))
      (component2 q (fun E => ϱ • G.up (j + 1) E) (evenLinearForm (survives g 0)) (evenLinearForm (survives g 1)) s) ∧
    O.inducedMap (component2 q (fun E => ϱ • G.up (j + 1) E) (evenLinearForm (survives g 0)) (evenLinearForm (survives g 1)) s) =
      O.Z.F γ (pencilLine p (reduceCoeffs (survives g 0)) (reduceCoeffs (survives g 1)) s) ⊞₂
        ϱ • (O.G' (survives g 0) ⊞₂ O.G' (survives g 1)) :=
  ProjectiveGram.matches_growth_and_graph_smul_up h hG hq g s

theorem Lift.map_projective_evaluation (hq : O.Lift ϱ γ q) (g : LinearGroup p j) (C : Finset (OnePoint (ZMod p))) (s) :
    O.inducedMap (fibreInterp p C (component2 q (fun E => ϱ • G.up (j + 1) E) (evenLinearForm (survives g 0)) (evenLinearForm (survives g 1))) s) =
      ((C.card : ℝ≥0) * ϱ) • (O.G' (survives g 0) ⊞₂ O.G' (survives g 1)) ⊞₂
        fibreInterp p C (fun v => O.Z.F γ (pencilLine p (reduceCoeffs (survives g 0)) (reduceCoeffs (survives g 1)) v)) s := by
  rw [box_comm]
  exact (ProjectiveGram.fibre_interp_mem_and_graph_eq h hG hq g C s).2

variable {E₁ E₂ : SampleDomain → ZMod (p ^ (j + 1))} (hE : Uniform2 (pair2 E₁ E₂))
  (C : Finset (OnePoint (ZMod p)))

include hE

private theorem rename_shiftedStep_eq_scaledShift (hq : O.Lift ϱ γ q) {σ : RenamingGroup} (h1 : rename2 σ E₁ = evenLinearForm (survives (1 : LinearGroup p j) 0))
    (h2 : rename2 σ E₂ = evenLinearForm (survives (1 : LinearGroup p j) 1)) (v) :
    σ • component2 q (fun E => ϱ • G.up (j + 1) E) E₁ E₂ v =
      ProjectiveGram.scaledShiftFamily q (fun E => ϱ • G.up (j + 1) E) 1 v := by
  rw [ProjectiveGram.smul_shifted_step_eq_rename hq.symmetric2.eqv (lift_smul_up_zero h hG O ϱ).symmetric2.eqv hE σ v, h1, h2]

theorem Lift.fibreInterp_add_fixed (hq : O.Lift ϱ γ q) {Δ : Type} {Z : SampleDomain → Δ}
    (hDataZ : Indep (pair2 E₁ E₂) Z)
    (y : OnePoint (ZMod p) → W.M.F) (hy : ∀ v ∈ C, Invariant2 Z (y v)) (s) :
    fibreInterp p C (fun v => component2 q (fun E => ϱ • G.up (j + 1) E) E₁ E₂ v ⊞₂ y v) s =
      fibreInterp p C (component2 q (fun E => ϱ • G.up (j + 1) E) E₁ E₂) s ⊞₂ fibreInterp p C y s := by
  obtain ⟨σ, h1, h2, I, hI, hLiftSpec⟩ := ProjectiveGram.exists_rename_pair_and_independent hE hDataZ
  have hoff : ∀ v ∈ C, AvoidsLevelCoordinates p j (σ • y v) := fun v hvC =>
    ⟨I, Invariant2.supported_on_of_depends_on (Invariant2.smul (hy v hvC) σ) hI, hLiftSpec⟩
  apply MulAction.injective σ
  dsimp only
  rw [smul_projective_op, smul_box2, smul_projective_op, smul_projective_op]
  simp only [smul_box2, rename_shiftedStep_eq_scaledShift h hG hE hq h1 h2]
  exact ProjectiveGram.split h hG hq C hoff s

theorem Lift.controlledApprox_fibreInterp (hq : O.Lift ϱ γ q) (h3 : 3 ≤ C.card) {s} (hs : s ∉ C) :
    ControlledApprox (familyPrefixPartitionSum W (j + 1) ![E₁, E₂]) (fibreInterp p C (component2 q (fun E => ϱ • G.up (j + 1) E) E₁ E₂) s)
      (((C.card : ℝ≥0) * ϱ) • pairedWindowLift D η l j E₁ E₂ ⊞₂
        projectiveEndpointSupport D η l j γ C E₁ E₂ s) ∧
    ∀ t : ℝ≥0, InFixedPolar (fibreInterp p C (component2 q (fun E => ϱ • G.up (j + 1) E) E₁ E₂) s ⊞₂
      t • familyPrefixPartitionSum W (j + 1) ![E₁, E₂]) := by
  have hy := lift_smul_up_zero h hG O ϱ
  refine (shiftedStep_norm_and_approx h hq.weight3 hq.symmetric2.eqv hy.symmetric2.eqv hq.controlled_approx_of_same_point hy.controlled_approx_of_same_point hE C s).2 (le_of_eq ?_) h3 hs
  obtain ⟨σ, h1, h2⟩ := ProjectiveGram.exists_renaming_of_fiberCount_eq hE
  have hc := (exists_projective_norm_integrand C).choose_spec.2.2 _ O.Z _ _
    (ProjectiveGram.generator_forms_independent (1 : LinearGroup p j)) γ hq.weight3 s
  rw [extendedGroupLaw O h hG] at hc
  rw [← ProjectiveGram.norm_from_zero_rename σ, smul_projective_op, funext (rename_shiftedStep_eq_scaledShift h hG hE hq h1 h2),
    ProjectiveGram.norm_from_zero_lift_formula h hG hq 1 C s]
  congr 1
  exact hc.symm

theorem Lift.lift_levelStep_bound {G' : LevelFunction W (j + 1)} (hG' : O.Lift 1 (windowIndicator η l) G') {α : ℝ≥0}
    (hα : α ≤ 1)
    (hk : 2 * Real.exp (dyadicScale η) ≤ C.card * α) (s) :
    let interpolated : ℝ≥0 → LevelFunction W (j + 1) := fun α E => (1 - α) • G.up (j + 1) E ⊞₂ α • G' E
    let c : ℝ≥0 := (lo η l).toNNReal
    let x := fun v => c • component2 (interpolated α) (G.up (j + 1)) E₁ E₂ v
    norm2 (fibreInterp p C x s) ^ 2 =
      C.card ^ 2 * norm2 (x s) ^ 2 - 2 * C.card * α * lo η l * (upperWindow η l - lo η l) +
      (upperWindow η l ^ 2 - lo η l ^ 2) ∧
    dist (fibreInterp p C x s) ((C.card : ℝ≥0) • x s) ^ 2 = upperWindow η l ^ 2 - lo η l ^ 2 ∧
    dist (((C.card : ℝ≥0) * c)⁻¹ • fibreInterp p C x s)
      (component2 (interpolated (α - (C.card : ℝ≥0)⁻¹)) (interpolated (C.card : ℝ≥0)⁻¹) E₁ E₂ s) ≤
      η * √(2 * dyadicScale η) / C.card := by
  intro interpolated c x
  obtain ⟨σ, h1, h2⟩ := ProjectiveGram.exists_renaming_of_fiberCount_eq (j := j) hE
  have hInvCardLe : (C.card : ℝ≥0)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ <| by
    contrapose! hk
    simp [Nat.lt_one_iff.1 (by exact_mod_cast hk), Real.exp_pos]
  have hSymmEqv := (lift_smul_up_zero h hG O c).symmetric2.eqv
  have eA := ((ProjectiveGram.lift_level_step h hG hG' hα).smul h hG c).symmetric2.eqv
  have hx : ∀ v, σ • x v = ProjectiveGram.scaledShiftFamily (fun E => c • ProjectiveGram.interpolated G G' α E)
      (fun E => c • G.up (j + 1) E) 1 v := fun v => by
    change σ • x v = component2 _ _ (evenLinearForm (survives (1 : LinearGroup p j) 0)) (evenLinearForm (survives (1 : LinearGroup p j) 1)) v
    rw [← h1, ← h2, ← ProjectiveGram.smul_shifted_step_eq_rename eA hSymmEqv hE σ v]
    congr 1
    induction v using OnePoint.rec <;> simp [x, component2, smul_box, interpolated]
  have hH : σ • fibreInterp p C x s = fibreInterp p C (ProjectiveGram.scaledShiftFamily (fun E => c • ProjectiveGram.interpolated G G' α E)
      (fun E => c • G.up (j + 1) E) 1) s := by rw [smul_projective_op, funext hx]
  obtain ⟨hFactorEq, hIdentity, hAevalTower⟩ := ProjectiveGram.level_step_projective_estimate h hG hG' hα 1 C hk s
  refine ⟨?_, ?_, ?_⟩
  · rw [← ProjectiveGram.norm_from_zero_rename σ (fibreInterp p C x s), hH, ← ProjectiveGram.norm_from_zero_rename σ (x s), hx]; exact hFactorEq
  · rw [← dist_smul σ, smul_comm σ, hH, hx]; exact hIdentity
  · rw [← dist_smul σ, smul_comm σ _ (fibreInterp p C x s), hH,
      ProjectiveGram.smul_shifted_step_eq_rename (ProjectiveGram.lift_level_step h hG hG' (tsub_le_self.trans hα)).symmetric2.eqv
        (ProjectiveGram.lift_level_step h hG hG' hInvCardLe).symmetric2.eqv hE σ s, h1, h2]
    exact hAevalTower

set_option linter.unusedVariables false in
theorem Lift.dist_fibreInterp_card_smul_le (hq : O.Lift (upperThreshold η l) (energy η l) q) (h3 : 3 ≤ C.card) (s) :
    let Φ := component2 q (fun E => upperThreshold η l • G.up (j + 1) E) E₁ E₂
    dist (fibreInterp p C Φ s) ((C.card : ℝ≥0) • Φ s) ≤ 7 * l * √(dyadicScale η) := by
  intro Φ
  obtain ⟨σ, h1, h2⟩ := ProjectiveGram.exists_renaming_of_fiberCount_eq (j := j) hE
  have hΦ := rename_shiftedStep_eq_scaledShift h hG hE hq h1 h2
  rw [← dist_smul σ, smul_comm σ, smul_projective_op, funext hΦ, hΦ]
  exact ProjectiveGram.energy_lift_projective_estimate h hG hq 1 C s

end GrowthActionCompatibility

end AuxiliaryTheory.PrimeCoordinates
