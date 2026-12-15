/- Reading edition
Bounds distances between tower combinations for common approximations, produces a
stabilizer-fixed point near all of them, and controls the projected cut box at six against
the tower level.
-/

module
public import P.PrimeCoordinates.T.TaggedSlotPerturbationAndAssemblyPart2
public import P.Arithmetic.E.ExplicitScaleRegimeBoundsPart2
public import P.PrimeCoordinates.P.ProjectedSixOrbitTowerBoundsPart2
public import P.PrimeCoordinates.A.ApproxShiftInvarianceDistanceBoundsPart2

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.EquivariantPartitions
variable [ArithmeticCore.Scales.logT]
open MetricCone TowerApproximation
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} [W.IsDense] {Γ Δ : Type} {n : ℕ}
section AdmissibleFamily
variable {lam η τ κ ℓ δ π : ℝ} {T : TowerConstants2 W n lam η} (ok : withinBounds (p ^ n) lam η τ κ ℓ) (hp : 7 ≤ p) {j : ℕ} (hj : j < n)
  {yh : (SampleDomain → ZMod (p ^ n)) → W.M.F} (mid : TowerSandwichBounds T j δ yh) {E₁ E₂ : SampleDomain → ZMod (p ^ n)} (hE : Uniform2 (pair2 E₁ E₂))
  {cutAtSix : W.M.F} (hBoundE2 : cutAtSix = cutThreePointAtSix (upperLevel η lam) fun v => yh (linearCombo E₁ E₂ (sampleDegrees v)) ⊞₂ lam.toNNReal • T.G j E₂)
  (hπ : norm2 (fixedProj cutAtSix) ≤ π)
include mid hE
include ok hp hj hBoundE2 hπ
end AdmissibleFamily
variable {s : Sc} {T : TowerConstants2 W n s.lam (ArithmeticCore.Scales.etaOfScale s)} {κ ℓ δ : ℝ} (ok : withinBounds (p ^ n) s.lam (ArithmeticCore.Scales.etaOfScale s) (2 * s.J⁻¹ ^ 4) κ ℓ)
  (hp : 7 ≤ p) {j : ℕ} (hj : j < n) {q q' : ℕ} [NeZero q] [NeZero q'] (B : Box q q') (sz : TranscendenceBasisAlgSize s (p ^ n) q q')
  {yh : (SampleDomain → ZMod (p ^ n)) → W.M.F} (mid : TowerSandwichBounds T j δ yh)
include ok hj mid
omit hp in
theorem _root_.ArithmeticCore.Scales.dist_box_of_common_approximations {E₁ E₂ E₁' E₂' : SampleDomain → ZMod (p ^ n)} {V₁ V₂ : SampleDomain → ℤ} (h₁ : PrimePowerApproximation s E₁ V₁) (h₂ : PrimePowerApproximation s E₂ V₂)
    (h₁' : PrimePowerApproximation s E₁' V₁) (h₂' : PrimePowerApproximation s E₂' V₂) :
    dist (yh E₁ ⊞₂ s.lambdaNNReal • T.G j E₂) (yh E₁' ⊞₂ s.lambdaNNReal • T.G j E₂') ≤ 2 * δ + 2 * (s.lam * κ) := by
  have := ok.conditionalEntropy_le_error_bound.controlled_approx_of_same_point mid.eqv mid.up h₁.1 h₁'.1 (approx_disagreement_prob_le h₁ h₁')
  rw [ok.coe_lambda_to_nnreal] at this
  linarith [dist_box_eq_of_compatible (yh E₁) (s.lambdaNNReal • T.G j E₂) (yh E₁') (s.lambdaNNReal • T.G j E₂'), ArithmeticCore.Scales.dist_scaled_G_of_same_approximation (T := T) ok hj h₂ h₂']
include sz in
omit hp in
theorem _root_.ArithmeticCore.Scales.exists_fixed_box_approximation {E₁ E₂ : SampleDomain → ZMod (p ^ n)} (h₁ : PrimePowerApproximation s E₁ (lift2 B.X)) (h₂ : PrimePowerApproximation s E₂ (lift2 B.Y)) :
    ∃ z : W.M.F, Invariant2 (pair2 B.X B.Y) z ∧ ∀ E₁' E₂', PrimePowerApproximation s E₁' (lift2 B.X) → PrimePowerApproximation s E₂' (lift2 B.Y) →
      dist z (yh E₁' ⊞₂ s.lambdaNNReal • T.G j E₂') ≤ 4 * δ + 4 * (s.lam * κ) := by
  have hPairBound := (B.exists_uniform_multiplier_of_lifts sz.two sz.two_le_qPrime).1
  refine ⟨stabilizerProj (pair2 B.X B.Y) (yh E₁ ⊞₂ s.lambdaNNReal • T.G j E₂), fixed_proj _ _, fun E₁' E₂' h₁' h₂' => ?_⟩
  have controlled_approx_of_same_point := dist_proj_le_of_stabilizer_bound (pair2 B.X B.Y) (yh E₁ ⊞₂ s.lambdaNNReal • T.G j E₂) (δ := 2 * δ + 2 * (s.lam * κ)) fun g hg => by
    rw [smul_box2, mid.eqv g _ h₁.1, smul_comm g, (T.up_symmetric j hj.le).eqv g _ h₂.1]
    exact ArithmeticCore.Scales.dist_box_of_common_approximations ok hj mid (approx_rename_of_fixed h₁ hPairBound (by prove_determined_by) hg) (approx_rename_of_fixed h₂ hPairBound (by prove_determined_by) hg) h₁ h₂
  exact (dist_triangle_left _ _ _).trans ((add_le_add controlled_approx_of_same_point (ArithmeticCore.Scales.dist_box_of_common_approximations ok hj mid h₁ h₂ h₁' h₂')).trans_eq (by ring))
include hp sz
theorem _root_.ArithmeticCore.Scales.exists_fixed_box_with_cut_bound : ∃ z : W.M.F, Invariant2 (pair2 B.X B.Y) z ∧
    (∀ E₁ E₂, PrimePowerApproximation s E₁ (lift2 B.X) → PrimePowerApproximation s E₂ (lift2 B.Y) →
      dist z (yh E₁ ⊞₂ s.lambdaNNReal • T.G j E₂) ≤ 4 * δ + 4 * (s.lam * κ)) ∧
    ∀ π e γ Q, 4 * δ + 4 * (s.lam * κ) ≤ e → norm2 (fixedProj (cutBoxAtSix (upperLevel (ArithmeticCore.Scales.etaOfScale s) s.lam) B z)) ≤ π →
      norm2 (fixedProj (stabilizerProj B.pointAtSix (cutBoxAtSix (upperLevel (ArithmeticCore.Scales.etaOfScale s) s.lam) B z))) ≤ π →
      π + 3 * e + (3 * δ + 2 * √(20 * s.lam * ℓ * (π + 3 * e)) + 2 * s.lam * κ) ≤ γ → 2 * s.lam * √(n + 1) ≤ Q →
      ∀ E, PrimePowerApproximation s E (lift2 B.pointAtSix) →
        dist (stabilizerProj B.pointAtSix (cutBoxAtSix (upperLevel (ArithmeticCore.Scales.etaOfScale s) s.lam) B z)) (T.q j E) ≤ 3 * e + √(γ * (4 * Q + γ)) + 2 * s.lam * κ := by
  have uXY := B.exists_uniform_multiplier_of_lifts sz.two sz.two_le_qPrime
  obtain ⟨hNondegB, hNondegY, hShiftedIndep⟩ := nondegenerate_pair_iff.1 (sz.nondegenerate_shifted_pair B 6)
  have sh := sz.share
  have hSizeSpec := sz.error_nonneg
  obtain ⟨sizeParam, hSizeLower, hSizeUpper⟩ := sz.eventually_sizeParams_of_large_radius _ hNondegB
  obtain ⟨updatedFamily, us, is, hCouplingError⟩ := exists_indep_coupling_le_error (V := project2 _ (lift2 (shiftedX B 6))) hShiftedIndep (fun _ _ e => by rw [project2, project2, lift2, lift2, e]) hSizeLower
  obtain ⟨E₀, u₀, p₀⟩ := sz.approximate_Y _ hNondegY
  obtain ⟨E₂, hESecondLaw, i₂, p₂⟩ := exists_indep_coupling_le_error (V := project2 _ (lift2 B.Y)) is.symm (by prove_determined_by) u₀
  replace hCouplingError := hCouplingError.trans hSizeUpper
  replace p₂ := p₂.trans p₀
  have hESecondIndepPair : Indep E₂ (pair2 updatedFamily (shiftedX B 6)) := indep_of_determined_left i₂ (fst_factors_through_pair _ _)
  set E₁ := linearCombo updatedFamily E₂ (-6)
  have hE : Uniform2 (pair2 E₁ E₂) := nondegenerate_line_point_pair (nondegenerate_pair_linear_forms us hESecondLaw (indep_of_determined_right hESecondIndepPair (fst_factors_through_pair _ _)).symm) _
  have hComboAtSix : linearCombo E₁ E₂ 6 = updatedFamily := funext fun ω => by simp [E₁, linearCombo]
  have p₁ := sz.linePoint_neg_six_error_le B hCouplingError p₂
  have hApproxY : PrimePowerApproximation s E₂ (lift2 B.Y) := ⟨hESecondLaw, by linarith⟩
  have hSampleApprox : ∀ v : Fin 3, PrimePowerApproximation s (linearCombo E₁ E₂ (sampleDegrees v)) (lift2 (shiftedX B (sampleDegrees v))) := fun v =>
    ⟨(nondegenerate_pair_iff.1 (nondegenerate_line_point_pair hE _)).1, by linarith [sz.linePoint_shift_error_le B p₁ p₂ (sampleDegrees_le_six v)]⟩
  obtain ⟨z, hzMem, controlled_approx_of_same_point⟩ := ArithmeticCore.Scales.exists_fixed_box_approximation ok hj B sz mid ⟨(nondegenerate_pair_iff.1 hE).1, by linarith⟩ hApproxY
  refine ⟨z, hzMem, controlled_approx_of_same_point, fun π e γ Q he hπ hπ' hγ hQ E hat => ?_⟩
  set u := cutBoxAtSix (upperLevel (ArithmeticCore.Scales.etaOfScale s) s.lam) B z
  have hFixedU : Invariant2 (pair2 B.X B.Y) u := fixed_cut_three_point hp uXY.1 (fun v => fixedByStabilizer_shift_action B hzMem _) _
  set cutAtSix := cutThreePointAtSix (upperLevel (ArithmeticCore.Scales.etaOfScale s) s.lam) fun v => yh (linearCombo E₁ E₂ (sampleDegrees v)) ⊞₂ s.lambdaNNReal • T.G j E₂ with hBoundE2
  have hSampleFixed : ∀ v : Fin 3, Invariant2 (pair2 E₁ E₂) (yh (linearCombo E₁ E₂ (sampleDegrees v)) ⊞₂ s.lambdaNNReal • T.G j E₂) := fun v =>
    fixed_box (fixedByStabilizer_yh_linePoint mid hE _) (fixed_smul (((T.up_symmetric j hj.le).eqv.perm_apply_eq_of_fixes_torsion hESecondLaw).mono (snd_factors_through_pair _ _)) _)
  have close : dist cutAtSix u ≤ 3 * e := by
    refine (dist_cut_three_point_le_sum hp hE.1 uXY.1 hSampleFixed (fun v => fixedByStabilizer_shift_action B hzMem _) _).trans
      ((Finset.sum_le_card_nsmul _ _ e fun v _ => ?_).trans_eq (by simp))
    have := (controlled_approx_of_same_point _ _ (sz.approx_shiftedX_rename_inv B (hSampleApprox v)) (sz.approx_Y_rename_inv B hApproxY (sampleDegrees v))).trans he
    rwa [← _root_.dist_smul (B.g (sampleDegrees v)), smul_box2, smul_comm (B.g _), mid.eqv _ _ ((hSampleApprox v).1.rename2 _),
      (T.up_symmetric j hj.le).eqv _ _ (hESecondLaw.rename2 _), rename_inv_cancel, rename_inv_cancel, dist_comm] at this
  have close' : dist (stabilizerProj updatedFamily cutAtSix) (stabilizerProj (shiftedX B 6) u) ≤ 3 * e := by
    rw [← proj_eq_of_indep_factor hESecondIndepPair (fst_factors_through_pair _ _) ((fixed_cut_three_point hp hE.1 hSampleFixed _).mono
        (pair_determinedBy_restrict_union (line_point_factors_through (snd_factors_through_pair _ _) (fst_factors_through_pair _ _) _) (fst_factors_through_pair _ _))),
      ← proj_eq_of_indep_factor is.symm (snd_factors_through_pair _ _) (hFixedU.mono (pair_determined_by_shifted_pair B 6))]
    exact (dist_proj_le2 _ _ _).trans close
  have hCombinedBound := (norm_global_proj_le_add_dist _ _).trans (add_le_add hπ close)
  have low := approx_shift_stabilizerProj_at_six ok hp hj mid hE hBoundE2 hCombinedBound (by positivity)
  have high := approx_le_orbitExtension_at_six ok hp hj mid hE hBoundE2 hCombinedBound
  rw [hComboAtSix] at low high
  have hLamKappaNonneg : 0 ≤ 2 * s.lam * κ := by have := ok.lam_nonneg; have := ok.kappa_nonneg; positivity
  have main := dist_le_of_approx_shift_and_le (T.q_equivariant j hj) (T.q_le_integrated_column_dimension j hj) us (fixed_proj updatedFamily cutAtSix) low
    (fun E E' h => (high E E' h).trans (le_add_of_nonneg_right hLamKappaNonneg))
    ((add_le_add_left ((norm_global_proj_le_add_dist _ _).trans (add_le_add hπ' close')) _).trans hγ) ((T.q_norm_le j hj _ us).trans hQ)
  have last := (ok.conditionalEntropy_le_error_bound.dist_le_of_le (T.q_equivariant j hj).eqv (T.q_le_integrated_column_dimension j hj) us hat.1
    (approx_disagreement_prob_le ⟨us, hCouplingError.trans (by linarith)⟩ hat)).trans (mul_le_mul_of_nonneg_right ok.upper_scale_le ok.kappa_nonneg)
  exact (dist_triangle4 _ _ _ _).trans (add_le_add_three (dist_comm (stabilizerProj updatedFamily cutAtSix) _ ▸ close') main last)
end AuxiliaryTheory.PrimeCoordinates.EquivariantPartitions
