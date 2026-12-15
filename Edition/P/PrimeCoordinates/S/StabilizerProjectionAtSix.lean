/- Reading edition
Combines approximate shift invariance and orbit bounds to construct a stabilizer-fixed
approximation and estimate its projected cut at the sixth line point.
-/

module

public import P.PrimeCoordinates.P.ProjectedTowerApproximationBounds

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.EquivariantPartitions
open MetricCone TowerApproximation

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} [W.IsDense] {Γ Δ : Type} {n : ℕ}

omit [NeZero p] in
theorem dist_le_of_approx_shift_and_le [Fintype Γ] [AddCommGroup Γ] {x : (SampleDomain → Γ) → W.M.F} (hx : EquivariantPolarFamily x) {ϱ : ℝ≥0}
    (h : Le x fun E => ϱ • partitionValue W E) {E : SampleDomain → Γ} (hE : Uniform2 E) {y : W.M.F} (hy : Invariant2 E y) {β γ Q : ℝ}
    (low : ApproxShiftInvariant β x E id y) (high : ApproxLe β (orbitExtension E y) x) (hγ : norm2 (fixedProj y) + β ≤ γ) (hQ : norm2 (x E) ≤ Q) :
    dist y (x E) ≤ √(γ * (4 * Q + γ)) := by
  obtain ⟨eqv, base⟩ := orbit_extension_eqv_and_base hE hy
  have hNormSqSubLe : norm2 (x E) ^ 2 - β * norm2 (x E) ≤ pairing2 (x E) y := gram_lower_of_approx_shift hx h hE.1 (f := id) hE hy low
  have hHighBound := norm_le_of_approx_le eqv hx high hE
  rw [base] at hHighBound
  obtain ⟨E', hEPrime, i'⟩ := exists_nondegenerate_indep Γ hE.1
  have hBetaNonneg : 0 ≤ β := dist_nonneg.trans (low E' hEPrime i')
  have p0 := normOf_nonneg (fixedProj y)
  have x0 := normOf_nonneg (x E)
  have sq : norm2 y ^ 2 ≤ (norm2 (x E) + γ) ^ 2 := pow_le_pow_left₀ (normOf_nonneg y) (by linarith) 2
  refine Real.le_sqrt_of_sq_le ?_
  rw [dist_sq_eq_norm_sq_sub_inner, inner_comm]
  nlinarith [mul_le_mul_of_nonneg_left hQ (by linarith : 0 ≤ γ), mul_le_mul_of_nonneg_right (by linarith : β ≤ γ) x0]

section AdmissibleFamily
variable {lam η τ κ ℓ δ π : ℝ} {T : TowerConstants2 W n lam η} (ok : withinBounds (p ^ n) lam η τ κ ℓ) (hp : 7 ≤ p) {j : ℕ} (hj : j < n)
  {yh : (SampleDomain → ZMod (p ^ n)) → W.M.F} (mid : TowerSandwichBounds T j δ yh) {E₁ E₂ : SampleDomain → ZMod (p ^ n)} (hE : Uniform2 (pair2 E₁ E₂))
  {cutAtSix : W.M.F} (hBoundE2 : cutAtSix = cutThreePointAtSix (upperLevel η lam) fun v => yh (linearCombo E₁ E₂ (sampleDegrees v)) ⊞₂ lam.toNNReal • T.G j E₂)
  (hπ : norm2 (fixedProj cutAtSix) ≤ π)
include mid hE
omit [W.IsDense] in
theorem fixedByStabilizer_yh_linePoint (v : ℤ) : Invariant2 (pair2 E₁ E₂) (yh (linearCombo E₁ E₂ v)) :=
  (mid.eqv.perm_apply_eq_of_fixes_torsion (nondegenerate_pair_iff.1 (nondegenerate_line_point_pair hE v)).1).mono (line_point_factors_through (fst_factors_through_pair _ _) (snd_factors_through_pair _ _) v)
include ok hp hj hBoundE2 hπ
theorem approx_shift_stabilizerProj_at_six (hτ : 0 ≤ τ) :
    ApproxShiftInvariant (3 * δ + 2 * √(20 * lam * ℓ * π) + 2 * lam * κ) (T.q j) (linearCombo E₁ E₂ 6) id (stabilizerProj (linearCombo E₁ E₂ 6) cutAtSix) :=
  tower_shift_bound_of_three_moves ok hp hj (.inr rfl) hE.1 (nondegenerate_pair_iff.1 hE).2.1 (snd_factors_through_pair _ _) (fst_factors_through_pair _ _)
    (fun v => fixedByStabilizer_yh_linePoint mid hE (sampleDegrees v)) (fun _ _ hL iL => mid.low _ _ (nondegenerate_pair_linear_forms hL (nondegenerate_pair_iff.1 (nondegenerate_line_point_pair hE _)).1
      (indep_of_determined_right iL (line_point_factors_through (fst_factors_through_pair _ _) (snd_factors_through_pair _ _) _)))) hBoundE2 hπ
    (line_point_factors_through (fst_factors_through_pair _ _) (snd_factors_through_pair _ _) 6) ((prob_eq_zero_of_impossible fun _ h => h rfl).trans_le hτ)
theorem approx_le_orbitExtension_at_six :
    ApproxLe (3 * δ + 2 * √(20 * lam * ℓ * π)) (orbitExtension (linearCombo E₁ E₂ 6) (stabilizerProj (linearCombo E₁ E₂ 6) cutAtSix)) (T.q j) := by
  have hG := T.up_symmetric j hj.le
  have hq := T.q_equivariant j hj
  obtain ⟨A, hA, hi⟩ := exists_nondegenerate_indep (ZMod (p ^ n) × ZMod (p ^ n)) hE.1
  set A₁ : SampleDomain → ZMod (p ^ n) := fun ω => (A ω).1
  set A₂ : SampleDomain → ZMod (p ^ n) := fun ω => (A ω).2
  replace hA : Uniform2 (pair2 A₁ A₂) := hA
  replace hi : Indep (pair2 A₁ A₂) (pair2 E₁ E₂) := hi
  obtain ⟨σ, σ₁, σ₂, σA⟩ := exists_rename_add_independent_pair hE hi.symm (fst_factors_through_pair A₁ A₂) (snd_factors_through_pair A₁ A₂)
  have hNondegASecond := (nondegenerate_pair_iff.1 hA).2.1
  have hNondegESecond := (nondegenerate_pair_iff.1 hE).2.1
  have fL : ∀ s, determinedBy (linearCombo A₁ A₂ s) (pair2 A₁ A₂) := line_point_factors_through (fst_factors_through_pair _ _) (snd_factors_through_pair _ _)
  have fL' : ∀ s, determinedBy (linearCombo E₁ E₂ s) (pair2 E₁ E₂) := line_point_factors_through (fst_factors_through_pair _ _) (snd_factors_through_pair _ _)
  have hNondegComboA : ∀ s, Uniform2 (linearCombo A₁ A₂ s) := fun s => (nondegenerate_pair_iff.1 (nondegenerate_line_point_pair hA s)).1
  have hNondegComboE : ∀ s, Uniform2 (linearCombo E₁ E₂ s) := fun s => (nondegenerate_pair_iff.1 (nondegenerate_line_point_pair hE s)).1
  have hNondegComboPair : ∀ s, Uniform2 (pair2 (linearCombo E₁ E₂ s) (linearCombo A₁ A₂ s)) := fun s =>
    nondegenerate_pair_linear_forms (hNondegComboE s) (hNondegComboA s) (hi.symm.mono (fL' s) (fL s))
  have hRenameComboA : ∀ s, rename2 σ (linearCombo A₁ A₂ s) = linearCombo A₁ A₂ s := fun s => rename_eq_of_factors_through σA (fL s)
  have hRenameComboE : ∀ s, rename2 σ (linearCombo E₁ E₂ s) = fun ω => linearCombo E₁ E₂ s ω + linearCombo A₁ A₂ s ω := fun s => by
    rw [rename_line_point, σ₁, σ₂, line_point_add]
  have hFixedByPairE : Invariant2 (pair2 E₁ E₂) cutAtSix := hBoundE2 ▸ fixed_cut_three_point hp hE.1
    (fun v => fixed_box (fixedByStabilizer_yh_linePoint mid hE _) (fixed_smul ((hG.eqv.perm_apply_eq_of_fixes_torsion hNondegESecond).mono (snd_factors_through_pair _ _)) _)) _
  have main := dist_tower_at_six_le ok hp hj (.inl rfl) hA hi hNondegESecond (snd_factors_through_pair _ _) (fun v => fixedByStabilizer_yh_linePoint mid hE (sampleDegrees v)) σ (δ := δ)
    ?_ (fun v => ?_) hBoundE2 hπ
  rotate_left
  · rw [smul_box2, hG.eqv σ _ hNondegASecond, hG.eqv σ _ hNondegESecond, σ₂, rename_eq_of_factors_through σA (snd_factors_through_pair _ _), box_comm, box_comm (T.G j A₂)]
    exact T.G_le_self j hj.le _ _ (nondegenerate_pair_linear_forms hNondegESecond hNondegASecond (hi.symm.mono (snd_factors_through_pair _ _) (snd_factors_through_pair _ _)))
  · rw [smul_box2, smul_comm σ, (T.prepend_digit_symmetric j hj).eqv σ _ (hNondegComboA _), hRenameComboA, mid.eqv σ _ (hNondegComboE _), hRenameComboE, box_comm,
      box_comm (_ • T.f j _)]
    exact mid.high _ _ (hNondegComboPair _)
  have part : rename2 σ (pair2 (linearCombo A₁ A₂ 6) (linearCombo E₁ E₂ 6)) = pair2 (linearCombo A₁ A₂ 6) fun ω => linearCombo E₁ E₂ 6 ω + linearCombo A₁ A₂ 6 ω :=
    funext fun ω => Prod.ext (congrFun (hRenameComboA 6) ω) (congrFun (hRenameComboE 6) ω)
  have proj := (dist_smul_proj_le_of_same_fibers (g := σ) (Z := pair2 (linearCombo A₁ A₂ 6) (linearCombo E₁ E₂ 6)) (part ▸ by prove_determined_by) (part ▸ fun ω ω' e =>
    Prod.ext (Prod.mk.inj e).1 (add_right_cancel ((Prod.mk.inj e).2.trans (by rw [(Prod.mk.inj e).1])))) _).trans main
  rw [proj_pair_box_of_indep (nondegenerate_pair_iff.1 (nondegenerate_line_point_pair hA 6)).2.2 (indep_line_point_pair hi 6) (fL' 6) (hq.outputNode _ (hNondegComboA 6)) (hq.eqv.perm_apply_eq_of_fixes_torsion (hNondegComboA 6))
    ((hG.outputNode _ hNondegASecond).smul _) (fixed_smul (hG.eqv.perm_apply_eq_of_fixes_torsion hNondegASecond) _) hFixedByPairE, smul_box2, hq.eqv σ _ (hNondegComboA 6), hRenameComboA] at proj
  obtain ⟨eqv, base⟩ := orbit_extension_eqv_and_base (hNondegComboE 6) (fixed_proj (linearCombo E₁ E₂ 6) cutAtSix)
  refine approx_le_of_one_uniform_pair eqv hq.eqv (hNondegComboPair 6) ?_
  rwa [← hRenameComboE, orbit_extension_apply_smul (fixed_proj _ cutAtSix), base, box_comm, box_comm _ (T.q j _)]
end AdmissibleFamily

variable {s : Sc} {T : TowerConstants2 W n s.lam s.etaOfScale} {κ ℓ δ : ℝ} (ok : withinBounds (p ^ n) s.lam s.etaOfScale (2 * s.J⁻¹ ^ 4) κ ℓ)
  (hp : 7 ≤ p) {j : ℕ} (hj : j < n) {q q' : ℕ} [NeZero q] [NeZero q'] (B : Box q q') (sz : TranscendenceBasisAlgSize s (p ^ n) q q')
  {yh : (SampleDomain → ZMod (p ^ n)) → W.M.F} (mid : TowerSandwichBounds T j δ yh)
include ok hj mid
omit hp in
theorem dist_box_of_common_approximations {E₁ E₂ E₁' E₂' : SampleDomain → ZMod (p ^ n)} {V₁ V₂ : SampleDomain → ℤ} (h₁ : PrimePowerApproximation s E₁ V₁) (h₂ : PrimePowerApproximation s E₂ V₂)
    (h₁' : PrimePowerApproximation s E₁' V₁) (h₂' : PrimePowerApproximation s E₂' V₂) :
    dist (yh E₁ ⊞₂ s.lambdaNNReal • T.G j E₂) (yh E₁' ⊞₂ s.lambdaNNReal • T.G j E₂') ≤ 2 * δ + 2 * (s.lam * κ) := by
  have := ok.conditionalEntropy_le_error_bound.controlled_approx_of_same_point mid.eqv mid.up h₁.1 h₁'.1 (approx_disagreement_prob_le h₁ h₁')
  rw [ok.coe_lambda_to_nnreal] at this
  linarith [dist_box_eq_of_compatible (yh E₁) (s.lambdaNNReal • T.G j E₂) (yh E₁') (s.lambdaNNReal • T.G j E₂'), dist_scaled_G_of_same_approximation (T := T) ok hj h₂ h₂']

include sz in
omit hp in
theorem exists_fixed_box_approximation {E₁ E₂ : SampleDomain → ZMod (p ^ n)} (h₁ : PrimePowerApproximation s E₁ (lift2 B.X)) (h₂ : PrimePowerApproximation s E₂ (lift2 B.Y)) :
    ∃ z : W.M.F, Invariant2 (pair2 B.X B.Y) z ∧ ∀ E₁' E₂', PrimePowerApproximation s E₁' (lift2 B.X) → PrimePowerApproximation s E₂' (lift2 B.Y) →
      dist z (yh E₁' ⊞₂ s.lambdaNNReal • T.G j E₂') ≤ 4 * δ + 4 * (s.lam * κ) := by
  have hPairBound := (B.exists_uniform_multiplier_of_lifts sz.two sz.two_le_qPrime).1
  refine ⟨stabilizerProj (pair2 B.X B.Y) (yh E₁ ⊞₂ s.lambdaNNReal • T.G j E₂), fixed_proj _ _, fun E₁' E₂' h₁' h₂' => ?_⟩
  have controlled_approx_of_same_point := dist_proj_le_of_stabilizer_bound (pair2 B.X B.Y) (yh E₁ ⊞₂ s.lambdaNNReal • T.G j E₂) (δ := 2 * δ + 2 * (s.lam * κ)) fun g hg => by
    rw [smul_box2, mid.eqv g _ h₁.1, smul_comm g, (T.up_symmetric j hj.le).eqv g _ h₂.1]
    exact dist_box_of_common_approximations ok hj mid (approx_rename_of_fixed h₁ hPairBound (by prove_determined_by) hg) (approx_rename_of_fixed h₂ hPairBound (by prove_determined_by) hg) h₁ h₂
  exact (dist_triangle_left _ _ _).trans ((add_le_add controlled_approx_of_same_point (dist_box_of_common_approximations ok hj mid h₁ h₂ h₁' h₂')).trans_eq (by ring))

include hp sz
theorem exists_fixed_box_with_cut_bound : ∃ z : W.M.F, Invariant2 (pair2 B.X B.Y) z ∧
    (∀ E₁ E₂, PrimePowerApproximation s E₁ (lift2 B.X) → PrimePowerApproximation s E₂ (lift2 B.Y) →
      dist z (yh E₁ ⊞₂ s.lambdaNNReal • T.G j E₂) ≤ 4 * δ + 4 * (s.lam * κ)) ∧
    ∀ π e γ Q, 4 * δ + 4 * (s.lam * κ) ≤ e → norm2 (fixedProj (cutBoxAtSix (upperLevel s.etaOfScale s.lam) B z)) ≤ π →
      norm2 (fixedProj (stabilizerProj B.pointAtSix (cutBoxAtSix (upperLevel s.etaOfScale s.lam) B z))) ≤ π →
      π + 3 * e + (3 * δ + 2 * √(20 * s.lam * ℓ * (π + 3 * e)) + 2 * s.lam * κ) ≤ γ → 2 * s.lam * √(n + 1) ≤ Q →
      ∀ E, PrimePowerApproximation s E (lift2 B.pointAtSix) →
        dist (stabilizerProj B.pointAtSix (cutBoxAtSix (upperLevel s.etaOfScale s.lam) B z)) (T.q j E) ≤ 3 * e + √(γ * (4 * Q + γ)) + 2 * s.lam * κ := by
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
  obtain ⟨z, hzSpec, controlled_approx_of_same_point⟩ := exists_fixed_box_approximation ok hj B sz mid ⟨(nondegenerate_pair_iff.1 hE).1, by linarith⟩ hApproxY
  refine ⟨z, hzSpec, controlled_approx_of_same_point, fun π e γ Q he hπ hπ' hγ hQ E hat => ?_⟩
  set u := cutBoxAtSix (upperLevel s.etaOfScale s.lam) B z
  have hFixedU : Invariant2 (pair2 B.X B.Y) u := fixed_cut_three_point hp uXY.1 (fun v => fixedByStabilizer_shift_action B hzSpec _) _
  set cutAtSix := cutThreePointAtSix (upperLevel s.etaOfScale s.lam) fun v => yh (linearCombo E₁ E₂ (sampleDegrees v)) ⊞₂ s.lambdaNNReal • T.G j E₂ with hBoundE2
  have hSampleFixed : ∀ v : Fin 3, Invariant2 (pair2 E₁ E₂) (yh (linearCombo E₁ E₂ (sampleDegrees v)) ⊞₂ s.lambdaNNReal • T.G j E₂) := fun v =>
    fixed_box (fixedByStabilizer_yh_linePoint mid hE _) (fixed_smul (((T.up_symmetric j hj.le).eqv.perm_apply_eq_of_fixes_torsion hESecondLaw).mono (snd_factors_through_pair _ _)) _)
  have close : dist cutAtSix u ≤ 3 * e := by
    refine (dist_cut_three_point_le_sum hp hE.1 uXY.1 hSampleFixed (fun v => fixedByStabilizer_shift_action B hzSpec _) _).trans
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
