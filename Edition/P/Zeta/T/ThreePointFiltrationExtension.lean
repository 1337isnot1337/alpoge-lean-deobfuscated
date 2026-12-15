/- Reading edition
Extends data at three projective points to a finite-degree filtration, with controlled
approximation along torus orbits, prescribed local pairings at zero and infinity, and a
degree bound.
-/

module
public import P.Zeta.T.ThreePointLimitScaling
public import P.PrimeCoordinates.F.FrobeniusProjectiveFiltrationLimitPart2
public import P.Zeta.W.WittOrbitLineSpecifications
public import P.Zeta.P.PrimePowerLimitHelpers

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.ProjectiveLineShells.ThreePointExtension
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone AuxiliaryTheory.LocalModels

variable {p : ℕ} [Fact p.Prime] {M : FiniteRankModel.{0} (PrimeFieldClosure p)} {N : GradingRep M}

theorem controlledApprox_smul_rescale {C : ℝ≥0} (hCLower5 : C ≠ 0) {x y : M.F} {e : ValPreservingAut (M.Sub Unit)} {c : ℝ}
    (h : AuxiliaryTheory.CoordinateModels.ControlledApprox x (e • C⁻¹ • y) c) : AuxiliaryTheory.CoordinateModels.ControlledApprox (C • x) (e • y) (C * c) := by
  have hC' : (C : ℝ) ≠ 0 := by exact_mod_cast hCLower5
  have hInvCNeZero : C⁻¹ ≠ 0 := inv_ne_zero hCLower5
  unfold AuxiliaryTheory.CoordinateModels.ControlledApprox at h ⊢
  refine ⟨fun a => ?_, fun a => ?_⟩
  · have h1 := h.1 (a / C)
    rw [Filtration2.smul_step_of_ne_zero hCLower5, ValPreservingAut.smul_step_of_ne_zero]
    rw [ValPreservingAut.smul_step_of_ne_zero, Filtration2.smul_step_of_ne_zero hInvCNeZero] at h1
    have e1 : (a / C - c) / ((C⁻¹ : ℝ≥0) : ℝ) = a - C * c := by
      rw [NNReal.coe_inv]; field_simp
    rwa [e1] at h1
  · have h2 := h.2 (a / C)
    rw [Filtration2.smul_step_of_ne_zero hCLower5, ValPreservingAut.smul_step_of_ne_zero]
    rw [ValPreservingAut.smul_step_of_ne_zero, Filtration2.smul_step_of_ne_zero hInvCNeZero] at h2
    have e2 : a / C / ((C⁻¹ : ℝ≥0) : ℝ) = a := by rw [NNReal.coe_inv]; field_simp
    have hSubMulDiv : (a - C * c) / C = a / C - c := by field_simp
    rw [e2] at h2
    rw [hSubMulDiv]
    exact h2

theorem quadraticRootUnit_pow_eq (D : ℕ) (s : (PrimeFieldClosure p)ˣ) :
    ((ZetaTheory.WittFrameConstruction.inverseFrobeniusUnit2 D s : (PrimeFieldClosure p)ˣ) : PrimeFieldClosure p) ^ p ^ D = s := by
  have h := (iterateFrobeniusEquiv (PrimeFieldClosure p) p D).apply_symm_apply (s : PrimeFieldClosure p)
  rw [iterateFrobeniusEquiv_apply, iterateFrobenius_def] at h
  exact h

theorem localPairing_projectiveLimit_three_points {w : M.F} (hn : norm2 (projectiveLimit p (AuxiliaryTheory.CoordinateModels.threePoints p) (AuxiliaryTheory.CoordinateModels.threePointFun N.up w N.down2)) = norm2 w)
    (affine_height_linear_forms_le_add_const : pairing2 (ProjectiveFiltration.constantLift _ N.up) (projectiveLimit p (AuxiliaryTheory.CoordinateModels.threePoints p) (AuxiliaryTheory.CoordinateModels.threePointFun N.up w N.down2)) = pairing2 N.up w)
    (hdn : pairing2 (ProjectiveFiltration.constantLift _ N.down2) (projectiveLimit p (AuxiliaryTheory.CoordinateModels.threePoints p) (AuxiliaryTheory.CoordinateModels.threePointFun N.up w N.down2)) = pairing2 N.down2 w) :
    ProjectiveFiltration.localPairing ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) N.up (projectiveLimit p (AuxiliaryTheory.CoordinateModels.threePoints p) (AuxiliaryTheory.CoordinateModels.threePointFun N.up w N.down2)) = -pairing2 N.down2 w ∧
      ProjectiveFiltration.localPairing OnePoint.infty N.down2 (projectiveLimit p (AuxiliaryTheory.CoordinateModels.threePoints p) (AuxiliaryTheory.CoordinateModels.threePointFun N.up w N.down2)) = -pairing2 N.up w ∧
      (projectiveLimit p (AuxiliaryTheory.CoordinateModels.threePoints p) (AuxiliaryTheory.CoordinateModels.threePointFun N.up w N.down2)).degree4 ≤ -pairing2 N.up w - pairing2 N.down2 w := by
  set h := projectiveLimit p (AuxiliaryTheory.CoordinateModels.threePoints p) (AuxiliaryTheory.CoordinateModels.threePointFun N.up w N.down2) with hh
  have H := projective_limit_condition p (AuxiliaryTheory.CoordinateModels.threePoints p) (AuxiliaryTheory.CoordinateModels.threePointFun N.up w N.down2)
  rw [← hh] at H
  have hZeroNeOne : ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) ≠ ((1 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) := by simp
  have hZeroNeInfty : ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) ≠ OnePoint.infty := OnePoint.coe_ne_infty _
  have hOneNeInfty : ((1 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) ≠ OnePoint.infty := OnePoint.coe_ne_infty _
  have hUpDownZero : N.up ⊞₂ N.down2 = 0 := N.of_equiv2
  have hDownUpZero : N.down2 ⊞₂ N.up = 0 := N.of_equiv2.symm
  have u0 := ProjectiveFiltration.local_pairing_add_limit_le (ξ := h) (s := ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p))) (z := N.up) (z' := N.down2)
  rw [hUpDownZero, ProjectiveFiltration.local_pairing_zero_left, hdn] at u0
  have hInftyPairingLe := ProjectiveFiltration.local_pairing_add_limit_le (ξ := h) (s := OnePoint.infty) (z := N.down2) (z' := N.up)
  rw [hDownUpZero, ProjectiveFiltration.local_pairing_zero_left, affine_height_linear_forms_le_add_const] at hInftyPairingLe
  have hUpAtZero := local_pairing_pair_sub_degree_le_gram p hZeroNeInfty N.up 0 H.fin
  rw [ProjectiveFiltration.local_pairing_zero_left, box_zero, inner_comm, affine_height_linear_forms_le_add_const] at hUpAtZero
  have li := local_pairing_pair_sub_degree_le_gram p hZeroNeInfty 0 N.down2 H.fin
  rw [ProjectiveFiltration.local_pairing_zero_left, zero_box, inner_comm, hdn] at li
  have c1 := ProjectiveFiltration.local_pairing_le_fiber_gram (ξ := h) (s := ((1 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p))) (z := w)
  have c2 := (le_abs_self _).trans (abs_inner_le_norm_mul_norm w (h.eval2 ((1 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p))))
  rw [ProjectiveFiltration.normFromZero_genericFiber, hn] at c2
  have hE := H.eq
  have hsum : ProjectiveFiltration.filtrationScore (AuxiliaryTheory.CoordinateModels.threePoints p) (AuxiliaryTheory.CoordinateModels.threePointFun N.up w N.down2) h =
      ProjectiveFiltration.localPairing ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) N.up h + ProjectiveFiltration.localPairing ((1 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) w h +
        ProjectiveFiltration.localPairing OnePoint.infty N.down2 h - h.degree4 := by
    classical
    unfold ProjectiveFiltration.filtrationScore AuxiliaryTheory.CoordinateModels.threePoints
    rw [Finset.sum_insert (by simp [hZeroNeOne, hZeroNeInfty]), Finset.sum_insert (by simp [hOneNeInfty]), Finset.sum_singleton]
    simp [AuxiliaryTheory.CoordinateModels.threePointFun, hZeroNeOne.symm, hZeroNeInfty.symm, hOneNeInfty.symm]
    ring
  rw [hsum, hn] at hE
  have hsq : norm2 w ^ 2 = norm2 w * norm2 w := sq _
  refine ⟨by linarith, by linarith, by linarith⟩

theorem exists_finiteDegree_projectiveFiltration (law_basis_singleton_zero : ∀ a, N.up.extendedGroupLaw {a} = 0) (hUpFirstMomentZero : N.up.mean2 = 0)
    (hDownFirstMomentZero : N.down2.mean2 = 0) {y : M.F} {A : ℝ} (htop : ∀ a, a < -A → y.step a = ⊤)
    (hbot : ∀ a, A < a → y.step a = ⊥) {D₀ : ℕ} {c : ℝ} (hfp : ∀ D, D₀ ≤ D → N.PrimeFiltrationFamily p D c y) :
    ∃ ξ : FrobeniusProjectiveFiltration p M, ξ.HasFiniteDegree2 ∧
      (∃ K : ℝ, ∀ s : (PrimeFieldClosure p)ˣ, (s : PrimeFieldClosure p) ≠ 1 → ∀ D : ℕ,
        AuxiliaryTheory.CoordinateModels.ControlledApprox (ξ.eval2 ((s : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)))
          (unitAction2 (N.tor p D (ZetaTheory.WittFrameConstruction.inverseFrobeniusUnit2 D s))⁻¹ • y) (K / (p : ℝ) ^ D)) ∧
      ProjectiveFiltration.localPairing ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) N.up ξ = -pairing2 N.down2 y ∧
      ProjectiveFiltration.localPairing OnePoint.infty N.down2 ξ = -pairing2 N.up y ∧
      ξ.degree4 ≤ -pairing2 N.up y - pairing2 N.down2 y := by
  obtain ⟨C, hCSpec, hCAux⟩ := exists_scale_threePointLimit_approx law_basis_singleton_zero htop hbot hfp
  have hCLower5 : C ≠ 0 := hCSpec.ne'
  have hCRealNeZero : (C : ℝ) ≠ 0 := by exact_mod_cast hCLower5
  set h := projectiveLimit p (AuxiliaryTheory.CoordinateModels.threePoints p) (AuxiliaryTheory.CoordinateModels.threePointFun N.up (C⁻¹ • y) N.down2) with hh
  have hLocalValuesEq : ∀ s : OnePoint (PrimeFieldClosure p), h.eval2 s = gradingThreePointLimit N (C⁻¹ • y) s := fun s =>
    generic_fiber_projective_limit p (AuxiliaryTheory.CoordinateModels.threePoints p) (AuxiliaryTheory.CoordinateModels.threePointFun N.up (C⁻¹ • y) N.down2) s
  have hUnitNeOneEstimate : ∀ s : (PrimeFieldClosure p)ˣ, (s : PrimeFieldClosure p) ≠ 1 → ∀ D : ℕ,
      AuxiliaryTheory.CoordinateModels.ControlledApprox (h.eval2 ((s : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)))
        (unitAction2 (N.tor p D (ZetaTheory.WittFrameConstruction.inverseFrobeniusUnit2 D s))⁻¹ • C⁻¹ • y) (3 / (p : ℝ) ^ D) := by
    intro s hs D
    have h1 := hCAux D (ZetaTheory.WittFrameConstruction.inverseFrobeniusUnit2 D s) (by rw [quadraticRootUnit_pow_eq]; exact hs)
    rw [quadraticRootUnit_pow_eq] at h1
    rw [hLocalValuesEq]
    exact h1
  obtain ⟨hn, affine_height_linear_forms_le_add_const, hdn⟩ := DepthStep.gram_constant_lift_eq_gram_scaled law_basis_singleton_zero hUpFirstMomentZero hDownFirstMomentZero htop hbot hCSpec hUnitNeOneEstimate
  obtain ⟨lift, hLift, hProj⟩ := localPairing_projectiveLimit_three_points hn affine_height_linear_forms_le_add_const hdn
  have H := projective_limit_condition p (AuxiliaryTheory.CoordinateModels.threePoints p) (AuxiliaryTheory.CoordinateModels.threePointFun N.up (C⁻¹ • y) N.down2)
  rw [← hh] at H
  have hiu : pairing2 N.up (C⁻¹ • y) = (C⁻¹ : ℝ≥0) * pairing2 N.up y := inner_smul_right2 _ _ _
  have hDownGramScale : pairing2 N.down2 (C⁻¹ • y) = (C⁻¹ : ℝ≥0) * pairing2 N.down2 y := inner_smul_right2 _ _ _
  rw [NNReal.coe_inv] at hiu hDownGramScale
  refine ⟨C • h, H.fin.smul C, ⟨3 * C, fun s hs D => ?_⟩, ?_, ?_, ?_⟩
  · rw [ProjectiveFiltration.eval_smul_of_ne_zero]
    have h2 := controlledApprox_smul_rescale hCLower5 (hUnitNeOneEstimate s hs D)
    have e : (3 * (C : ℝ)) / (p : ℝ) ^ D = C * (3 / (p : ℝ) ^ D) := by ring
    rw [e]
    exact h2
  · rw [ProjectiveFiltration.local_pairing_smul_right, lift, hDownGramScale]
    field_simp
  · rw [ProjectiveFiltration.local_pairing_smul_right, hLift, hiu]
    field_simp
  · have hDegreeSmul : (C • h).degree4 = C * h.degree4 := by
      unfold ProjectiveFiltration.degree4
      rw [ProjectiveFiltration.extended_degree_smul, ENNReal.toReal_mul, ENNReal.coe_toReal]
    rw [hDegreeSmul]
    have hCNonneg2 : (0 : ℝ) ≤ C := C.2
    have e : -pairing2 N.up y - pairing2 N.down2 y = C * ((C : ℝ)⁻¹ * -pairing2 N.up y - (C : ℝ)⁻¹ * pairing2 N.down2 y) := by
      field_simp
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ hCNonneg2
    rw [hiu, hDownGramScale] at hProj
    linarith

end ZetaTheory.ProjectiveLineShells.ThreePointExtension
