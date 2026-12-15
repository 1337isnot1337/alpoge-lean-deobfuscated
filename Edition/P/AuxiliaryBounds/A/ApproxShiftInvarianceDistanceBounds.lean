/- Reading edition
Turns low and high approximate shift invariance into a square-root distance bound, then
combines pairwise estimates for box points to find a stabilizer-fixed point close to all
lifted combinations.
-/

module

public import P.AuxiliaryBounds.E.EquivariantPartitionBoxConstruction

namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.EquivariantPartitions
export _root_.AuxiliaryTheory.PrimeCoordinates.EquivariantPartitions (proj_eq_of_indep_factor)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.EquivariantPartitions
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
export _root_.AuxiliaryTheory.PrimeCoordinates (norm_le_of_approx_le gram_lower_of_approx_shift)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.EquivariantPartitions
open _root_.AuxiliaryTheory _root_.AuxiliaryTheory.PrimeCoordinates _root_.AuxiliaryTheory.PrimeCoordinates.EquivariantPartitions
open MetricCone TowerApproximation

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} [W.IsDense] {Γ Δ : Type} {n : ℕ}

omit [NeZero p] in
theorem dist_le_of_approx_shift_invariant_approx_le [Fintype Γ] [AddCommGroup Γ] {x : (SampleDomain → Γ) → W.M.F} (hx : EquivariantPolarFamily x)
    {ϱ : ℝ≥0} (h : Le x fun E => ϱ • partitionValue W E) {E : SampleDomain → Γ} (hE : Uniform2 E) {y : W.M.F} (hy : Invariant2 E y)
    {β γ Q : ℝ} (low : ApproxShiftInvariant β x E id y) (high : ApproxLe β (orbitExtension E y) x)
    (hγ : norm2 (fixedProj y) + β ≤ γ) (hQ : norm2 (x E) ≤ Q) :
    dist y (x E) ≤ √(γ * (4 * Q + γ)) := by
  obtain ⟨eqv, base⟩ := orbit_extension_eqv_and_base hE hy
  have hb := norm_le_of_approx_le eqv hx high hE
  rw [base] at hb
  have ha := gram_lower_of_approx_shift hx h hE.1 (f := id) hE hy low
  rw [Function.id_comp, inner_comm] at ha
  obtain ⟨E', hENondeg, i'⟩ := exists_nondegenerate_indep Γ hE.1
  have hβ : 0 ≤ β := dist_nonneg.trans (low E' hENondeg i')
  have hd := dist_sq_eq_norm_sq_sub_inner y (x E)
  have h₀ := normOf_nonneg (x E)
  have h₁ := normOf_nonneg (fixedProj y)
  have sq := pow_le_pow_left₀ (normOf_nonneg y) (hb.trans (by linarith : _ ≤ norm2 (x E) + γ)) 2
  rw [← Real.sqrt_sq dist_nonneg]
  exact Real.sqrt_le_sqrt (by nlinarith [mul_le_mul_of_nonneg_left hQ (by linarith : (0 : ℝ) ≤ γ)])

section AdmissibleFamily
variable {lam η τ κ ℓ δ π : ℝ} {T : TowerConstants2 W n lam η} (ok : withinBounds (p ^ n) lam η τ κ ℓ) (hp : 7 ≤ p)
  {j : ℕ} (hj : j < n) {yh : (SampleDomain → ZMod (p ^ n)) → W.M.F} (mid : ApproximateGrowthBounds T j δ yh)
  {E₁ E₂ : SampleDomain → ZMod (p ^ n)} (hE : Uniform2 (pair2 E₁ E₂)) {target4 : W.M.F}
  (hBoundE2 : target4 = cutInterpAtSix (cutScale η lam) fun v => yh (scaledCombination E₁ E₂ (interpolationNodes v)) ⊞₂ lam.toNNReal • T.G j E₂)
  (hπ : norm2 (fixedProj target4) ≤ π)
include mid hE
omit [W.IsDense] in
theorem fixed_by_stabilizer_yh_linear_combo (v : ℤ) : Invariant2 (pair2 E₁ E₂) (yh (scaledCombination E₁ E₂ v)) :=
  (mid.eqv.perm_apply_eq_of_fixes_torsion (nondegenerate_pair_iff.1 (nondegenerate_line_point_pair hE v)).1).mono
    (linear_combo_determined_by (fst_factors_through_pair _ _) (snd_factors_through_pair _ _) v)

include ok hp hj hBoundE2 hπ
theorem approx_shift_invariant_proj_at_six (hτ : 0 ≤ τ) :
    ApproxShiftInvariant (3 * δ + 2 * √(20 * lam * ℓ * π) + 2 * lam * κ) (T.q j) (scaledCombination E₁ E₂ 6) id
      (stabilizerProj (scaledCombination E₁ E₂ 6) target4) := by
  refine approx_shift_invariant_stabilizer_proj_cut ok hp hj (.inr rfl) hE.1 (nondegenerate_pair_iff.1 hE).2.1 (snd_factors_through_pair _ _) (fst_factors_through_pair _ _)
    (c := fun v => yh (scaledCombination E₁ E₂ (interpolationNodes v))) (fun v => fixed_by_stabilizer_yh_linear_combo mid hE _) (fun v L hL iL => ?_) hBoundE2 hπ
    (linear_combo_determined_by (fst_factors_through_pair _ _) (snd_factors_through_pair _ _) 6) ((prob_eq_zero_of_impossible fun _ h => h rfl).trans_le hτ)
  have lv := linear_combo_determined_by (fst_factors_through_pair E₁ E₂) (snd_factors_through_pair E₁ E₂) (interpolationNodes v)
  exact mid.low L _ (nondegenerate_pair_linear_forms hL (nondegenerate_pair_iff.1 (nondegenerate_line_point_pair hE (interpolationNodes v))).1 (indep_of_determined_right iL lv))

theorem approx_le_orbit_extension_proj_at_six :
    ApproxLe (3 * δ + 2 * √(20 * lam * ℓ * π)) (orbitExtension (scaledCombination E₁ E₂ 6) (stabilizerProj (scaledCombination E₁ E₂ 6) target4))
      (T.q j) := by
  have hG := T.equivariantG j hj.le
  have hq := T.equivariantQ j hj
  obtain ⟨A, hA, hi⟩ := exists_nondegenerate_indep (ZMod (p ^ n) × ZMod (p ^ n)) hE.1
  set A₁ : SampleDomain → ZMod (p ^ n) := fun ω => (A ω).1
  set A₂ : SampleDomain → ZMod (p ^ n) := fun ω => (A ω).2
  replace hA : Uniform2 (pair2 A₁ A₂) := hA
  replace hi : Indep (pair2 E₁ E₂) (pair2 A₁ A₂) := hi.symm
  obtain ⟨σ, σ₁, σ₂, σA⟩ := exists_rename_add_independent_pair hE hi (fst_factors_through_pair A₁ A₂) (snd_factors_through_pair A₁ A₂)
  have lE := linear_combo_determined_by (fst_factors_through_pair E₁ E₂) (snd_factors_through_pair E₁ E₂)
  have hFactors := linear_combo_determined_by (fst_factors_through_pair A₁ A₂) (snd_factors_through_pair A₁ A₂)
  have hENondegenerate := fun s => (nondegenerate_pair_iff.1 (nondegenerate_line_point_pair hE s)).1
  have hANondegenerate := fun s => (nondegenerate_pair_iff.1 (nondegenerate_line_point_pair hA s)).1
  have hLinearForms := fun s => nondegenerate_pair_linear_forms (hENondegenerate s) (hANondegenerate s) (indep_of_determined_right (indep_of_determined_left hi (lE s)) (hFactors s))
  have hNondegASecond := (nondegenerate_pair_iff.1 hA).2.1
  have hNondegE7 := (nondegenerate_pair_iff.1 hE).2.1
  have hRenameComboE : ∀ s, rename2 σ (scaledCombination E₁ E₂ s) = fun ω => scaledCombination E₁ E₂ s ω + scaledCombination A₁ A₂ s ω := fun s => by
    rw [rename_linear_combo, σ₁, σ₂, linear_combo_add]
  have hComboFixed : ∀ s, rename2 σ (scaledCombination A₁ A₂ s) = scaledCombination A₁ A₂ s := fun s => rename_eq_of_factors_through σA (hFactors s)
  have main := dist_smul_box_cut_at_six_le ok hp hj (.inl rfl) hA hi.symm hNondegE7 (snd_factors_through_pair _ _)
    (c := fun v => yh (scaledCombination E₁ E₂ (interpolationNodes v))) (fun v => fixed_by_stabilizer_yh_linear_combo mid hE _) σ (δ := δ) ?_ (fun v => ?_)
    hBoundE2 hπ
  rotate_left
  · rw [smul_box2, hG.eqv σ _ hNondegASecond, hG.eqv σ _ hNondegE7, rename_eq_of_factors_through σA (snd_factors_through_pair _ _), σ₂, box_comm,
      T.leSelf j hj.le _ _ (nondegenerate_pair_linear_forms hNondegE7 hNondegASecond (indep_of_determined_right (indep_of_determined_left hi (snd_factors_through_pair _ _))
        (snd_factors_through_pair _ _))), box_comm]
  · rw [smul_box2, smul_comm σ, (T.equivariantF j hj).eqv σ _ (hANondegenerate _), hComboFixed, mid.eqv σ _ (hENondegenerate _), hRenameComboE]
    simpa only [box_comm] using mid.high _ _ (hLinearForms (interpolationNodes v))
  have hFixedByPairE : Invariant2 (pair2 E₁ E₂) target4 := hBoundE2 ▸ fixed_by_stabilizer_cut_interp_at_six hp hE.1
    (fun v => fixed_box (fixed_by_stabilizer_yh_linear_combo mid hE _) (fixed_smul ((hG.eqv.perm_apply_eq_of_fixes_torsion hNondegE7).mono (snd_factors_through_pair _ _)) _)) _
  have hQFixed : σ • T.q j (scaledCombination A₁ A₂ 6) = T.q j (scaledCombination A₁ A₂ 6) := by rw [hq.eqv σ _ (hANondegenerate 6), hComboFixed]
  have part : rename2 σ (pair2 (scaledCombination A₁ A₂ 6) (scaledCombination E₁ E₂ 6)) =
      pair2 (scaledCombination A₁ A₂ 6) (rename2 σ (scaledCombination E₁ E₂ 6)) := funext fun ω => Prod.ext (congrFun (hComboFixed 6) ω) rfl
  have key : stabilizerProj (scaledCombination E₁ E₂ 6) target4 ⊞₂ T.q j (scaledCombination A₁ A₂ 6) = stabilizerProj (pair2 (scaledCombination A₁ A₂ 6) (scaledCombination E₁ E₂ 6))
      ((T.q j (scaledCombination A₁ A₂ 6) ⊞₂ hiNNReal η lam • T.G j A₂) ⊞₂ target4) := by
    rw [box_comm, proj_pair_box_of_indep (nondegenerate_pair_iff.1 (nondegenerate_line_point_pair hA 6)).2.2 (indep_pair_linear_combo hi.symm 6)
      (lE 6) (hq.outputNode _ (hANondegenerate 6)) (hq.eqv.perm_apply_eq_of_fixes_torsion (hANondegenerate 6)) ((hG.outputNode _ hNondegASecond).smul _)
      (fixed_smul (hG.eqv.perm_apply_eq_of_fixes_torsion hNondegASecond) _) hFixedByPairE]
  obtain ⟨eqv, base⟩ := orbit_extension_eqv_and_base (hENondegenerate 6) (fixed_proj (scaledCombination E₁ E₂ 6) target4)
  refine approx_le_of_one_uniform_pair eqv hq.eqv (hLinearForms 6) ?_
  rw [← hRenameComboE, orbit_extension_apply_smul (fixed_proj _ target4), base, ← hQFixed, ← smul_box2, hQFixed, key]
  refine (dist_smul_proj_le_of_same_fibers (part ▸ fun ω ω' e => ?_) (part ▸ fun ω ω' e => ?_) _).trans main
  · obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    exact Prod.ext e₁ (by rw [hRenameComboE]; simp only [e₁, e₂])
  · obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    rw [hRenameComboE] at e₂
    exact Prod.ext e₁ (add_right_cancel (e₂.trans (by rw [e₁])))

end AdmissibleFamily

variable {s : Sc} {T : TowerConstants2 W n s.lam s.etaOfScale} {κ ℓ δ : ℝ}
  (ok : withinBounds (p ^ n) s.lam s.etaOfScale (2 * s.J⁻¹ ^ 4) κ ℓ) (hp : 7 ≤ p) {j : ℕ} (hj : j < n) {q q' : ℕ}
  [NeZero q] [NeZero q'] (B : Box q q') (sz : LiftApproxParams s (p ^ n) q q')
  {yh : (SampleDomain → ZMod (p ^ n)) → W.M.F} (mid : ApproximateGrowthBounds T j δ yh)
include ok hj mid
omit hp in
theorem dist_box_le_of_prime_power_approx {E₁ E₂ E₁' E₂' : SampleDomain → ZMod (p ^ n)} {V₁ V₂ : SampleDomain → ℤ} (h₁ : PrimePowerApproximation s E₁ V₁)
    (h₂ : PrimePowerApproximation s E₂ V₂) (h₁' : PrimePowerApproximation s E₁' V₁) (h₂' : PrimePowerApproximation s E₂' V₂) :
    dist (yh E₁ ⊞₂ s.lambdaNNReal • T.G j E₂) (yh E₁' ⊞₂ s.lambdaNNReal • T.G j E₂') ≤
      2 * δ + 2 * (s.lam * κ) := by
  have a := ok.conditionalEntropy_le_error_bound.controlled_approx_of_same_point mid.eqv mid.up h₁.1 h₁'.1 (primePowerApprox_disagree_le h₁ h₁')
  have b := dist_smul_growth_le_of_prime_power_approx (T := T) ok hj h₂ h₂'
  rw [ok.coe_toNNReal_lam] at a
  linarith [dist_box_eq_of_compatible (yh E₁) (s.lambdaNNReal • T.G j E₂) (yh E₁') (s.lambdaNNReal • T.G j E₂')]

include sz in
omit hp in
theorem exists_fixed_box_uniform_approx {E₁ E₂ : SampleDomain → ZMod (p ^ n)} (h₁ : PrimePowerApproximation s E₁ (lift2 B.X))
    (h₂ : PrimePowerApproximation s E₂ (lift2 B.Y)) :
    ∃ z : W.M.F, Invariant2 (pair2 B.X B.Y) z ∧ ∀ E₁' E₂', PrimePowerApproximation s E₁' (lift2 B.X) → PrimePowerApproximation s E₂' (lift2 B.Y) →
      dist z (yh E₁' ⊞₂ s.lambdaNNReal • T.G j E₂') ≤ 4 * δ + 4 * (s.lam * κ) := by
  have loc : Loc (pair2 B.X B.Y) := (B.exists_uniform_multiplier_of_lifts sz.two sz.hTwoLeQ3).1
  set u := yh E₁ ⊞₂ s.lambdaNNReal • T.G j E₂
  refine ⟨stabilizerProj (pair2 B.X B.Y) u, fixed_proj _ _, fun E₁' E₂' h₁' h₂' => ?_⟩
  have controlled_approx_of_same_point : dist u (stabilizerProj (pair2 B.X B.Y) u) ≤ 2 * δ + 2 * (s.lam * κ) :=
    dist_proj_le_of_stabilizer_bound _ u fun g hg => by
      rw [smul_box2, smul_comm g, mid.eqv g _ h₁.1, (T.equivariantG j hj.le).eqv g _ h₂.1]
      exact dist_box_le_of_prime_power_approx ok hj mid (primePowerApprox_rename h₁ loc (by prove_determined_by) hg) (primePowerApprox_rename h₂ loc (by prove_determined_by) hg)
        h₁ h₂
  linarith [dist_box_le_of_prime_power_approx ok hj mid h₁ h₂ h₁' h₂', dist_triangle_left (stabilizerProj (pair2 B.X B.Y) u)
    (yh E₁' ⊞₂ s.lambdaNNReal • T.G j E₂') u]

include hp sz
theorem exists_fixed_box_approx_and_cut_proj_bound : ∃ z : W.M.F, Invariant2 (pair2 B.X B.Y) z ∧
    (∀ E₁ E₂, PrimePowerApproximation s E₁ (lift2 B.X) → PrimePowerApproximation s E₂ (lift2 B.Y) →
      dist z (yh E₁ ⊞₂ s.lambdaNNReal • T.G j E₂) ≤ 4 * δ + 4 * (s.lam * κ)) ∧
    ∀ π e γ Q, 4 * δ + 4 * (s.lam * κ) ≤ e → norm2 (fixedProj (cutOutBoxInterpolation (cutScale s.etaOfScale s.lam) B z)) ≤ π →
      norm2 (fixedProj (stabilizerProj B.shiftedCoordinate (cutOutBoxInterpolation (cutScale s.etaOfScale s.lam) B z))) ≤ π →
      π + 3 * e + (3 * δ + 2 * √(20 * s.lam * ℓ * (π + 3 * e)) + 2 * s.lam * κ) ≤ γ →
      2 * s.lam * √(n + 1) ≤ Q → ∀ E, PrimePowerApproximation s E (lift2 B.shiftedCoordinate) →
        dist (stabilizerProj B.shiftedCoordinate (cutOutBoxInterpolation (cutScale s.etaOfScale s.lam) B z)) (T.q j E) ≤
          3 * e + √(γ * (4 * Q + γ)) + 2 * s.lam * κ := by
  have uXY := B.exists_uniform_multiplier_of_lifts sz.two sz.hTwoLeQ3
  obtain ⟨hSix, hNondegY, hSixIndepY⟩ := nondegenerate_pair_iff.1 (sz.nondegenerate_shifted_x B 6)
  have J₀ := sz.error_nonneg2
  have J₁ := sz.share
  obtain ⟨F₀, hFZeroSize, hFZeroBound⟩ := sz.eventually_sizeParams_of_large_radius _ hSix
  obtain ⟨F, hShiftNondeg, hFEq, hFError⟩ := exists_indep_coupling_le_error (V := project2 _ (lift2 (shiftedX B 6))) hSixIndepY
    (fun ω ω' e => by simp only [project2, lift2, e]) hFZeroSize
  obtain ⟨G₀, hGSpec, hGZeroBound⟩ := sz.hLiftNondeg2 _ hNondegY
  obtain ⟨E₂, hNondegE7, hIndepPair, hESpec⟩ := exists_indep_coupling_le_error (V := project2 _ (lift2 B.Y)) hFEq.symm (by prove_determined_by) hGSpec
  replace hFError := hFError.trans hFZeroBound
  replace hESpec := hESpec.trans hGZeroBound
  have hIndepE : Indep E₂ (pair2 F B.shiftedCoordinate) := indep_of_determined_left hIndepPair (fst_factors_through_pair _ _)
  set E₁ := scaledCombination F E₂ (-6)
  have hE : Uniform2 (pair2 E₁ E₂) :=
    nondegenerate_line_point_pair (nondegenerate_pair_linear_forms hShiftNondeg hNondegE7 (indep_of_determined_right hIndepE (fst_factors_through_pair _ _)).symm) _
  have L₆ : scaledCombination E₁ E₂ 6 = F := funext fun ω => by simp only [E₁, scaledCombination]; push_cast; ring
  have p₁ : prob (fun ω => E₁ ω ≠ project2 _ (lift2 B.X) ω) ≤ 5 * s.J⁻¹ ^ 5 :=
    (sz.approx_X_of_combine_neg_six B hFError hESpec).trans_eq (by ring)
  have hApproxX : PrimePowerApproximation s E₁ (lift2 B.X) := ⟨(nondegenerate_pair_iff.1 hE).1, by linarith⟩
  have hApproxY : PrimePowerApproximation s E₂ (lift2 B.Y) := ⟨hNondegE7, by linarith⟩
  have hSampleApprox : ∀ v : Fin 3, PrimePowerApproximation s (scaledCombination E₁ E₂ (interpolationNodes v)) (lift2 (shiftedX B (interpolationNodes v))) := fun v =>
    ⟨(nondegenerate_pair_iff.1 (nondegenerate_line_point_pair hE _)).1, by linarith [sz.combine_approx_shiftedX B p₁ hESpec (sampleDegrees_le_six v)]⟩
  obtain ⟨z, hZSpec, controlled_approx_of_same_point⟩ := exists_fixed_box_uniform_approx ok hj B sz mid hApproxX hApproxY
  refine ⟨z, hZSpec, controlled_approx_of_same_point, fun π e γ Q he hπ hClose hγ hQ E hat => ?_⟩
  set u := cutOutBoxInterpolation (cutScale s.etaOfScale s.lam) B z
  set target4 := cutInterpAtSix (cutScale s.etaOfScale s.lam) fun v => yh (scaledCombination E₁ E₂ (interpolationNodes v)) ⊞₂ s.lambdaNNReal • T.G j E₂ with hBoundE2
  have fl : ∀ v : Fin 3, Invariant2 (pair2 E₁ E₂) (yh (scaledCombination E₁ E₂ (interpolationNodes v)) ⊞₂ s.lambdaNNReal • T.G j E₂) := fun v =>
    fixed_box (fixed_by_stabilizer_yh_linear_combo mid hE _) (fixed_smul (((T.equivariantG j hj.le).eqv.perm_apply_eq_of_fixes_torsion hNondegE7).mono (snd_factors_through_pair _ _)) _)
  have hDistEach : ∀ v : Fin 3, dist (yh (scaledCombination E₁ E₂ (interpolationNodes v)) ⊞₂ s.lambdaNNReal • T.G j E₂) (B.g (interpolationNodes v) • z) ≤ e :=
    fun v => by
      have d := (controlled_approx_of_same_point _ _ (sz.primePowerApprox_rename_inv_shiftedX B (hSampleApprox v)) (sz.primePowerApprox_rename_inv_Y B hApproxY (interpolationNodes v))).trans he
      rw [← _root_.dist_smul (B.g (interpolationNodes v)), smul_box2, smul_comm (B.g _), mid.eqv _ _ ((hSampleApprox v).1.rename2 _),
        (T.equivariantG j hj.le).eqv _ _ (hNondegE7.rename2 _), rename_inv_cancel, rename_inv_cancel, dist_comm] at d
      exact d
  have close : dist target4 u ≤ 3 * e := (dist_cut_interp_at_six_le_sum hp hE.1 uXY.1 fl (fun v => fixedByStabilizer_smul_g B hZSpec _) _).trans
    ((Finset.sum_le_sum fun v _ => hDistEach v).trans_eq (by simp))
  have proj := (dist_proj_le2 (pair2 F B.shiftedCoordinate) target4 u).trans close
  rw [proj_eq_of_indep_factor hIndepE (fst_factors_through_pair _ _) ((fixed_by_stabilizer_cut_interp_at_six hp hE.1 fl _).mono
      (pair_determinedBy_restrict_union (linear_combo_determined_by (snd_factors_through_pair _ _) (fst_factors_through_pair _ _) _) (fst_factors_through_pair _ _))),
    proj_eq_of_indep_factor (Z := pair2 F B.shiftedCoordinate) (E := B.shiftedCoordinate) (u := u) hFEq.symm (snd_factors_through_pair _ _)
      ((fixed_by_stabilizer_cut_interp_at_six hp uXY.1 (fun v => fixedByStabilizer_smul_g B hZSpec _) _).mono (determinedBy_pair_Y_shiftedX B 6))] at proj
  have hNormLe : norm2 (fixedProj target4) ≤ π + 3 * e := (norm_global_proj_le_add_dist _ _).trans (add_le_add hπ close)
  have low := approx_shift_invariant_proj_at_six ok hp hj mid hE hBoundE2 hNormLe (by positivity)
  have high := approx_le_orbit_extension_proj_at_six ok hp hj mid hE hBoundE2 hNormLe
  rw [L₆] at low high
  have hTwoLamKappaNonneg : 0 ≤ 2 * s.lam * κ := mul_nonneg (mul_nonneg zero_le_two ok.lamNonneg) ok.kappa_nonneg
  have main := dist_le_of_approx_shift_invariant_approx_le (γ := γ) (Q := Q) (T.equivariantQ j hj) (T.leScaled j hj) hShiftNondeg (fixed_proj F target4)
    low (fun X X' h => (high X X' h).trans (le_add_of_nonneg_right hTwoLamKappaNonneg))
    (by linarith [norm_global_proj_le_add_dist (stabilizerProj F target4) (stabilizerProj B.shiftedCoordinate u)]) ((T.hNormBound38 j hj F hShiftNondeg).trans hQ)
  have last := (ok.conditionalEntropy_le_error_bound.dist_le_of_le (T.equivariantQ j hj).eqv (T.leScaled j hj) hShiftNondeg hat.1
    (primePowerApprox_disagree_le ⟨hShiftNondeg, hFError.trans (by linarith)⟩ hat)).trans
      (mul_le_mul_of_nonneg_right ok.upperScaleNN_le_two_mul2 ok.kappa_nonneg)
  linarith [dist_triangle4 (stabilizerProj B.shiftedCoordinate u) (stabilizerProj F target4) (T.q j F) (T.q j E),
    dist_comm (stabilizerProj F target4) (stabilizerProj B.shiftedCoordinate u)]

end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.EquivariantPartitions
