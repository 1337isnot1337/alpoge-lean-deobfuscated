/- Reading edition
Combines equivariance and distance bounds for interpolation from line parameters 0, 2 and
3 to control tower shifts at parameter 6.
-/

module

public import P.PrimeCoordinates.T.TowerShiftConditionsAndBudgets
public import P.PrimeCoordinates.I.IntegerIndexedFiltrationEvaluation
public import P.PrimeCoordinates.E.EquivariantProjectionAndEntropyBounds

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone TowerApproximation

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {Γ Δ : Type}

namespace EquivariantPartitions
section lineFamilyEstimates
variable {m : ℕ} [NeZero m] {E₁ E₂ : SampleDomain → ZMod m}
omit [NeZero m] in
theorem line_point_factors_through {Z : SampleDomain → Δ} (h₁ : determinedBy E₁ Z) (h₂ : determinedBy E₂ Z) (s : ℤ) : determinedBy (linearCombo E₁ E₂ s) Z :=
  fun ω ω' e => by rw [linearCombo, linearCombo, h₁ ω ω' e, h₂ ω ω' e]
theorem nondegenerate_line_point_pair (h : Uniform2 (pair2 E₁ E₂)) (s : ℤ) : Uniform2 (pair2 (linearCombo E₁ E₂ s) E₂) := by
  obtain ⟨u₁, secondVolume, i⟩ := nondegenerate_pair_iff.1 h
  obtain ⟨u, i'⟩ := shift (f := fun ω => (s : ZMod m) * E₂ ω) u₁ i fun _ _ e => congrArg _ e
  exact nondegenerate_pair_linear_forms u secondVolume i'
omit [NeZero m] in
theorem indep_line_point_pair {Z : SampleDomain → Δ} (h : Indep (pair2 E₁ E₂) Z) (s : ℤ) : Indep (pair2 (linearCombo E₁ E₂ s) E₂) Z :=
  indep_of_determined_left h (pair_determinedBy_restrict_union (line_point_factors_through (fst_factors_through_pair _ _) (snd_factors_through_pair _ _) s) (snd_factors_through_pair _ _))
omit [NeZero m] in
theorem line_point_add (V₁ V₂ : SampleDomain → ZMod m) (s : ℤ) : linearCombo (fun ω => E₁ ω + V₁ ω) (fun ω => E₂ ω + V₂ ω) s =
    fun ω => linearCombo E₁ E₂ s ω + linearCombo V₁ V₂ s ω := funext fun ω => by simp only [linearCombo]; ring
omit [NeZero m] in
theorem rename_line_point (g : RenamingGroup) (s : ℤ) : rename2 g (linearCombo E₁ E₂ s) = linearCombo (rename2 g E₁) (rename2 g E₂) s := rfl
end lineFamilyEstimates

abbrev cutThreePointAtSix (θ : ℝ≥0) (y : Fin 3 → W.M.F) : W.M.F := cut2 W θ (hDataZ p (fun v => (sampleDegrees v : ℤ)) y 6)
variable [W.IsDense] (hp : 7 ≤ p)
include hp
theorem fixed_cut_three_point {Z : SampleDomain → Γ} (hDataZ : Loc Z) {y : Fin 3 → W.M.F} (hy : ∀ v, Invariant2 Z (y v)) (θ : ℝ≥0) :
    Invariant2 Z (cutThreePointAtSix θ y) := weight_cut_preserves_fixed hDataZ (fixed_by_stabilizer_eval_int (injective_cast_zero_two_three hp) hy 6) θ
theorem smul_cut_three_point {Z : SampleDomain → Γ} (hDataZ : Loc Z) {y : Fin 3 → W.M.F} (hy : ∀ v, Invariant2 Z (y v)) (θ : ℝ≥0) (g : RenamingGroup) :
    g • cutThreePointAtSix θ y = cutThreePointAtSix θ fun v => g • y v := by
  rw [smul_weight_cut g ((fixed_by_stabilizer_eval_int (injective_cast_zero_two_three hp) hy 6).fixed_by_finite_coord_stabilizer hDataZ), smul_eval_int (injective_cast_zero_two_three hp)]
theorem dist_cut_three_point_le_sum {Z : SampleDomain → Γ} {Z' : SampleDomain → Δ} (hDataZ : Loc Z) (hZ' : Loc Z') {y y' : Fin 3 → W.M.F}
    (hy : ∀ v, Invariant2 Z (y v)) (hy' : ∀ v, Invariant2 Z' (y' v)) (θ : ℝ≥0) :
    dist (cutThreePointAtSix θ y) (cutThreePointAtSix θ y') ≤ ∑ v, dist (y v) (y' v) :=
  (dist_weight_cut_le ((fixed_by_stabilizer_eval_int (injective_cast_zero_two_three hp) hy 6).fixed_by_finite_coord_stabilizer hDataZ) ((fixed_by_stabilizer_eval_int (injective_cast_zero_two_three hp) hy' 6).fixed_by_finite_coord_stabilizer hZ') θ).trans
    (dist_eval_int_le_sum p (injective_cast_zero_two_three hp) y y' 6)
theorem dist_smul_cut_three_point_le_sum {Z : SampleDomain → Γ} (hDataZ : Loc Z) {y : Fin 3 → W.M.F} (hy : ∀ v, Invariant2 Z (y v)) (θ : ℝ≥0) (g : RenamingGroup) :
    dist (g • cutThreePointAtSix θ y) (cutThreePointAtSix θ y) ≤ ∑ v, dist (g • y v) (y v) := by
  rw [smul_cut_three_point hp hDataZ hy]
  exact dist_cut_three_point_le_sum hp (hDataZ.rename2 g) hDataZ (fun v => (hy v).smul g) hy θ

omit hp [W.IsDense] in
theorem tower_choice_symmetric_and_le [NeZero p] {n : ℕ} {lam η : ℝ} {T : TowerConstants2 W n lam η} {j : ℕ} (hj : j < n)
    {r : (SampleDomain → ZMod (p ^ n)) → W.M.F} (hr : r = T.f j ∨ r = T.G (j + 1)) : EquivariantPolarFamily r ∧ Le r (partitionValue W) := by
  rcases hr with rfl | rfl
  exacts [⟨T.prepend_digit_symmetric j hj, T.stage_identity j hj⟩, ⟨T.up_symmetric _ hj, T.generator_mono _ hj⟩]
end EquivariantPartitions
open EquivariantPartitions

variable [NeZero p] [W.IsDense] {n : ℕ} {lam η : ℝ} {T : TowerConstants2 W n lam η}
theorem tower_three_point_movement (hp : 7 ≤ p) {j : ℕ} (hj : j < n) {r : (SampleDomain → ZMod (p ^ n)) → W.M.F} (hr : r = T.f j ∨ r = T.G (j + 1))
    {E₁ E₂ : SampleDomain → ZMod (p ^ n)} (hE : Uniform2 (pair2 E₁ E₂)) {Z : SampleDomain → Δ} (hi : Indep (pair2 E₁ E₂) Z)
    {y : Fin 3 → W.M.F} (hy : ∀ v, Invariant2 Z (y v)) (σ : RenamingGroup) {δ : ℝ} :
    let x := fun v : Fin 3 => lam.toNNReal • r (linearCombo E₁ E₂ (sampleDegrees v)) ⊞₂ lam.toNNReal • T.G j E₂
    let cutAtSix := cut2 W (upperLevel η lam) (hDataZ p (fun v => (sampleDegrees v : ℤ)) y 6)
    let Φ := T.q j (linearCombo E₁ E₂ 6) ⊞₂ upperScaleNN η lam • T.G j E₂
    ∑ v, dist (σ • (x v ⊞₂ y v)) (x v ⊞₂ y v) ≤ δ → dist (σ • (Φ ⊞₂ cutAtSix)) (Φ ⊞₂ cutAtSix) ≤
      δ + 2 * √(2 * (∑ v, norm2 (x v) + upperLevel η lam * √(H (pair2 E₁ E₂))) * norm2 (fixedProj cutAtSix)) := by
  intro x cutAtSix Φ hδ
  obtain ⟨nu, hNuEq2, add⟩ := T.three_sample_row_interpolation j hj r hr E₁ E₂ hE
  have hFixesTorsion := (nondegenerate_pair_iff.1 hE).2.1
  have hGFixedByStabilizer : Invariant2 E₂ (T.G j E₂) := (T.up_symmetric j hj.le).eqv.perm_apply_eq_of_fixes_torsion hFixesTorsion
  have fx : ∀ v, Invariant2 (pair2 E₁ E₂) (x v) := fun v => fixed_box
    (fixed_smul (((tower_choice_symmetric_and_le hj hr).1.eqv.perm_apply_eq_of_fixes_torsion (nondegenerate_pair_iff.1 (nondegenerate_line_point_pair hE _)).1).mono
      (line_point_factors_through (fst_factors_through_pair _ _) (snd_factors_through_pair _ _) _)) _) (fixed_smul (hGFixedByStabilizer.mono (snd_factors_through_pair _ _)) _)
  obtain ⟨hNondegenerate9, -, iL⟩ := nondegenerate_pair_iff.1 (nondegenerate_line_point_pair hE 6)
  have hPhiControl : InFixedPolar Φ := (invariantPart_and_polar_box_of_indep iL ((T.q_equivariant j hj).outputNode _ hNondegenerate9) ((T.q_equivariant j hj).eqv.perm_apply_eq_of_fixes_torsion hNondegenerate9) (fixed_smul hGFixedByStabilizer _)).2
    (((T.up_symmetric j hj.le).outputNode _ hFixesTorsion).smul _)
  have move := (dist_smul_cut_three_point_le_sum hp (hE.1.pair2 hi.2.1) (y := fun v => x v ⊞₂ y v)
    (fun v => fixed_box ((fx v).mono (fst_factors_through_pair _ _)) ((hy v).mono (snd_factors_through_pair _ _))) (upperLevel η lam) σ).trans hδ
  have hUpperEstimate := weight_cut_box_defect_le hE hi (fixed_by_stabilizer_eval_int (injective_cast_zero_two_three hp) fx 6) (fixed_by_stabilizer_eval_int (injective_cast_zero_two_three hp) hy 6) (upperLevel η lam) nu (hNuEq2 ▸ hPhiControl)
  rw [← add Z y hi hy, hNuEq2] at hUpperEstimate
  set w := cutThreePointAtSix (upperLevel η lam) fun v => x v ⊞₂ y v
  have hDistLeSqrt : dist w (Φ ⊞₂ cutAtSix) ≤ √(2 * (∑ v, norm2 (x v) + upperLevel η lam * √(H (pair2 E₁ E₂))) * norm2 (fixedProj cutAtSix)) := by
    refine Real.le_sqrt_of_sq_le (hUpperEstimate.trans ?_)
    gcongr
    exacts [normOf_nonneg _, norm_eval_int_le_sum p (injective_cast_zero_two_three hp) x 6]
  have hDistTriangle := dist_triangle4 (σ • (Φ ⊞₂ cutAtSix)) (σ • w) w (Φ ⊞₂ cutAtSix)
  rw [_root_.dist_smul, dist_comm (Φ ⊞₂ cutAtSix) w] at hDistTriangle
  linarith

namespace EquivariantPartitions
structure withinBounds (m : ℕ) [NeZero m] (lam η τ κ ℓ : ℝ) : Prop where
  lam_nonneg : 0 ≤ lam
  eta_nonneg : 0 ≤ η
  scaleEta_pos_le_one : η ≤ 1
  conditionalEntropy_le_error_bound : EntropyBound (ZMod m) τ κ
  shiftOverlap : √(Real.log (Fintype.card (ZMod m))) ≤ ℓ

namespace withinBounds
variable {m : ℕ} [NeZero m] {τ κ ℓ : ℝ} (h : withinBounds m lam η τ κ ℓ)
include h
theorem coe_lambda_to_nnreal : (lam.toNNReal : ℝ) = lam := Real.coe_toNNReal _ h.lam_nonneg
theorem coe_cut_weight : (upperLevel η lam : ℝ) = lam * (2 - η / 2) :=
  Real.coe_toNNReal _ (mul_nonneg h.lam_nonneg (by linarith [h.scaleEta_pos_le_one]))
theorem coe_shift_weight : (upperScaleNN η lam : ℝ) = lam * (1 + η / 2) :=
  Real.coe_toNNReal _ (mul_nonneg h.lam_nonneg (by linarith [h.eta_nonneg]))
theorem kappa_nonneg : 0 ≤ κ := le_trans (by positivity) h.conditionalEntropy_le_error_bound.2
theorem upper_scale_le : (upperScaleNN η lam : ℝ) ≤ 2 * lam := by rw [h.coe_shift_weight]; nlinarith [h.lam_nonneg, h.scaleEta_pos_le_one]
theorem cut_weight_le_twice_lambda : (upperLevel η lam : ℝ) ≤ 2 * lam := by rw [h.coe_cut_weight]; nlinarith [h.lam_nonneg, h.eta_nonneg]
theorem cut_add_shift_eq_three_lambda : upperLevel η lam + upperScaleNN η lam = 3 * lam.toNNReal :=
  NNReal.eq (by push_cast; rw [h.coe_cut_weight, h.coe_shift_weight, h.coe_lambda_to_nnreal]; ring)
end withinBounds

variable {τ κ ℓ : ℝ} (ok : withinBounds (p ^ n) lam η τ κ ℓ) (hp : 7 ≤ p) {j : ℕ} (hj : j < n)
include ok hp hj
theorem dist_tower_at_six_le {r : (SampleDomain → ZMod (p ^ n)) → W.M.F} (hr : r = T.f j ∨ r = T.G (j + 1))
    {A₁ A₂ D : SampleDomain → ZMod (p ^ n)} (hA : Uniform2 (pair2 A₁ A₂)) {Z : SampleDomain → Δ} (hi : Indep (pair2 A₁ A₂) Z) (hD : Uniform2 D)
    (hLimitInput2 : determinedBy D Z) {c : Fin 3 → W.M.F} (hc : ∀ v, Invariant2 Z (c v)) (σ : RenamingGroup) {δ π : ℝ}
    (flat : σ • (T.G j A₂ ⊞₂ T.G j D) = T.G j A₂ ⊞₂ T.G j D)
    (move : ∀ v, dist (σ • (lam.toNNReal • r (linearCombo A₁ A₂ (sampleDegrees v)) ⊞₂ c v))
      (lam.toNNReal • r (linearCombo A₁ A₂ (sampleDegrees v)) ⊞₂ c v) ≤ δ)
    {cutAtSix : W.M.F} (hBoundE2 : cutAtSix = cutThreePointAtSix (upperLevel η lam) fun v => c v ⊞₂ lam.toNNReal • T.G j D) (hπ : norm2 (fixedProj cutAtSix) ≤ π) :
    dist (σ • ((T.q j (linearCombo A₁ A₂ 6) ⊞₂ upperScaleNN η lam • T.G j A₂) ⊞₂ cutAtSix))
      ((T.q j (linearCombo A₁ A₂ 6) ⊞₂ upperScaleNN η lam • T.G j A₂) ⊞₂ cutAtSix) ≤ 3 * δ + 2 * √(20 * lam * ℓ * π) := by
  subst hBoundE2
  have hG := T.up_symmetric j hj.le
  obtain ⟨hr₁, hr₂⟩ := tower_choice_symmetric_and_le hj hr
  have hAFirst := (nondegenerate_pair_iff.1 hA).2.1
  have hScaledGFixed : Invariant2 Z (lam.toNNReal • T.G j D) := fixed_smul ((hG.eqv.perm_apply_eq_of_fixes_torsion hD).mono hLimitInput2) _
  refine (tower_three_point_movement hp hj hr hA hi (fun v => fixed_box (hc v) hScaledGFixed) σ (δ := 3 * δ) ?_).trans ?_
  · refine (Finset.sum_le_card_nsmul _ _ δ fun v _ => ?_).trans_eq (by simp)
    obtain ⟨hNondegenerate9, -, iL⟩ := nondegenerate_pair_iff.1 (nondegenerate_line_point_pair hA (sampleDegrees v))
    rw [box_interchange_of_indep iL (indep_line_point_pair hi _) ((hr₁.outputNode _ hNondegenerate9).smul _) (fixed_smul (hr₁.eqv.perm_apply_eq_of_fixes_torsion hNondegenerate9) _) ((hG.outputNode _ hAFirst).smul _)
      (fixed_smul (hG.eqv.perm_apply_eq_of_fixes_torsion hAFirst) _) (hc v) hScaledGFixed, smul_box2, ← smul_box, smul_comm σ, flat]
    exact (dist_box_le_right _ _ _).trans (move v)
  · have h0 := ok.lam_nonneg
    have hℓ : 0 ≤ ℓ := (Real.sqrt_nonneg _).trans ok.shiftOverlap
    have hScaledSumNormLe : ∀ v : Fin 3, norm2 (lam.toNNReal • r (linearCombo A₁ A₂ (sampleDegrees v)) ⊞₂ lam.toNNReal • T.G j A₂) ≤ 2 * lam * ℓ :=
      fun v => by
        have h₁ := (norm_le_sqrt_log_card hr₁ hr₂ (nondegenerate_pair_iff.1 (nondegenerate_line_point_pair hA (sampleDegrees v))).1).trans ok.shiftOverlap
        have h₂ := (norm_le_sqrt_log_card hG (T.generator_mono j hj.le) hAFirst).trans ok.shiftOverlap
        refine (norm_box_le_add _ _).trans ?_
        rw [normOf_smul, normOf_smul, ok.coe_lambda_to_nnreal]
        nlinarith
    have hSqrtHeightLe : √(H (pair2 A₁ A₂)) ≤ 2 * ℓ := by
      have sq := Real.sqrt_le_iff.1 ok.shiftOverlap
      rw [(nondegenerate_pair_iff.1 hA).2.2.H, (nondegenerate_pair_iff.1 hA).1.H, hAFirst.H]
      exact Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [sq.2]⟩
    have sum := Finset.sum_le_card_nsmul Finset.univ _ _ fun v _ => hScaledSumNormLe v
    have hProductLe := mul_le_mul ok.cut_weight_le_twice_lambda hSqrtHeightLe (Real.sqrt_nonneg _) (by positivity)
    simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at sum
    gcongr 3 * δ + 2 * √(?_)
    exact mul_le_mul (by linarith) hπ (normOf_nonneg _) (by positivity)

theorem tower_shift_bound_of_three_moves {r : (SampleDomain → ZMod (p ^ n)) → W.M.F} (hr : r = T.f j ∨ r = T.G (j + 1))
    {V D : SampleDomain → ZMod (p ^ n)} {Z : SampleDomain → Δ} (hDataZ : Loc Z) (hD : Uniform2 D) (hLimitInput2 : determinedBy D Z) (hVDetermined2 : determinedBy V Z)
    {c : Fin 3 → W.M.F} (hc : ∀ v, Invariant2 Z (c v)) {δ π : ℝ}
    (move : ∀ (v : Fin 3) L, Uniform2 L → Indep L Z →
      dist (lam.toNNReal • r (fun ω => L ω + linearCombo V D (sampleDegrees v) ω) ⊞₂ c v) (lam.toNNReal • r L ⊞₂ c v) ≤ δ)
    {cutAtSix : W.M.F} (hBoundE2 : cutAtSix = cutThreePointAtSix (upperLevel η lam) fun v => c v ⊞₂ lam.toNNReal • T.G j D) (hπ : norm2 (fixedProj cutAtSix) ≤ π)
    {C : SampleDomain → Γ} (hC : determinedBy C Z) {f : Γ → ZMod (p ^ n)} (hf : prob (fun ω => linearCombo V D 6 ω ≠ f (C ω)) ≤ τ) :
    ApproxShiftInvariant (3 * δ + 2 * √(20 * lam * ℓ * π) + 2 * lam * κ) (T.q j) C f (stabilizerProj C cutAtSix) := by
  have hG := T.up_symmetric j hj.le
  have hq := T.q_equivariant j hj
  obtain ⟨A, hA, hi⟩ := exists_nondegenerate_indep (ZMod (p ^ n) × ZMod (p ^ n)) hDataZ
  set A₁ : SampleDomain → ZMod (p ^ n) := fun ω => (A ω).1
  set A₂ : SampleDomain → ZMod (p ^ n) := fun ω => (A ω).2
  replace hA : Uniform2 (pair2 A₁ A₂) := hA
  replace hi : Indep (pair2 A₁ A₂) Z := hi
  obtain ⟨σ, σ₁, σ₂, hSigmaSpec⟩ := exists_rename_add_independent_pair hA hi hVDetermined2 hLimitInput2
  have hAFirst := (nondegenerate_pair_iff.1 hA).2.1
  have hNondegenerate9 : ∀ s, Uniform2 (linearCombo A₁ A₂ s) := fun s => (nondegenerate_pair_iff.1 (nondegenerate_line_point_pair hA s)).1
  have iL : ∀ s, Indep (linearCombo A₁ A₂ s) Z := fun s => indep_of_determined_left (indep_line_point_pair hi s) (fst_factors_through_pair _ _)
  have hSigmaLinearCombo : ∀ s, rename2 σ (linearCombo A₁ A₂ s) = fun ω => linearCombo A₁ A₂ s ω + linearCombo V D s ω := fun s => by rw [rename_line_point, σ₁, σ₂, line_point_add]
  have hFixedByStabilizer : Invariant2 Z cutAtSix := hBoundE2 ▸ fixed_cut_three_point hp hDataZ (fun v => fixed_box (hc v) (fixed_smul ((hG.eqv.perm_apply_eq_of_fixes_torsion hD).mono hLimitInput2) _)) _
  have main := dist_tower_at_six_le ok hp hj hr hA hi hD hLimitInput2 hc σ (δ := δ) ?_ (fun v => ?_) hBoundE2 hπ
  rotate_left
  · rw [smul_box2, hG.eqv σ _ hAFirst, hG.eqv σ _ hD, σ₂, rename_eq_of_factors_through hSigmaSpec hLimitInput2]
    exact T.G_le_self j hj.le _ _ (nondegenerate_pair_linear_forms hAFirst hD (indep_of_determined_right (indep_of_determined_left hi (snd_factors_through_pair _ _)) hLimitInput2))
  · rw [smul_box2, smul_comm σ, (tower_choice_symmetric_and_le hj hr).1.eqv σ _ (hNondegenerate9 _), hSigmaLinearCombo, hc v σ hSigmaSpec]
    exact move v _ (hNondegenerate9 _) (iL _)
  rw [smul_box2, smul_box2, hq.eqv σ _ (hNondegenerate9 _), hSigmaLinearCombo, smul_comm σ, hG.eqv σ _ hAFirst, σ₂, hFixedByStabilizer σ hSigmaSpec] at main
  have hCompRespectsZ : determinedBy (f ∘ C) Z := fun ω ω' e => congrArg f (hC ω ω' e)
  obtain ⟨u', i'⟩ := shift (f := pair2 (f ∘ C) D) (nondegenerate_line_point_pair hA 6) (indep_line_point_pair hi 6) (pair_determinedBy_restrict_union hCompRespectsZ hLimitInput2)
  replace u' : Uniform2 (pair2 (fun ω => linearCombo A₁ A₂ 6 ω + f (C ω)) fun ω => A₂ ω + D ω) := u'
  replace i' : Indep (pair2 (fun ω => linearCombo A₁ A₂ 6 ω + f (C ω)) fun ω => A₂ ω + D ω) Z := i'
  obtain ⟨u₁, secondVolume, i₁₂⟩ := nondegenerate_pair_iff.1 u'
  have hQuotientDistLe : dist (T.q j fun ω => linearCombo A₁ A₂ 6 ω + f (C ω)) (T.q j fun ω => linearCombo A₁ A₂ 6 ω + linearCombo V D 6 ω) ≤
      2 * lam * κ := (ok.conditionalEntropy_le_error_bound.dist_le_of_le hq.eqv (T.q_le_integrated_column_dimension j hj) u₁ (hSigmaLinearCombo 6 ▸ (hNondegenerate9 6).rename2 σ)
    ((prob_mono fun ω h (e : linearCombo V D 6 ω = f (C ω)) => h (by rw [e])).trans hf)).trans
    (mul_le_mul_of_nonneg_right ok.upper_scale_le ok.kappa_nonneg)
  refine approx_shift_of_one_input hq.eqv (fixed_proj C cutAtSix) (hNondegenerate9 6) (indep_of_determined_right (iL 6) hC) ?_
  rw [← proj_pair_box_of_indep i₁₂ i' hC (hq.outputNode _ u₁) (hq.eqv.perm_apply_eq_of_fixes_torsion u₁) ((hG.outputNode _ secondVolume).smul (upperScaleNN η lam))
      (fixed_smul (hG.eqv.perm_apply_eq_of_fixes_torsion secondVolume) _) hFixedByStabilizer,
    ← proj_pair_box_of_indep (nondegenerate_pair_iff.1 (nondegenerate_line_point_pair hA 6)).2.2 (indep_line_point_pair hi 6) hC (hq.outputNode _ (hNondegenerate9 6)) (hq.eqv.perm_apply_eq_of_fixes_torsion (hNondegenerate9 6))
      ((hG.outputNode _ hAFirst).smul (upperScaleNN η lam)) (fixed_smul (hG.eqv.perm_apply_eq_of_fixes_torsion hAFirst) _) hFixedByStabilizer,
    stabilizer_proj_eq_of_mutual_dep (Z' := pair2 (linearCombo A₁ A₂ 6) C) (by prove_determined_by) ?_]
  · rw [add_comm _ (2 * lam * κ)]
    exact (dist_proj_le2 _ _ _).trans ((dist_triangle _ _ _).trans
      (add_le_add (((dist_box_le_left _ _ _).trans (dist_box_le_left _ _ _)).trans hQuotientDistLe) main))
  · intro ω ω' e
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    exact Prod.ext (add_right_cancel (e₁.trans (by rw [e₂]))) e₂

end EquivariantPartitions
end AuxiliaryTheory.PrimeCoordinates
