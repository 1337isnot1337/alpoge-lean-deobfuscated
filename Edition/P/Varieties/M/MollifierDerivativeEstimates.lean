/- Reading edition
Proves support, smoothness, integrability and derivative bounds for mollified compactly
supported smooth functions, including commutator estimates, to establish properties of the
mollification operator.
-/

import P.Varieties.F.FormModelAxiomsAndEstimates

set_option autoImplicit false
noncomputable section
open Filter Topology Metric Complex MeasureTheory
open scoped ContDiff
namespace ProjectiveVarieties2.OperatorModel
namespace Smoothing2
variable {n : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {K K₀ : Set (E n)} {f : E n → F} {κ : E n → ℝ} {ε : ℝ}

theorem hasCompactSupport4 (h : IsTestFunction K f) : HasCompactSupport f := HasCompactSupport.intro h.1 h.2.2
theorem continuous4 (h : IsTestFunction K f) : Continuous f := h.2.1.continuous
theorem continuous_fderiv_of_test (h : IsTestFunction K f) : Continuous (fderiv ℝ f) := h.2.1.continuous_fderiv (by simp)
theorem differentiable2 (h : IsTestFunction K f) : Differentiable ℝ f := h.2.1.differentiable (by simp)
theorem continuous_comp_sub_smul {X : Type} [TopologicalSpace X] {g : E n → X} (h : Continuous g) (ε : ℝ) (y : E n) : Continuous fun z => g (y - ε • z) := by
  fun_prop
theorem integrable_smul_of_compact_support {m : E n → ℝ} (c : Continuous m) (s : HasCompactSupport m) {g : E n → F} (hg : Continuous g) : Integrable fun z => m z • g z :=
  (c.smul hg).integrable_of_hasCompactSupport s.smul_right
theorem integrable_mul_norm_comp_sub_smul {m : E n → ℝ} (c : Continuous m) (s : HasCompactSupport m) (h : IsTestFunction K f) (ε : ℝ) (y : E n) :
    Integrable fun z => m z * ‖f (y - ε • z)‖ := integrable_smul_of_compact_support c s (continuous_comp_sub_smul (continuous4 h) ε y).norm
theorem integrable_fderiv_smul (h : IsTestFunction K κ) (X : E n) {g : E n → F} (hg : Continuous g) : Integrable fun z => fderiv ℝ κ z X • g z :=
  integrable_smul_of_compact_support ((continuous_fderiv_of_test h).clm_apply continuous_const) ((hasCompactSupport4 h).fderiv_apply ℝ X) hg
theorem hasCompactSupport_norm_fderiv (h : IsTestFunction K f) : HasCompactSupport fun z => ‖fderiv ℝ f z‖ := ((hasCompactSupport4 h).fderiv ℝ).norm

theorem norm_mollify_le_integral (hκ : isRadialMollifier κ) (h : IsTestFunction K f) (y : E n) : ‖mollify2 κ ε f y‖ ≤ ∫ z, κ z * ‖f (y - ε • z)‖ :=
  norm_integral_le_of_norm_le (integrable_mul_norm_comp_sub_smul (continuous4 hκ.test) (hasCompactSupport4 hκ.test) h ε y) (.of_forall fun z => by
    rw [norm_smul, Real.norm_of_nonneg (hκ.nonneg z)])

theorem exists_convolution_bound {m : E n → ℝ} (c : Continuous m) (s : HasCompactSupport m) (p : ∀ z, 0 ≤ m z) (e0 : 0 < ε) :
    ∃ C : ℝ, ∀ (K : Set (E n)) (f : E n → F), IsTestFunction K f → ∀ y, ∫ z, m z * ‖f (y - ε • z)‖ ≤ C * l2Norm f := by
  refine ⟨(∫ z, m z ^ (2 : ℝ)) ^ (1 / 2 : ℝ) * Real.sqrt |(ε ^ Module.finrank ℝ (E n))⁻¹|, fun K f h y => ?_⟩
  have s' : HasCompactSupport fun z => ‖f (y - ε • z)‖ :=
    ((hasCompactSupport4 h).comp_homeomorph ((Homeomorph.smulOfNeZero ε e0.ne').trans (Homeomorph.subLeft y))).norm
  refine (integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two (.of_forall p) (.of_forall fun z => norm_nonneg _)
    (c.memLp_of_hasCompactSupport s) ((continuous_comp_sub_smul (continuous4 h) ε y).norm.memLp_of_hasCompactSupport s')).trans_eq ?_
  have e := Measure.integral_comp_smul (volume : Measure (E n)) (fun w => ‖f (y - w)‖ ^ 2) ε
  rw [integral_sub_left_eq_self (fun w => ‖f w‖ ^ 2) volume y] at e
  rw [mul_assoc, l2Norm, ← Real.sqrt_mul (abs_nonneg _), Real.sqrt_eq_rpow, ← smul_eq_mul |_|, ← e]
  simp only [Real.rpow_two]

variable [FiniteDimensional ℝ F]
theorem mollify_supported_and_fderiv_eq (hConvEstimates : ConvolutionEstimates) (hκ : isRadialMollifier κ) (e0 : 0 < ε) (h : IsTestFunction K f) : IsTestFunction (cthickening ε K) (mollify2 κ ε f) ∧
    ∀ y X, fderiv ℝ (mollify2 κ ε f) y X = ε⁻¹ • ∫ z, fderiv ℝ κ z X • f (y - ε • z) := by
  obtain ⟨a, b⟩ := (hConvEstimates n F F (E n) volume (fun z => ε • z) K f (by fun_prop) h).2 (fun z => κ z • ContinuousLinearMap.id ℝ F) ε
    (integrable_smul_of_compact_support (continuous4 hκ.test) (hasCompactSupport4 hκ.test) continuous_const) (.of_forall fun z hz => by
      have : z ∈ closedBall (0 : E n) 1 := by_contra fun m => hz (by rw [hκ.test.2.2 z m, zero_smul])
      rw [norm_smul, Real.norm_of_nonneg e0.le]
      exact mul_le_of_le_one_right e0.le (mem_closedBall_zero_iff.1 this))
  refine ⟨a, fun y X => (b y X).trans ?_⟩
  have d0 : ∀ z, HasFDerivAt (fun z => f (y - ε • z)) ((fderiv ℝ f (y - ε • z)).comp (-(ε • ContinuousLinearMap.id ℝ (E n)))) z := fun z =>
    (differentiable2 h (y - ε • z)).hasFDerivAt.comp z (((hasFDerivAt_id z).const_smul ε).const_sub y)
  have d : ∀ z, fderiv ℝ (fun z => f (y - ε • z)) z X = -ε • fderiv ℝ f (y - ε • z) X := fun z => by
    rw [(d0 z).fderiv]
    simp
  have e := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable (μ := (volume : Measure (E n))) (f := κ) (g := fun z => f (y - ε • z)) (v := X)
    (integrable_fderiv_smul hκ.test X (continuous_comp_sub_smul (continuous4 h) ε y)) (by
      simp only [d]
      exact integrable_smul_of_compact_support (continuous4 hκ.test) (hasCompactSupport4 hκ.test) (((continuous_comp_sub_smul (continuous_fderiv_of_test h) ε y).clm_apply continuous_const).const_smul _))
    (integrable_smul_of_compact_support (continuous4 hκ.test) (hasCompactSupport4 hκ.test) (continuous_comp_sub_smul (continuous4 h) ε y))
    (by first | exact differentiable2 hκ.test | exact fun z _ => differentiable2 hκ.test z) (by first | exact fun z => (d0 z).differentiableAt | exact fun z _ => (d0 z).differentiableAt)
  rw [eq_inv_smul_iff₀ e0.ne', ← integral_smul, ← neg_inj, ← e, ← integral_neg]
  refine integral_congr_ae (.of_forall fun z => ?_)
  simp only [d, ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply, neg_smul, smul_neg, smul_comm ε]

theorem norm_fderiv_mollify_le (hConvEstimates : ConvolutionEstimates) (hκ : isRadialMollifier κ) (e0 : 0 < ε) (h : IsTestFunction K f) (y : E n) :
    ‖fderiv ℝ (mollify2 κ ε f) y‖ ≤ ∫ z, (ε⁻¹ * ‖fderiv ℝ κ z‖) * ‖f (y - ε • z)‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (integral_nonneg fun z => by positivity) fun X => ?_
  rw [(mollify_supported_and_fderiv_eq hConvEstimates hκ e0 h).2, ← integral_smul, ← integral_mul_const]
  refine norm_integral_le_of_norm_le ((integrable_mul_norm_comp_sub_smul (continuous_const.mul (continuous_fderiv_of_test hκ.test).norm) (hasCompactSupport_norm_fderiv hκ.test).mul_left h ε y).mul_const _)
    (.of_forall fun z => ?_)
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (inv_pos.2 e0).le]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ((fderiv ℝ κ z).le_opNorm X) (norm_nonneg _)) (inv_pos.2 e0).le).trans_eq ?_
  ring

theorem commutator_mollify_deriv_bound (hConvEstimates : ConvolutionEstimates) (hκ : isRadialMollifier κ) (e0 : 0 < ε) (h : IsTestFunction K f) {b : E n → F →L[ℝ] F} (hb : IsTestFunction K₀ b) {B : ℝ}
    (hB : ∀ y, ‖fderiv ℝ b y‖ ≤ B) : ContDiff ℝ ∞ (fun y => b y (mollify2 κ ε f y) - mollify2 κ ε (fun z => b z (f z)) y) ∧
      ∀ y, ‖fderiv ℝ (fun y => b y (mollify2 κ ε f y) - mollify2 κ ε (fun z => b z (f z)) y) y‖ ≤
        ∫ z, (B * (κ z + ‖fderiv ℝ κ z‖ * ‖z‖)) * ‖f (y - ε • z)‖ := by
  have := FiniteDimensional.complete ℝ F
  have tb : IsTestFunction K fun z => b z (f z) := ⟨h.1, hb.2.1.clm_apply h.2.1, fun y hy => by
    show b y (f y) = 0
    rw [h.2.2 y hy, map_zero]⟩
  obtain ⟨t1, d1⟩ := mollify_supported_and_fderiv_eq hConvEstimates hκ e0 h
  obtain ⟨t2, d2⟩ := mollify_supported_and_fderiv_eq hConvEstimates hκ e0 tb
  have hBNonneg8 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  refine ⟨(hb.2.1.clm_apply t1.2.1).sub t2.2.1, fun y => ContinuousLinearMap.opNorm_le_bound _
    (integral_nonneg fun z => by have := hκ.nonneg z; positivity) fun X => ?_⟩
  have d : HasFDerivAt (fun y => b y (mollify2 κ ε f y) - mollify2 κ ε (fun z => b z (f z)) y) _ y :=
    ((differentiable2 hb y).hasFDerivAt.clm_apply (differentiable2 t1 y).hasFDerivAt).sub (differentiable2 t2 y).hasFDerivAt
  have hIntegralBound := integrable_mul_norm_comp_sub_smul (m := fun z => ‖fderiv ℝ κ z‖ * ‖z‖) ((continuous_fderiv_of_test hκ.test).norm.mul continuous_norm) (hasCompactSupport_norm_fderiv hκ.test).mul_right h ε y
  have u1 : ‖fderiv ℝ b y X (mollify2 κ ε f y)‖ ≤ B * ‖X‖ * ∫ z, κ z * ‖f (y - ε • z)‖ :=
    ((fderiv ℝ b y X).le_opNorm _).trans (mul_le_mul (((fderiv ℝ b y).le_opNorm X).trans (mul_le_mul_of_nonneg_right (hB y) (norm_nonneg _)))
      (norm_mollify_le_integral hκ h y) (norm_nonneg _) (by positivity))
  have hMollifyComm : ‖b y (fderiv ℝ (mollify2 κ ε f) y X) - fderiv ℝ (mollify2 κ ε fun z => b z (f z)) y X‖ ≤
      B * ‖X‖ * ∫ z, (‖fderiv ℝ κ z‖ * ‖z‖) * ‖f (y - ε • z)‖ := by
    have i := integrable_fderiv_smul hκ.test X (continuous_comp_sub_smul (continuous4 h) ε y)
    rw [d1, d2, map_smul, ← (b y).integral_comp_comm i, ← smul_sub, ← integral_sub ((b y).integrable_comp i) (integrable_fderiv_smul hκ.test X (continuous_comp_sub_smul (continuous4 tb) ε y)),
      ← integral_smul, ← integral_const_mul]
    refine norm_integral_le_of_norm_le (hIntegralBound.const_mul _) (.of_forall fun z => ?_)
    have l := convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun x _ => differentiable2 hb x) (fun x _ => hB x) (Set.mem_univ (y - ε • z)) (Set.mem_univ y)
    rw [sub_sub_cancel, norm_smul, Real.norm_of_nonneg e0.le] at l
    rw [map_smul, ← smul_sub, ← ContinuousLinearMap.sub_apply, norm_smul, norm_smul, Real.norm_of_nonneg (inv_pos.2 e0).le]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul ((fderiv ℝ κ z).le_opNorm X) ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right l (norm_nonneg _))) (norm_nonneg _) (by positivity)) (inv_pos.2 e0).le).trans_eq ?_
    field_simp
  have e : ∫ z, (B * (κ z + ‖fderiv ℝ κ z‖ * ‖z‖)) * ‖f (y - ε • z)‖ =
      B * ((∫ z, κ z * ‖f (y - ε • z)‖) + ∫ z, (‖fderiv ℝ κ z‖ * ‖z‖) * ‖f (y - ε • z)‖) := by
    rw [← integral_add (integrable_mul_norm_comp_sub_smul (continuous4 hκ.test) (hasCompactSupport4 hκ.test) h ε y) hIntegralBound, ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun z => by beta_reduce; ring)
  rw [d.fderiv, e]
  show ‖b y (fderiv ℝ (mollify2 κ ε f) y X) + fderiv ℝ b y X (mollify2 κ ε f y) - fderiv ℝ (mollify2 κ ε fun z => b z (f z)) y X‖ ≤ _
  rw [add_sub_right_comm]
  refine ((norm_add_le _ _).trans (add_le_add hMollifyComm u1)).trans_eq ?_
  ring

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (G : FormFiberModel n V)
theorem norm_wirtinger_components_le (D : E n →L[ℝ] V) (j : Fin n) : ‖(1 / 2 : ℂ) • (D (Pi.single j 1) - I • D (Pi.single j I))‖ ≤ ‖D‖ ∧
    ‖(1 / 2 : ℂ) • (D (Pi.single j 1) + I • D (Pi.single j I))‖ ≤ ‖D‖ := by
  have a : ‖D (Pi.single j 1)‖ ≤ ‖D‖ := by simpa [Pi.norm_single] using D.le_opNorm (Pi.single j 1)
  have b : ‖I • D (Pi.single j I)‖ ≤ ‖D‖ := by simpa [Pi.norm_single, norm_smul] using D.le_opNorm (Pi.single j I)
  have c : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by simp
  rw [norm_smul, norm_smul, c]
  constructor
  · linarith [norm_sub_le (D (Pi.single j 1)) (I • D (Pi.single j I))]
  · linarith [norm_add_le (D (Pi.single j 1)) (I • D (Pi.single j I))]

theorem exists_dbar_bound_continuous : ∃ A : ℝ, 0 ≤ A ∧ ∀ u : E n → V, (∀ y, ‖G.fullOperator u y‖ ≤ A * ‖fderiv ℝ u y‖) ∧ (ContDiff ℝ ∞ u → Continuous (G.fullOperator u)) := by
  refine ⟨∑ j, ‖G.a j‖ + ∑ j, ‖G.b j‖, by positivity, fun u => ⟨fun y => ?_, fun h => ?_⟩⟩
  · rw [add_mul, Finset.sum_mul, Finset.sum_mul]
    exact (norm_add_le _ _).trans (add_le_add
      (norm_sum_le_of_le _ fun j _ => ((G.a j).le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_wirtinger_components_le _ j).1 (norm_nonneg _)))
      (norm_sum_le_of_le _ fun j _ => ((G.b j).le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_wirtinger_components_le _ j).2 (norm_nonneg _))))
  · have c : ∀ X, Continuous fun y => fderiv ℝ u y X := fun X => (h.continuous_fderiv (by simp)).clm_apply continuous_const
    exact (continuous_finset_sum _ fun j _ => (G.a j).continuous.comp (((c _).sub ((c _).const_smul I)).const_smul (1 / 2 : ℂ))).add
      (continuous_finset_sum _ fun j _ => (G.b j).continuous.comp (((c _).add ((c _).const_smul I)).const_smul (1 / 2 : ℂ)))
end Smoothing2

open Smoothing2 in
theorem friedrichsCommutatorBound_of_laws : ConvolutionEstimates → FriedrichsCommutatorBound := by
  intro hConvEstimates n V _ _ _ G κ hκ
  obtain ⟨A, hAMem, hA⟩ := exists_dbar_bound_continuous G
  have key : ∀ {m : E n → ℝ}, Continuous m → HasCompactSupport m → (∀ z, 0 ≤ m z) → ∀ (ε : ℝ) (K : Set (E n)) (f u : E n → V), IsTestFunction K f →
      ContDiff ℝ ∞ u → (∀ y, ‖fderiv ℝ u y‖ ≤ ∫ z, m z * ‖f (y - ε • z)‖) → l2Norm (G.fullOperator u) ≤ (∫ z, A * m z) * l2Norm f := fun {m} c s p ε K f u h hu l =>
    (hConvEstimates n V V (E n) volume (fun z => ε • z) K f (by fun_prop) h).1 (fun z => A * m z) _ ((c.integrable_of_hasCompactSupport s).const_mul A)
      (fun z => mul_nonneg hAMem (p z)) ((hA u).2 hu) fun y => ((hA u).1 y).trans ((mul_le_mul_of_nonneg_left (l y) hAMem).trans_eq (by
        simp only [mul_assoc, integral_const_mul]))
  refine ⟨fun K₀ b hb => ?_, fun ε e0 => ?_⟩
  · have tb : IsTestFunction K₀ fun y => ContinuousLinearMap.restrictScalarsL ℂ V V ℝ ℝ (b y) :=
      ⟨hb.1, (ContinuousLinearMap.restrictScalarsL ℂ V V ℝ ℝ).contDiff.comp hb.2.1, fun y hy => by
        show ContinuousLinearMap.restrictScalarsL ℂ V V ℝ ℝ (b y) = 0
        rw [hb.2.2 y hy, map_zero]⟩
    obtain ⟨B, hB⟩ := (continuous_fderiv_of_test tb).bounded_above_of_compact_support ((hasCompactSupport4 tb).fderiv ℝ)
    have hBNonneg8 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
    exact ⟨_, fun ε e0 K f h => key (m := fun z => B * (κ z + ‖fderiv ℝ κ z‖ * ‖z‖))
      (continuous_const.mul ((continuous4 hκ.test).add ((continuous_fderiv_of_test hκ.test).norm.mul continuous_norm))) ((hasCompactSupport4 hκ.test).add (hasCompactSupport_norm_fderiv hκ.test).mul_right).mul_left
      (fun z => by have := hκ.nonneg z; positivity) ε K f _ h (commutator_mollify_deriv_bound hConvEstimates hκ e0 h tb hB).1 (commutator_mollify_deriv_bound hConvEstimates hκ e0 h tb hB).2⟩
  · have c : Continuous fun z => ε⁻¹ * ‖fderiv ℝ κ z‖ := continuous_const.mul (continuous_fderiv_of_test hκ.test).norm
    have s : HasCompactSupport fun z => ε⁻¹ * ‖fderiv ℝ κ z‖ := (hasCompactSupport_norm_fderiv hκ.test).mul_left
    have p : ∀ z, 0 ≤ ε⁻¹ * ‖fderiv ℝ κ z‖ := fun z => mul_nonneg (inv_pos.2 e0).le (norm_nonneg _)
    obtain ⟨C₁, h1⟩ := exists_convolution_bound (F := V) (continuous4 hκ.test) (hasCompactSupport4 hκ.test) hκ.nonneg e0
    obtain ⟨C₂, h2⟩ := exists_convolution_bound (F := V) c s p e0
    refine ⟨max (∫ z, A * (ε⁻¹ * ‖fderiv ℝ κ z‖)) (max C₁ C₂), fun K f h => ?_⟩
    have hSqrtNonneg : 0 ≤ l2Norm f := Real.sqrt_nonneg _
    exact ⟨(key c s p ε K f _ h (mollify_supported_and_fderiv_eq hConvEstimates hκ e0 h).1.2.1 (norm_fderiv_mollify_le hConvEstimates hκ e0 h)).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hSqrtNonneg), fun y =>
      ⟨((norm_mollify_le_integral hκ h y).trans (h1 K f h y)).trans (mul_le_mul_of_nonneg_right (le_max_of_le_right (le_max_left _ _)) hSqrtNonneg),
        ((norm_fderiv_mollify_le hConvEstimates hκ e0 h y).trans (h2 K f h y)).trans (mul_le_mul_of_nonneg_right (le_max_of_le_right (le_max_right _ _)) hSqrtNonneg)⟩⟩
end ProjectiveVarieties2.OperatorModel
