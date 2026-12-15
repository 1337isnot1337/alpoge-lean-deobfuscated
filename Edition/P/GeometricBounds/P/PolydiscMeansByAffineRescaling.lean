/- Reading edition
Computes the volume change under coordinatewise affine rescaling and combines it with
holomorphic extension and polynomial complement facts to derive polydisc mean estimates.
-/

import P.GeometricBounds.C.CanonicalWeightFromLocalEstimates

noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal NNReal

namespace ArithmeticCore.MilnorWood2.ArithmeticModel
open Hyperbolic2 (ComplexVec holomorphicMeanValueAndMontel)

variable {n : ℕ}

private def polydiscRescale (basePoint32 : ComplexVec n) (ρ : Fin n → ℝ) (w : ComplexVec n) : ComplexVec n := fun i => basePoint32 i + (ρ i : ℂ) * w i

private lemma differentiable_polydisc_rescale (basePoint32 : ComplexVec n) (ρ : Fin n → ℝ) : Differentiable ℂ (polydiscRescale basePoint32 ρ) := by
  unfold polydiscRescale
  exact differentiable_pi.2 fun i => (differentiable_const _).add
    ((differentiable_const _).mul (differentiable_apply i))

private def polydiscRescaleEquiv (basePoint32 : ComplexVec n) {ρ : Fin n → ℝ} (hρ : ∀ i, ρ i ≠ 0) : ComplexVec n ≃ᵐ ComplexVec n where
  toFun := polydiscRescale basePoint32 ρ
  invFun z i := (z i - basePoint32 i) / ρ i
  left_inv w := by
    funext i
    have : (ρ i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hρ i)
    simp only [polydiscRescale]
    field_simp
    ring
  right_inv z := by
    funext i
    have : (ρ i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hρ i)
    simp only [polydiscRescale]
    field_simp
    ring
  measurable_toFun := (differentiable_polydisc_rescale basePoint32 ρ).continuous.measurable
  measurable_invFun := by
    change Measurable fun (z : ComplexVec n) (i : Fin n) => (z i - basePoint32 i) / (ρ i : ℂ)
    exact Measurable.of_eval fun i => ((measurable_pi_apply i).sub_const _).div_const _

private lemma map_volume_complex_affine (a : ℂ) {r : ℝ} (hr : r ≠ 0) :
    (volume : Measure ℂ).map (fun z => a + (r : ℂ) * z) = ENNReal.ofReal (r ^ 2)⁻¹ • volume := by
  have h : (fun z : ℂ => a + (r : ℂ) * z) = (a + ·) ∘ (r • ·) := by
    funext z
    simp [Complex.real_smul]
  rw [h, ← Measure.map_map (measurable_const_add a) (measurable_const_smul r),
    Measure.map_addHaar_smul volume hr, Measure.map_smul, Measure.IsAddLeftInvariant.map_add_left_eq_self,
    Complex.finrank_real_complex, abs_of_nonneg (by positivity)]
  exact (measurable_const_add a).aemeasurable

private lemma sigmaFinite_scaled_complex_volume (c : ℝ) : SigmaFinite (ENNReal.ofReal c • (volume : Measure ℂ)) := by
  rw [show ENNReal.ofReal c • (volume : Measure ℂ) = c.toNNReal • volume from (ENNReal.smul_def _ _).symm]
  infer_instance

private lemma map_volume_polydisc_rescale (basePoint32 : ComplexVec n) {ρ : Fin n → ℝ} (hρ : ∀ i, ρ i ≠ 0) :
    (volume : Measure (ComplexVec n)).map (polydiscRescale basePoint32 ρ) = (∏ i, ENNReal.ofReal (ρ i ^ 2)⁻¹) • volume := by
  have hσ : ∀ i, SigmaFinite ((volume : Measure ℂ).map (fun z => basePoint32 i + (ρ i : ℂ) * z)) := fun i => by
    rw [map_volume_complex_affine _ (hρ i)]
    exact sigmaFinite_scaled_complex_volume _
  have key := Measure.pi_map_pi (μ := fun _ : Fin n => (volume : Measure ℂ))
    (f := fun i z => basePoint32 i + (ρ i : ℂ) * z) (fun i => by fun_prop)
  have hσ' : ∀ i, SigmaFinite (ENNReal.ofReal (ρ i ^ 2)⁻¹ • (volume : Measure ℂ)) := fun i =>
    sigmaFinite_scaled_complex_volume _
  simp only [map_volume_complex_affine _ (hρ _)] at key
  change (Measure.pi fun _ : Fin n => (volume : Measure ℂ)).map (polydiscRescale basePoint32 ρ) = _
  rw [show polydiscRescale basePoint32 ρ = fun x i => basePoint32 i + (ρ i : ℂ) * x i from rfl, key]
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.smul_apply, volume_pi, Measure.pi_pi, smul_eq_mul, ← Finset.prod_mul_distrib]
  rfl

private lemma lintegral_polydisc_eq_unit_ball (basePoint32 : ComplexVec n) {ρ : Fin n → ℝ} (hρ : ∀ i, 0 < ρ i)
    (f : ComplexVec n → ℝ≥0∞) :
    ∫⁻ z in polydisc basePoint32 ρ, f z = (∏ i, ENNReal.ofReal (ρ i ^ 2)) * ∫⁻ w in ball 0 1, f (polydiscRescale basePoint32 ρ w) := by
  have hRhoNe : ∀ i, ρ i ≠ 0 := fun i => (hρ i).ne'
  set e := polydiscRescaleEquiv basePoint32 hRhoNe
  have hProdInv : (∏ i, ENNReal.ofReal (ρ i ^ 2)) * ∏ i, ENNReal.ofReal (ρ i ^ 2)⁻¹ = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun i _ => ?_
    rw [← ENNReal.ofReal_mul (by positivity), mul_inv_cancel₀ (pow_pos (hρ i) 2).ne', ENNReal.ofReal_one]
  have hvol : (volume : Measure (ComplexVec n)) = (∏ i, ENNReal.ofReal (ρ i ^ 2)) • volume.map e := by
    rw [show (e : ComplexVec n → ComplexVec n) = polydiscRescale basePoint32 ρ from rfl, map_volume_polydisc_rescale basePoint32 hRhoNe, smul_smul, hProdInv,
      one_smul]
  have hpre : e ⁻¹' polydisc basePoint32 ρ = ball 0 1 := by
    ext w
    simp only [mem_preimage, polydisc, mem_ball_zero_iff, pi_norm_lt_iff one_pos]
    change (∀ i, ‖basePoint32 i + (ρ i : ℂ) * w i - basePoint32 i‖ < ρ i) ↔ _
    refine forall_congr' fun i => ?_
    rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hρ i).le]
    exact mul_lt_iff_lt_one_right (hρ i)
  conv_lhs => rw [hvol]
  rw [Measure.restrict_smul, lintegral_smul_measure, e.restrict_map, lintegral_map_equiv, hpre]
  rfl

private lemma one_le_volume_unit_ball : 1 ≤ volume (ball (0 : ComplexVec n) 1) := by
  rw [ball_pi _ one_pos, volume_pi_pi]
  refine Finset.one_le_prod fun i _ => ?_
  rw [Complex.volume_ball]
  simp only [ENNReal.ofReal_one, one_pow, one_mul]
  have : (1 : ℝ≥0) ≤ NNReal.pi := by
    rw [← NNReal.coe_le_coe, NNReal.coe_real_pi, NNReal.coe_one]
    linarith [Real.pi_gt_three]
  exact_mod_cast this

private lemma differentiable_polynomial_eval2 (Δ : MvPolynomial (Fin n) ℂ) :
    Differentiable ℂ fun ζ : ComplexVec n => MvPolynomial.eval ζ Δ := by
  induction Δ using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact hp.mul (differentiable_apply i)

theorem polydisc_mean_reduction : PolydiscMeanReduction := by
  intro openLemma stepBound4 connected n basePoint32 ρ Δ F hρ hΔ hF
  by_cases htop : ∫⁻ ζ in {ζ ∈ polydisc basePoint32 ρ | MvPolynomial.eval ζ Δ ≠ 0}, ‖F ζ‖ₑ ^ 2 = ⊤
  · rw [htop]
    exact le_top
  have hDeltaNeZero : Δ ≠ 0 := by
    rintro rfl
    simp at hΔ
  have hopen : IsOpen (polydisc basePoint32 ρ) := by
    have : polydisc basePoint32 ρ = ⋂ i, (fun ζ : ComplexVec n => ‖ζ i - basePoint32 i‖) ⁻¹' Iio (ρ i) := by
      ext ζ
      simp [polydisc]
    rw [this]
    exact isOpen_iInter_of_finite fun i => isOpen_Iio.preimage (by fun_prop)
  have hcont : Continuous fun ζ : ComplexVec n => MvPolynomial.eval ζ Δ := (differentiable_polynomial_eval2 Δ).continuous
  have hOpen : IsOpen {ζ ∈ polydisc basePoint32 ρ | MvPolynomial.eval ζ Δ ≠ 0} :=
    hopen.inter (isOpen_ne_fun hcont continuous_const)
  obtain ⟨hPreconnected, hDense, -⟩ := connected n (polydisc basePoint32 ρ) Δ hopen hDeltaNeZero
  obtain ⟨g, hg, hgExt⟩ := stepBound4 n (polydisc basePoint32 ρ) (fun ζ => MvPolynomial.eval ζ Δ) F hopen
    (differentiable_polynomial_eval2 Δ).differentiableOn hPreconnected hF fun _ _ =>
      ⟨1, one_pos, lt_of_le_of_lt (lintegral_mono_set inter_subset_right) (lt_top_iff_ne_top.2 htop)⟩
  have hZetaMem : basePoint32 ∈ {ζ ∈ polydisc basePoint32 ρ | MvPolynomial.eval ζ Δ ≠ 0} := ⟨fun i => by simpa using hρ i, hΔ⟩
  have hint : ∫⁻ ζ in {ζ ∈ polydisc basePoint32 ρ | MvPolynomial.eval ζ Δ ≠ 0}, ‖F ζ‖ₑ ^ 2 =
      ∫⁻ ζ in polydisc basePoint32 ρ, ENNReal.ofReal (‖g ζ‖ ^ 2) := by
    rw [setLIntegral_congr_fun hOpen.measurableSet fun ζ hζ => by rw [← hgExt hζ]]
    refine setLIntegral_congr (ae_eq_set.2 ⟨by rw [sdiff_eq_empty.2 (sep_subset _ _), measure_empty], measure_mono_null (fun ζ hζ => ?_) hDense⟩) |>.trans
      (lintegral_congr fun ζ => ?_)
    · by_contra h
      exact hζ.2 ⟨hζ.1, h⟩
    · rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [hint, lintegral_polydisc_eq_unit_ball basePoint32 hρ]
  set G := fun w => g (polydiscRescale basePoint32 ρ w)
  have hmaps : MapsTo (polydiscRescale basePoint32 ρ) (ball 0 1) (polydisc basePoint32 ρ) := fun w hw i => by
    have hw' : ‖w i‖ < 1 := lt_of_le_of_lt (norm_le_pi_norm w i) (mem_ball_zero_iff.1 hw)
    change ‖basePoint32 i + (ρ i : ℂ) * w i - basePoint32 i‖ < ρ i
    rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hρ i).le]
    exact mul_lt_of_lt_one_right (hρ i) hw'
  have hG : DifferentiableOn ℂ G (ball 0 1) :=
    hg.comp (differentiable_polydisc_rescale basePoint32 ρ).differentiableOn hmaps
  have hMeanValue := ((openLemma n (ball 0 1) isOpen_ball).1 G hG).2 0 1 one_pos subset_rfl
  have hGZero : G 0 = F basePoint32 := by
    have : polydiscRescale basePoint32 ρ 0 = basePoint32 := by
      funext i
      simp [polydiscRescale]
    simp only [G, this]
    exact hgExt hZetaMem
  rw [hGZero] at hMeanValue
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_prod_of_nonneg fun i _ => by positivity,
    mul_comm (∏ i, _)]
  gcongr
  calc ENNReal.ofReal (‖F basePoint32‖ ^ 2) = ENNReal.ofReal (‖F basePoint32‖ ^ 2) * 1 := (mul_one _).symm
    _ ≤ ENNReal.ofReal (‖F basePoint32‖ ^ 2) * volume (ball (0 : ComplexVec n) 1) := by gcongr; exact one_le_volume_unit_ball
    _ ≤ _ := hMeanValue

end ArithmeticCore.MilnorWood2.ArithmeticModel
