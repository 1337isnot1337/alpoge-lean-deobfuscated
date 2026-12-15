/- Reading edition
Uses localized pairing estimates and threshold bounds to prove that integrating the
reciprocal function recovers the original filtration pair up to equivalence.
-/

module

public import P.PrimeCoordinates.T.ThresholdStepSpectralConstruction

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.FiltrationIntegration.Spec
open MetricCone CompleteCATZeroSpace EquivariantFiltrationPair NonnegativeLp
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : FiniteRankModel.{0} K} {a : GroupAction2 (finitaryGL p) M}
variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {X : EquivariantFiltrationPair a} {lo : ℝ} (S : Spec X lo) (hlo : 0 < lo)
instance : IsFiniteMeasure S.n := S.fin
include hlo

omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] S in
theorem lower_bound_le_adjusted_product : lo ≤ p * lo :=
  le_mul_of_one_le_left hlo.le (by exact_mod_cast (Fact.out : p.Prime).one_le)

theorem inv_admissible : IsAdmissibleExtension S.n fun x => x⁻¹ := by
  refine .of_ae_bounds measurable_inv lo⁻¹ ?_
  filter_upwards [S.supp] with x hx
  exact ⟨inv_nonneg.2 (hlo.trans_le hx.1).le, inv_anti₀ hlo hx.1⟩

theorem crossPairing_le_window_integral {δ t : ℝ} (ht : t ∈ Icc lo (p * lo)) {ψ} (hψ : IsAdmissibleExtension S.n ψ)
    (hs : ∀ᵐ x ∂S.n, ψ x ≠ 0 → x ∈ Ioc (t - δ) t) :
    crossPairing X (S.J.I fun x => x⁻¹) (S.J.I ψ) - (pairing4 X (S.J.I ψ) - pairing4 (S.J.I fun x => x⁻¹) (S.J.I ψ)) / 2
      ≤ (lo ^ 2)⁻¹ * δ * ∫ x, ψ x ∂S.n := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hLowerPos := hlo.trans_le ht.1
  set c : ℝ≥0 := (p * t).toNNReal⁻¹
  have hc : (c : ℝ) = (p * t)⁻¹ := by simp [c, (mul_pos hp hLowerPos).le]
  have hInvMulP : (p * t)⁻¹ * p = t⁻¹ := by field_simp
  have upperStageProfile := (admissible_threshold_step (n := S.n) (p := p) t).smul c
  have baseVal3 := inv_admissible S hlo
  have hSupported := baseVal3.sub2 upperStageProfile (by
    filter_upwards [S.supp] with x hx
    have hx0 := hlo.trans_le hx.1
    simp only [hc, exists_power_series_correction]
    split_ifs with h
    · rw [hInvMulP]; exact inv_anti₀ hx0 h
    · rw [mul_one]; exact inv_anti₀ hx0 (hx.2.trans (by nlinarith [ht.1])))
  obtain ⟨D, hD⟩ : Le (S.J.I fun x => c * exists_power_series_correction p t x) X := by
    refine ((S.upper t ht.1).smul c).congr
      (eqv_symm (S.J.eqv_smul c (admissible_threshold_step t) upperStageProfile (.of_forall fun _ => rfl))) ?_
    simpa only [EquivariantFiltrationPair.smul_smul2, c, EquivariantFiltrationPair.one_smul3,
      inv_mul_cancel₀ (by simp [mul_pos hp hLowerPos] : (p * t).toNNReal ≠ 0)] using eqv_refl X
  have key := crossPairing_le_half_diff_add hD (S.J.sum_certificate_of_ae_add upperStageProfile hSupported baseVal3 (.of_forall fun x => by ring)) (S.base baseVal3).symm
    (S.J.compat upperStageProfile hψ) (S.base hψ).symm (S.J.compat baseVal3 hψ)
  rw [S.J.pairing2 hSupported hψ] at key
  have hI := integral_mono_ae (hSupported.integrable_mul_comp hψ) (hψ.integrable2.const_mul ((lo ^ 2)⁻¹ * δ)) (by
    filter_upwards [S.supp, hs, hψ.2] with x hx hxs hx0
    rcases eq_or_ne (ψ x) 0 with h | h
    · simp [h]
    obtain ⟨h1, h2⟩ := hxs h
    have hx' := hlo.trans_le hx.1
    refine mul_le_mul_of_nonneg_right ?_ hx0
    simp only [hc, exists_power_series_correction, h2, ↓reduceIte]
    rw [hInvMulP, inv_sub_inv hx'.ne' hLowerPos.ne', div_le_iff₀ (by positivity)]
    have h4 : 1 ≤ (lo ^ 2)⁻¹ * (x * t) := by
      rw [← div_eq_inv_mul, one_le_div (by positivity)]; nlinarith [hx.1, ht.1]
    nlinarith [mul_le_mul_of_nonneg_left h4 (show 0 ≤ δ by linarith)])
  rw [integral_const_mul] at hI
  linarith

theorem inv_image_le : Le (S.J.I fun x => x⁻¹) X := by
  have baseVal3 := inv_admissible S hlo
  have hF := nonpos_of_local_linear_bound (lower_bound_le_adjusted_product hlo) one_pos S.supp
    (fun φ => crossPairing X (S.J.I fun x => x⁻¹) (S.J.I φ) -
      (pairing4 X (S.J.I φ) - pairing4 (S.J.I fun x => x⁻¹) (S.J.I φ)) / 2)
    (fun φ ψ χ hφ hψ hχ h => by
      have hs := S.J.sum_certificate_of_ae_add hφ hψ hχ (.of_forall h)
      linarith [crossPairing_subadd_right hs X (S.J.I fun x => x⁻¹), pairing_sum_eq_add hs (S.base hφ) (S.base hψ),
        pairing_sum_eq_add hs (S.J.compat hφ baseVal3) (S.J.compat hψ baseVal3)])
    (fun δ _ t ht φ hφ hs => crossPairing_le_window_integral S hlo ht hφ hs) baseVal3
  beta_reduce at hF
  exact le_of_crossPairing_bound (S.base baseVal3) (by linarith)

omit hlo in
theorem step_function_pairing_lower_bound {s : ℝ} (h0 : 0 ≤ s) (hs : s ≤ p * lo) {W} (hX : Compatible3 X W)
    (h : Compatible3 (S.J.I (exists_power_series_correction p s)) W) :
    s * pairing4 X W ≤ pairing4 (S.J.I (exists_power_series_correction p s)) W := by
  have := (S.lower s hs).pairing_mono (compatible_smul_left hX _) h
  rwa [pairing_smul_left, Real.coe_toNNReal _ h0] at this

theorem pairing_diff_le_window_integral {δ t : ℝ} (hδ : δ ∈ Ioo 0 (lo / 2)) (ht : t ∈ Icc lo (p * lo)) {ψ}
    (hψ : IsAdmissibleExtension S.n ψ) (hs : ∀ᵐ x ∂S.n, ψ x ≠ 0 → x ∈ Ioc (t - δ) t) :
    pairing4 X (S.J.I ψ) - pairing4 (S.J.I fun x => x⁻¹) (S.J.I ψ) ≤ (lo / 2 * lo)⁻¹ * δ * ∫ x, ψ x ∂S.n := by
  have hs0 : lo / 2 < t - δ := by linarith [ht.1, hδ.2]
  have upperStageProfile := admissible_threshold_step (n := S.n) (p := p) (t - δ)
  have baseVal3 := inv_admissible S hlo
  have h1 := step_function_pairing_lower_bound S (by linarith) (by linarith [ht.2, hδ.1])
    (S.base hψ).symm (S.J.compat upperStageProfile hψ)
  have e1 : ∫ x, exists_power_series_correction p (t - δ) x * ψ x ∂S.n = ∫ x, ψ x ∂S.n := integral_congr_ae (by
    filter_upwards [hs] with x hx
    rcases eq_or_ne (ψ x) 0 with h | h
    · simp [h]
    · simp [exists_power_series_correction, not_le.2 (hx h).1])
  rw [S.J.pairing2 upperStageProfile hψ, e1] at h1
  have h2 := (le_inv_mul_iff₀ (by linarith)).2 h1
  have hI := integral_mono_ae ((hψ.integrable2.const_mul (t - δ)⁻¹).sub (baseVal3.integrable_mul_comp hψ))
    (hψ.integrable2.const_mul ((lo / 2 * lo)⁻¹ * δ)) (by
    filter_upwards [S.supp, hs, hψ.2] with x hx hxs hx0
    rcases eq_or_ne (ψ x) 0 with h | h
    · simp [h]
    obtain ⟨h3, h4⟩ := hxs h
    have hx' := hlo.trans_le hx.1
    rw [Pi.sub_apply, ← sub_mul]
    refine mul_le_mul_of_nonneg_right ?_ hx0
    rw [inv_sub_inv (by linarith) hx'.ne', div_le_iff₀ (by nlinarith)]
    have h5 : 1 ≤ (lo / 2 * lo)⁻¹ * ((t - δ) * x) := by
      rw [← div_eq_inv_mul, one_le_div (by positivity)]; nlinarith [hx.1]
    nlinarith [mul_le_mul_of_nonneg_left h5 hδ.1.le])
  simp only [Pi.sub_apply] at hI
  rw [integral_sub (hψ.integrable2.const_mul _) (baseVal3.integrable_mul_comp hψ), integral_const_mul,
    integral_const_mul] at hI
  rw [S.J.pairing2 baseVal3 hψ]
  linarith

theorem inv_image_eqv : Eqv (S.J.I fun x => x⁻¹) X := by
  have baseVal3 := inv_admissible S hlo
  have h2 : (0 : ℝ) < lo / 2 := by linarith
  have upperStageProfile := admissible_threshold_step (n := S.n) (p := p) (lo / 2)
  obtain ⟨O, hO⟩ := inv_image_le S hlo
  have hF := nonpos_of_local_linear_bound (lower_bound_le_adjusted_product hlo) h2 S.supp
    (fun φ => pairing4 X (S.J.I φ) - pairing4 (S.J.I fun x => x⁻¹) (S.J.I φ))
    (fun φ ψ χ hφ hψ hχ h => by
      have hs := S.J.sum_certificate_of_ae_add hφ hψ hχ (.of_forall h)
      linarith [pairing_sum_eq_add hs (S.base hφ) (S.base hψ),
        pairing_sum_eq_add hs (S.J.compat hφ baseVal3) (S.J.compat hψ baseVal3)])
    (fun δ hδ t ht φ hφ hs => pairing_diff_le_window_integral S hlo hδ ht hφ hs) upperStageProfile
  beta_reduce at hF
  have hCompat := S.J.compat baseVal3 upperStageProfile
  have hCompatRight := hO.compatible_right_of_sum hCompat (S.base upperStageProfile).symm
  have hSumCompatRight := sum_certificate_compatible_right hO
  have h1 := step_function_pairing_lower_bound S h2.le (by linarith [lower_bound_le_adjusted_product (p := p) hlo]) hSumCompatRight hCompatRight.symm
  have h4 : pairing4 X O ≤ 0 := by nlinarith [hO.pairing4 hCompat hCompatRight, pairing_comm2 (S.J.I (exists_power_series_correction p (lo / 2))) O]
  refine eqv_of_pairing_expansion_nonpos (S.base baseVal3) ?_
  linarith [hO.pairing4 (S.base baseVal3) hSumCompatRight.symm, hO.pairing4 (compatible_refl (S.J.I fun x => x⁻¹)) hO.1.symm,
    hO.pairing4 hO.1 (compatible_refl O),
    hO.1.compat_pairing_nonneg, pairing_comm2 (S.J.I fun x => x⁻¹) X, pairing_comm2 O (S.J.I fun x => x⁻¹), pairing_comm2 O X]

end AuxiliaryTheory.PrimeCoordinates.FiltrationIntegration.Spec
