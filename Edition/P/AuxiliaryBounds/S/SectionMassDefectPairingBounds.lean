/- Reading edition
Derives a lower bound for the pairing at a box sum of centered filtrations with an error
controlled by the square root of the section mass defect.
-/

module

public import P.AuxiliaryBounds.S.SectionMassDefectLipschitzBounds

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroEstimates
open AuxiliaryTheory MetricCone CompleteCATZeroSpace

variable {𝔏 : Type} [CompleteValuedLattice 𝔏] (v : IndexSet 𝔏)

theorem pairing_box_lower_bound_with_param {y x u : Filtration2 𝔏} (hy : y.mean2 = 0) (hx : x.mean2 = 0) (hu : u.mean2 = 0) {s : ℝ}
    (hs0 : 0 < s) (hs1 : s ≤ 1) :
    (1 - s) * v.b y (v.nu2 x) + pairing2 y u - norm2 y * √(norm2 x ^ 2 * s + 2 * sectionMassDefect v u x) - norm2 y * (s * norm2 x) ≤
      v.b y (v.nu2 (x ⊞₂ u)) := by
  have hs : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs0.le, hs1⟩
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ≥0, σ = s.toNNReal := ⟨_, rfl⟩
  have hSigmaCoe : (σ : ℝ) = s := by rw [hσ]; exact Real.coe_toNNReal s hs0.le
  have hSigmaNeZero : σ ≠ 0 := by
    intro h
    rw [h, NNReal.coe_zero] at hSigmaCoe
    linarith
  obtain ⟨t, ht⟩ : ∃ t : ℝ≥0, t = σ⁻¹ := ⟨_, rfl⟩
  have hTMulSEqOne : (t : ℝ) * s = 1 := by
    rw [ht, NNReal.coe_inv, hSigmaCoe]
    exact inv_mul_cancel₀ hs0.ne'
  have hTNonneg : (0 : ℝ) ≤ t := t.2
  have hSmulUFirstMomentZero : (t • u).mean2 = 0 := by rw [Filtration2.degree_smul, hu, mul_zero]
  have hvx : v.volume3 (v.nu2 x) = 0 := (v.center_properties x x).2.1
  have hvt : v.volume3 (v.nu2 (t • u)) = 0 := (v.center_properties (t • u) (t • u)).2.1
  have hbt : v.b u (v.nu2 (t • u)) = t * norm2 u ^ 2 := by
    have h1 := pairing_self_image_eq_norm_sq v hSmulUFirstMomentZero
    have h2 := v.busemann_smul_shift t 0 u (v.nu2 (t • u))
    rw [Filtration2.translate_zero] at h2
    rw [h2, normOf_smul] at h1
    have h3 : (t : ℝ) * (v.b u (v.nu2 (t • u)) - t * norm2 u ^ 2) = 0 := by rw [mul_sub, h1]; ring
    rcases mul_eq_zero.mp h3 with h | h
    · rw [h, zero_mul] at hTMulSEqOne; exact absurd hTMulSEqOne zero_ne_one
    · linarith
  have he0 : 0 ≤ sectionMassDefect v u x := section_mass_defect_nonneg v hu hx
  have hDistSmulUSqEq : dist x (t • u) ^ 2 = norm2 x ^ 2 + (t : ℝ) ^ 2 * norm2 u ^ 2 - 2 * t * pairing2 x u := by
    rw [dist_sq_eq_norm_sq_sub_inner, normOf_smul, inner_smul_right2]; ring
  have hNormGramDefectLe : (t : ℝ) * norm2 u ^ 2 - (pairing2 u x + sectionMassDefect v u x) ≤
      norm2 u * dist (v.nu2 x) (v.nu2 (t • u)) := by
    have h1 : v.b u (v.nu2 x) = pairing2 u x + sectionMassDefect v u x := by rw [sectionMassDefect]; ring
    have h2 := (abs_le.mp (abs_pairing_sub_le_dist_right v hu hvx hvt)).1
    rw [← h1, ← hbt]
    linarith
  have hDistSqDiffLe : dist x (t • u) ^ 2 - dist (v.nu2 x) (v.nu2 (t • u)) ^ 2 ≤ norm2 x ^ 2 + 2 * t * sectionMassDefect v u x := by
    have hsq : 0 ≤ (dist (v.nu2 x) (v.nu2 (t • u)) - t * norm2 u) ^ 2 := sq_nonneg _
    have hm : (t : ℝ) * ((t : ℝ) * norm2 u ^ 2 - (pairing2 u x + sectionMassDefect v u x)) ≤
        t * (norm2 u * dist (v.nu2 x) (v.nu2 (t • u))) := mul_le_mul_of_nonneg_left hNormGramDefectLe hTNonneg
    rw [hDistSmulUSqEq, inner_comm x u]
    nlinarith [hsq, hm]
  have hNuInterpolation := v.busemann_regular y (v.nu2 x) (v.nu2 (t • u)) s hs
  have hTMulGramLe : (t : ℝ) * pairing2 y u ≤ v.b y (v.nu2 (t • u)) := by
    have h := (v.inner_le_busemann y (t • u)).1
    rw [centered_of_first_moment_zero hy, centered_of_first_moment_zero hSmulUFirstMomentZero, inner_smul_right2] at h
    exact h
  obtain ⟨w, hw⟩ : ∃ w, w = interp x (t • u) s := ⟨_, rfl⟩
  have hWBoxEq : w = (1 - s).toNNReal • x ⊞₂ u := by
    rw [hw, geodesic_eq_smul_box x (t • u) hs, smul_smul]
    congr 1
    rw [show s.toNNReal * t = 1 by rw [ht, ← hσ]; exact mul_inv_cancel₀ hSigmaNeZero, one_smul]
  have hWFirstMomentZero : w.mean2 = 0 := by rw [hWBoxEq, Filtration2.degree_box, Filtration2.degree_smul, hx, hu]; ring
  have hBoxFirstMomentZero : (x ⊞₂ u).mean2 = 0 := by rw [Filtration2.degree_box, hx, hu]; ring
  have hwx : dist x w ^ 2 ≤ s ^ 2 * dist x (t • u) ^ 2 := by
    have h := dist_sq_interp_le x (t • u) x hs
    rw [dist_self, ← hw] at h
    nlinarith [h]
  have hwt : dist (t • u) w ^ 2 ≤ (1 - s) ^ 2 * dist x (t • u) ^ 2 := by
    have h := dist_sq_interp_le x (t • u) (t • u) hs
    rw [dist_self, dist_comm (t • u) x, ← hw] at h
    nlinarith [h]
  have hDistNuWNuXSqLe : dist (v.nu2 w) (v.nu2 x) ^ 2 ≤ s ^ 2 * dist x (t • u) ^ 2 := by
    have h := (v.center_properties w x).1
    rw [centered_of_first_moment_zero hWFirstMomentZero, centered_of_first_moment_zero hx, dist_comm w x] at h
    have := pow_le_pow_left₀ dist_nonneg h 2
    linarith
  have hDistNuWNuSmulUSqLe : dist (v.nu2 w) (v.nu2 (t • u)) ^ 2 ≤ (1 - s) ^ 2 * dist x (t • u) ^ 2 := by
    have h := (v.center_properties w (t • u)).1
    rw [centered_of_first_moment_zero hWFirstMomentZero, centered_of_first_moment_zero hSmulUFirstMomentZero, dist_comm w (t • u)] at h
    have := pow_le_pow_left₀ dist_nonneg h 2
    linarith
  have hwp : dist (v.nu2 w) (interp (v.nu2 x) (v.nu2 (t • u)) s) ^ 2 ≤ norm2 x ^ 2 * s + 2 * sectionMassDefect v u x := by
    have h := dist_sq_interp_le (v.nu2 x) (v.nu2 (t • u)) (v.nu2 w) hs
    have h1s : 0 ≤ 1 - s := by linarith
    have hOneSubSMulDistLe := mul_le_mul_of_nonneg_left hDistNuWNuXSqLe h1s
    have hSMulDistLe := mul_le_mul_of_nonneg_left hDistNuWNuSmulUSqLe hs0.le
    have h1 : 0 ≤ s * (1 - s) := mul_nonneg hs0.le h1s
    have hWeightedDistSqDiffLe := mul_le_mul_of_nonneg_left hDistSqDiffLe h1
    have h3 : 0 ≤ norm2 x ^ 2 + 2 * t * sectionMassDefect v u x := by positivity
    have hSSqMulBoundNonneg : 0 ≤ s * s * (norm2 x ^ 2 + 2 * t * sectionMassDefect v u x) := by positivity
    have hSMulBoundEq : s * (norm2 x ^ 2 + 2 * t * sectionMassDefect v u x) = norm2 x ^ 2 * s + 2 * sectionMassDefect v u x := by
      have : s * (2 * t * sectionMassDefect v u x) = 2 * sectionMassDefect v u x * (t * s) := by ring
      rw [mul_add, this, hTMulSEqOne]; ring
    calc dist (v.nu2 w) (interp (v.nu2 x) (v.nu2 (t • u)) s) ^ 2
        ≤ (1 - s) * dist (v.nu2 w) (v.nu2 x) ^ 2 + s * dist (v.nu2 w) (v.nu2 (t • u)) ^ 2 -
            s * (1 - s) * dist (v.nu2 x) (v.nu2 (t • u)) ^ 2 := h
      _ ≤ (1 - s) * (s ^ 2 * dist x (t • u) ^ 2) + s * ((1 - s) ^ 2 * dist x (t • u) ^ 2) -
            s * (1 - s) * dist (v.nu2 x) (v.nu2 (t • u)) ^ 2 := by linarith
      _ = s * (1 - s) * (dist x (t • u) ^ 2 - dist (v.nu2 x) (v.nu2 (t • u)) ^ 2) := by ring
      _ ≤ s * (1 - s) * (norm2 x ^ 2 + 2 * t * sectionMassDefect v u x) := hWeightedDistSqDiffLe
      _ = s * (norm2 x ^ 2 + 2 * t * sectionMassDefect v u x) - s * s * (norm2 x ^ 2 + 2 * t * sectionMassDefect v u x) := by ring
      _ ≤ s * (norm2 x ^ 2 + 2 * t * sectionMassDefect v u x) := by linarith
      _ = norm2 x ^ 2 * s + 2 * sectionMassDefect v u x := hSMulBoundEq
  have hvp : v.volume3 (interp (v.nu2 x) (v.nu2 (t • u)) s) = 0 :=
    (v.volume_level_set_convex.convex (v.nu2 x) ⟨v.center_mem x, hvx⟩ (v.nu2 (t • u)) ⟨v.center_mem (t • u), hvt⟩ s hs).2
  have hvw : v.volume3 (v.nu2 w) = 0 := (v.center_properties w w).2.1
  have hDistNuWInterpLe : dist (v.nu2 w) (interp (v.nu2 x) (v.nu2 (t • u)) s) ≤ √(norm2 x ^ 2 * s + 2 * sectionMassDefect v u x) := by
    rw [← Real.sqrt_sq (dist_nonneg : 0 ≤ dist (v.nu2 w) (interp (v.nu2 x) (v.nu2 (t • u)) s))]
    exact Real.sqrt_le_sqrt hwp
  have hny : 0 ≤ norm2 y := normOf_nonneg y
  have hbw : v.b y (interp (v.nu2 x) (v.nu2 (t • u)) s) - norm2 y * √(norm2 x ^ 2 * s + 2 * sectionMassDefect v u x) ≤
      v.b y (v.nu2 w) := by
    have h := (abs_le.mp (abs_pairing_sub_le_dist_right v hy hvw hvp)).1
    have := mul_le_mul_of_nonneg_left hDistNuWInterpLe hny
    linarith
  have hwu : dist w (x ⊞₂ u) ≤ s * norm2 x := by
    rw [hWBoxEq]
    refine (dist_box_eq_of_compatible _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    have h := MetricCone.dist_scale (1 - s).toNNReal 1 x
    rw [one_smul] at h
    rw [h, Real.coe_toNNReal _ (by linarith), NNReal.coe_one,
      show (1 : ℝ) - s - 1 = -s by ring, abs_neg, abs_of_pos hs0]
    exact le_rfl
  have hlast : v.b y (v.nu2 w) - norm2 y * (s * norm2 x) ≤ v.b y (v.nu2 (x ⊞₂ u)) := by
    have hNuBoxZero : v.volume3 (v.nu2 (x ⊞₂ u)) = 0 := (v.center_properties (x ⊞₂ u) (x ⊞₂ u)).2.1
    have h := (abs_le.mp (abs_pairing_sub_le_dist_right v hy hvw hNuBoxZero)).2
    have hCenterComparison := (v.center_properties w (x ⊞₂ u)).1
    rw [centered_of_first_moment_zero hWFirstMomentZero, centered_of_first_moment_zero hBoxFirstMomentZero] at hCenterComparison
    have := mul_le_mul_of_nonneg_left (hCenterComparison.trans hwu) hny
    linarith
  have hGramLeSMulB : pairing2 y u ≤ s * v.b y (v.nu2 (t • u)) := by
    have h1 : pairing2 y u = s * (t * pairing2 y u) := by rw [← mul_assoc, mul_comm s, hTMulSEqOne, one_mul]
    rw [h1]
    exact mul_le_mul_of_nonneg_left hTMulGramLe hs0.le
  linarith

theorem pairing_box_lower_bound_of_defect {y x u : Filtration2 𝔏} (hy : y.mean2 = 0) (hx : x.mean2 = 0) (hu : u.mean2 = 0) :
    v.b y (v.nu2 x) + pairing2 y u - norm2 y * √(2 * sectionMassDefect v u x) ≤ v.b y (v.nu2 (x ⊞₂ u)) := by
  have hcont : Continuous fun s : ℝ => (1 - s) * v.b y (v.nu2 x) + pairing2 y u -
      norm2 y * √(norm2 x ^ 2 * s + 2 * sectionMassDefect v u x) - norm2 y * (s * norm2 x) := by fun_prop
  have hlim := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have hEventuallyGramBound : ∀ᶠ s in nhdsWithin (0 : ℝ) (Set.Ioi 0), (1 - s) * v.b y (v.nu2 x) + pairing2 y u -
      norm2 y * √(norm2 x ^ 2 * s + 2 * sectionMassDefect v u x) - norm2 y * (s * norm2 x) ≤ v.b y (v.nu2 (x ⊞₂ u)) := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with s hs
    exact pairing_box_lower_bound_with_param v hy hx hu hs.1 hs.2.le
  have h := le_of_tendsto hlim hEventuallyGramBound
  have h0 : (1 - 0) * v.b y (v.nu2 x) + pairing2 y u - norm2 y * √(norm2 x ^ 2 * 0 + 2 * sectionMassDefect v u x) -
      norm2 y * (0 * norm2 x) = v.b y (v.nu2 x) + pairing2 y u - norm2 y * √(2 * sectionMassDefect v u x) := by
    rw [mul_zero, zero_add, zero_mul, mul_zero, sub_zero, sub_zero, one_mul]
  rw [h0] at h
  exact h

end ZeroEstimates
