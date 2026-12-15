/- Reading edition
Proves distance estimates for the ν map on centered filtrations with zero section mass
defect. They cover squared-distance gaps, interpolation errors bounded by T⁻¹‖x‖², and
contraction under adding a common element.
-/

module

public import P.AuxiliaryBounds.S.SectionMassDefectLipschitzBounds

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal
open Filter Topology
namespace ZeroEstimates
open AuxiliaryTheory MetricCone CompleteCATZeroSpace

variable {𝔏 : Type} [CompleteValuedLattice 𝔏] (v : IndexSet 𝔏)

theorem dist_sq_sub_nu_dist_sq_le {x u : Filtration2 𝔏} (hx : x.mean2 = 0) (hu : u.mean2 = 0) (hu0 : u ≠ 0)
    (h : sectionMassDefect v u x = 0) {T : ℝ≥0} (hTPos4 : 0 < T) (hT : norm2 x ≤ T * norm2 u) :
    dist x (T • u) ^ 2 - dist (v.nu2 x) (v.nu2 (T • u)) ^ 2 ≤ norm2 x ^ 2 := by
  have hSmulMean : (T • u).mean2 = 0 := by rw [Filtration2.degree_smul, hu, mul_zero]
  have hn : 0 < norm2 u := lt_of_le_of_ne (normOf_nonneg u) (fun h0 => hu0 (normOf_eq_zero.mp h0.symm))
  have hTPos : (0 : ℝ) < T := hTPos4
  have hPairingScaledU : v.b u (v.nu2 (T • u)) = T * norm2 u ^ 2 := by
    have h1 := v.busemann_smul_shift T 0 u (v.nu2 (T • u))
    rw [Filtration2.translate_zero, pairing_self_image_eq_norm_sq v hSmulMean, normOf_smul] at h1
    have h2 : (T : ℝ) * v.b u (v.nu2 (T • u)) = (T : ℝ) * (T * norm2 u ^ 2) := by rw [← h1]; ring
    exact mul_left_cancel₀ hTPos.ne' h2
  have hbx : v.b u (v.nu2 x) = pairing2 u x := by unfold sectionMassDefect at h; linarith
  have hl := abs_pairing_sub_le_dist_right v hu (v.center_properties x x).2.1 (v.center_properties (T • u) (T • u)).2.1
  rw [hbx, hPairingScaledU] at hl
  have hA := (abs_le.mp hl).1
  have hcs : pairing2 u x ≤ norm2 u * norm2 x := le_trans (le_abs_self _) (abs_inner_le_norm_mul_norm u x)
  have hB : 0 ≤ (T : ℝ) * norm2 u ^ 2 - pairing2 u x := by nlinarith [normOf_nonneg x]
  have hD : dist x (T • u) ^ 2 = norm2 x ^ 2 + (T : ℝ) ^ 2 * norm2 u ^ 2 - 2 * T * pairing2 u x := by
    rw [dist_sq_eq_norm_sq_sub_inner, normOf_smul, inner_smul_right2, inner_comm x u]; ring
  have hAB : (T : ℝ) * norm2 u ^ 2 - pairing2 u x ≤ norm2 u * dist (v.nu2 x) (v.nu2 (T • u)) := by linarith
  have hsq := mul_self_le_mul_self hB hAB
  have key : norm2 u ^ 2 * ((T : ℝ) ^ 2 * norm2 u ^ 2 - 2 * T * pairing2 u x) ≤
      norm2 u ^ 2 * dist (v.nu2 x) (v.nu2 (T • u)) ^ 2 := by
    nlinarith [sq_nonneg (pairing2 u x)]
  have hCancelledBound := le_of_mul_le_mul_left key (by positivity)
  rw [hD]
  linarith

theorem nu_interp_dist_sq_le {x u : Filtration2 𝔏} (hx : x.mean2 = 0) (hu : u.mean2 = 0) (hu0 : u ≠ 0)
    (h : sectionMassDefect v u x = 0) {T : ℝ} (hOneLeT16 : 1 ≤ T) (hT : norm2 x ≤ T * norm2 u) :
    dist (v.nu2 (interp x (T.toNNReal • u) T⁻¹)) (interp (v.nu2 x) (v.nu2 (T.toNNReal • u)) T⁻¹) ^ 2 ≤
      T⁻¹ * norm2 x ^ 2 := by
  have hTPos4 : (0 : ℝ) < T := by linarith
  have hCoeToNNReal : ((T.toNNReal : ℝ≥0) : ℝ) = T := Real.coe_toNNReal T hTPos4.le
  have hs : T⁻¹ ∈ Set.Icc (0 : ℝ) 1 := ⟨inv_nonneg.mpr hTPos4.le, inv_le_one_of_one_le₀ hOneLeT16⟩
  have hSmulMean : (T.toNNReal • u).mean2 = 0 := by rw [Filtration2.degree_smul, hu, mul_zero]
  have hg : (interp x (T.toNNReal • u) T⁻¹).mean2 = 0 := by
    rw [geodesic_eq_smul_box _ _ hs, Filtration2.degree_box, Filtration2.degree_smul, Filtration2.degree_smul, hx, hSmulMean]; ring
  have hNuInterpolation := dist_sq_interp_le (v.nu2 x) (v.nu2 (T.toNNReal • u)) (v.nu2 (interp x (T.toNNReal • u) T⁻¹)) hs
  have h1 : dist (v.nu2 (interp x (T.toNNReal • u) T⁻¹)) (v.nu2 x) ≤ T⁻¹ * dist x (T.toNNReal • u) := by
    have := (v.center_properties (interp x (T.toNNReal • u) T⁻¹) x).1
    rw [centered_of_first_moment_zero hg, centered_of_first_moment_zero hx, dist_comm (interp x (T.toNNReal • u) T⁻¹) x,
      dist_left_geodesic _ _ hs] at this
    exact this
  have h2 : dist (v.nu2 (interp x (T.toNNReal • u) T⁻¹)) (v.nu2 (T.toNNReal • u)) ≤
      (1 - T⁻¹) * dist x (T.toNNReal • u) := by
    have := (v.center_properties (interp x (T.toNNReal • u) T⁻¹) (T.toNNReal • u)).1
    rw [centered_of_first_moment_zero hg, centered_of_first_moment_zero hSmulMean, dist_geodesic_right _ _ hs] at this
    exact this
  have hScaledEstimate := dist_sq_sub_nu_dist_sq_le v hx hu hu0 h (T := T.toNNReal) (Real.toNNReal_pos.mpr hTPos4)
    (by rw [hCoeToNNReal]; exact hT)
  have hFirstDistSqLe := mul_self_le_mul_self dist_nonneg h1
  have hSecondDistSqLe := mul_self_le_mul_self dist_nonneg h2
  have hs1 : 0 ≤ 1 - T⁻¹ := sub_nonneg.mpr hs.2
  have hss : 0 ≤ T⁻¹ * (1 - T⁻¹) := mul_nonneg hs.1 hs1
  have hWeightedSecondBound := mul_le_mul_of_nonneg_left hScaledEstimate hss
  have hA := mul_le_mul_of_nonneg_left hFirstDistSqLe hs1
  have hC := mul_le_mul_of_nonneg_left hSecondDistSqLe hs.1
  have hx2 : 0 ≤ T⁻¹ * T⁻¹ * norm2 x ^ 2 := by positivity
  nlinarith

theorem nu_dist_add_le {p p' u : Filtration2 𝔏} (hp : p.mean2 = 0) (hp' : p'.mean2 = 0) (hu : u.mean2 = 0)
    (h : sectionMassDefect v u p = 0) (h' : sectionMassDefect v u p' = 0) :
    dist (v.nu2 (p ⊞₂ u)) (v.nu2 (p' ⊞₂ u)) ≤ dist (v.nu2 p) (v.nu2 p') := by
  by_cases hu0 : u = 0
  · subst hu0
    rw [box_zero, box_zero]
  have hn : 0 < norm2 u := lt_of_le_of_ne (normOf_nonneg u) (fun h0 => hu0 (normOf_eq_zero.mp h0.symm))
  have hbound : ∀ {x : Filtration2 𝔏}, x.mean2 = 0 → sectionMassDefect v u x = 0 → ∀ T : ℝ, 1 ≤ T → norm2 x ≤ T * norm2 u →
      dist (v.nu2 (x ⊞₂ u)) (interp (v.nu2 x) (v.nu2 (T.toNNReal • u)) T⁻¹) ≤ (T⁻¹ + √(T⁻¹)) * norm2 x := by
    intro x hx hd T hOneLeT16 hT
    have hTPos4 : (0 : ℝ) < T := by linarith
    have hs : T⁻¹ ∈ Set.Icc (0 : ℝ) 1 := ⟨inv_nonneg.mpr hTPos4.le, inv_le_one_of_one_le₀ hOneLeT16⟩
    have hInvMulTNnreal : T⁻¹.toNNReal * T.toNNReal = 1 := by
      apply NNReal.eq
      rw [NNReal.coe_mul, Real.coe_toNNReal _ hs.1, Real.coe_toNNReal _ hTPos4.le, NNReal.coe_one]
      exact inv_mul_cancel₀ hTPos4.ne'
    have hInterpolationEq : interp x (T.toNNReal • u) T⁻¹ = (1 - T⁻¹).toNNReal • x ⊞₂ u := by
      rw [geodesic_eq_smul_box _ _ hs, smul_smul, hInvMulTNnreal, one_smul]
    have hInterpolationBound := nu_interp_dist_sq_le v hx hu hu0 hd hOneLeT16 hT
    rw [hInterpolationEq] at hInterpolationBound
    have hc : ((1 - T⁻¹).toNNReal • x ⊞₂ u).mean2 = 0 := by
      rw [Filtration2.degree_box, Filtration2.degree_smul, hx, hu]; ring
    have hBoxFirstMomentZero : (x ⊞₂ u).mean2 = 0 := by rw [Filtration2.degree_box, hx, hu]; ring
    have h1 : dist (v.nu2 (x ⊞₂ u)) (v.nu2 ((1 - T⁻¹).toNNReal • x ⊞₂ u)) ≤ T⁻¹ * norm2 x := by
      have := (v.center_properties (x ⊞₂ u) ((1 - T⁻¹).toNNReal • x ⊞₂ u)).1
      rw [centered_of_first_moment_zero hBoxFirstMomentZero, centered_of_first_moment_zero hc] at this
      refine this.trans ((dist_box_eq_of_compatible _ _ _ _).trans ?_)
      rw [dist_self, add_zero]
      have hr := MetricCone.dist_scale (1 : ℝ≥0) (1 - T⁻¹).toNNReal x
      rw [one_smul, NNReal.coe_one, Real.coe_toNNReal _ (sub_nonneg.mpr hs.2),
        show (1 : ℝ) - (1 - T⁻¹) = T⁻¹ by ring, abs_of_nonneg hs.1] at hr
      rw [hr]
      exact le_rfl
    have h2 : dist (v.nu2 ((1 - T⁻¹).toNNReal • x ⊞₂ u)) (interp (v.nu2 x) (v.nu2 (T.toNNReal • u)) T⁻¹) ≤
        √(T⁻¹) * norm2 x := by
      have := Real.sqrt_le_sqrt hInterpolationBound
      rwa [Real.sqrt_sq dist_nonneg, Real.sqrt_mul hs.1, Real.sqrt_sq (normOf_nonneg x)] at this
    calc dist (v.nu2 (x ⊞₂ u)) (interp (v.nu2 x) (v.nu2 (T.toNNReal • u)) T⁻¹)
        ≤ dist (v.nu2 (x ⊞₂ u)) (v.nu2 ((1 - T⁻¹).toNNReal • x ⊞₂ u)) +
          dist (v.nu2 ((1 - T⁻¹).toNNReal • x ⊞₂ u)) (interp (v.nu2 x) (v.nu2 (T.toNNReal • u)) T⁻¹) :=
          dist_triangle _ _ _
      _ ≤ T⁻¹ * norm2 x + √(T⁻¹) * norm2 x := add_le_add h1 h2
      _ = (T⁻¹ + √(T⁻¹)) * norm2 x := by ring
  have hLargeTBound : ∀ T : ℝ, max 1 (max (norm2 p / norm2 u) (norm2 p' / norm2 u)) ≤ T →
      dist (v.nu2 (p ⊞₂ u)) (v.nu2 (p' ⊞₂ u)) ≤
        dist (v.nu2 p) (v.nu2 p') + (T⁻¹ + √(T⁻¹)) * (norm2 p + norm2 p') := by
    intro T hT
    have hOneLeT16 : 1 ≤ T := le_trans (le_max_left _ _) hT
    have hTPos4 : (0 : ℝ) < T := by linarith
    have hs : T⁻¹ ∈ Set.Icc (0 : ℝ) 1 := ⟨inv_nonneg.mpr hTPos4.le, inv_le_one_of_one_le₀ hOneLeT16⟩
    have hNormPLeScaledU : norm2 p ≤ T * norm2 u := by
      have : norm2 p / norm2 u ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hT
      rwa [div_le_iff₀ hn] at this
    have hNormPPrimeLeScaledU : norm2 p' ≤ T * norm2 u := by
      have : norm2 p' / norm2 u ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hT
      rwa [div_le_iff₀ hn] at this
    have hPBound := hbound hp h T hOneLeT16 hNormPLeScaledU
    have hPPrimeBound := hbound hp' h' T hOneLeT16 hNormPPrimeLeScaledU
    have hInterpolationDistLe := dist_geodesic_le (v.nu2 p) (v.nu2 (T.toNNReal • u)) (v.nu2 p') (v.nu2 (T.toNNReal • u)) hs
    rw [dist_self, mul_zero, add_zero] at hInterpolationDistLe
    have hDistNuNonneg := dist_nonneg (x := v.nu2 p) (y := v.nu2 p')
    have hScaledDistNonneg := mul_nonneg hs.1 hDistNuNonneg
    calc dist (v.nu2 (p ⊞₂ u)) (v.nu2 (p' ⊞₂ u))
        ≤ dist (v.nu2 (p ⊞₂ u)) (interp (v.nu2 p) (v.nu2 (T.toNNReal • u)) T⁻¹) +
          dist (interp (v.nu2 p) (v.nu2 (T.toNNReal • u)) T⁻¹) (interp (v.nu2 p') (v.nu2 (T.toNNReal • u)) T⁻¹) +
          dist (interp (v.nu2 p') (v.nu2 (T.toNNReal • u)) T⁻¹) (v.nu2 (p' ⊞₂ u)) := dist_triangle4 _ _ _ _
      _ ≤ (T⁻¹ + √(T⁻¹)) * norm2 p + (1 - T⁻¹) * dist (v.nu2 p) (v.nu2 p') +
          (T⁻¹ + √(T⁻¹)) * norm2 p' := by
          rw [dist_comm (interp (v.nu2 p') (v.nu2 (T.toNNReal • u)) T⁻¹) (v.nu2 (p' ⊞₂ u))]
          exact add_le_add (add_le_add hPBound hInterpolationDistLe) hPPrimeBound
      _ ≤ dist (v.nu2 p) (v.nu2 p') + (T⁻¹ + √(T⁻¹)) * (norm2 p + norm2 p') := by nlinarith
  have hlim : Tendsto (fun T : ℝ => dist (v.nu2 p) (v.nu2 p') + (T⁻¹ + √(T⁻¹)) * (norm2 p + norm2 p')) atTop
      (𝓝 (dist (v.nu2 p) (v.nu2 p'))) := by
    have h1 : Tendsto (fun T : ℝ => T⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    have h2 : Tendsto (fun T : ℝ => √(T⁻¹)) atTop (𝓝 0) := by
      have := (Real.continuous_sqrt.tendsto 0).comp h1
      simpa [Function.comp_def, Real.sqrt_zero] using this
    have := ((h1.add h2).mul_const (norm2 p + norm2 p')).const_add (dist (v.nu2 p) (v.nu2 p'))
    simpa using this
  exact ge_of_tendsto hlim (eventually_atTop.2 ⟨_, hLargeTBound⟩)

end ZeroEstimates
