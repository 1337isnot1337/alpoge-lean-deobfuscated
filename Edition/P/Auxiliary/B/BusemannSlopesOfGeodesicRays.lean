/- Reading edition
Defines ray pairing approximants and Busemann slopes of constant-speed geodesics, proving
convergence, monotone upper bounds, Lipschitz continuity in the base point, isometry
invariance and linear scaling under reparametrization.
-/

module

public import P.Auxiliary.C.CATZeroGeodesicInterpolationPart2

@[expose] public section

open Filter Topology Set
open scoped NNReal
noncomputable section
namespace AuxiliaryTheory
namespace CompleteCATZeroSpace
variable {X : Type*} [MetricSpace X] {γ γ' : ℝ≥0 → X} {c c' : ℝ}

def rayPairingApprox (γ : ℝ≥0 → X) (n : X) (t : ℝ≥0) : ℝ :=
  (dist (γ 0) (γ t) ^ 2 - dist n (γ t) ^ 2) / (2 * t)

theorem rayPairing_eq_of_tendsto {n : X} {b : ℝ} (h : Tendsto (rayPairingApprox γ n) atTop (𝓝 b)) : busemannSlope γ n = b :=
  h.limUnder_eq

theorem rayPairing_isometry {Y : Type*} [MetricSpace Y] {g : X → Y} (hg : Isometry g)
    (γ : ℝ≥0 → X) (n : X) :
    busemannSlope (fun t => g (γ t)) (g n) = busemannSlope γ n := by
  simp only [busemannSlope, hg.dist_eq]

theorem tendsto_const_div_two_mul (a : ℝ) :
    Tendsto (fun t : ℝ≥0 => a / (2 * (t : ℝ))) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop ((NNReal.tendsto_coe_atTop.2 tendsto_id).const_mul_atTop two_pos)

theorem rayPairing_basepoint (γ : ℝ≥0 → X) : busemannSlope γ (γ 0) = 0 := by
  apply rayPairing_eq_of_tendsto
  have e : rayPairingApprox γ (γ 0) = fun _ => 0 := by funext t; simp [rayPairingApprox]
  rw [e]
  exact tendsto_const_nhds

theorem isRay_const (p : X) : isConstSpeedGeodesic (fun _ => p) 0 := by
  intro s t; simp

theorem rayPairing_const (p n : X) : busemannSlope (fun _ => p) n = 0 := by
  apply rayPairing_eq_of_tendsto
  convert tendsto_const_div_two_mul (-(dist n p ^ 2)) using 1
  funext t; simp [rayPairingApprox, neg_div]

theorem isConstSpeedGeodesic.dist_zero_left2 (h : isConstSpeedGeodesic γ c) (t : ℝ≥0) : dist (γ 0) (γ t) = c * t := by
  simp [h 0 t]

private theorem isConstSpeedGeodesic.speed_nonneg (h : isConstSpeedGeodesic γ c) : 0 ≤ c := by
  have h1 := h.dist_zero_left2 1
  rw [NNReal.coe_one, mul_one] at h1
  rw [← h1]; exact dist_nonneg

variable [CompleteCATZeroSpace X]

theorem isConstSpeedGeodesic.eq_geodesic_point_div (h : isConstSpeedGeodesic γ c) {s t : ℝ≥0} (hst : s ≤ t) (ht : 0 < t) :
    γ s = interp (γ 0) (γ t) (s / t) := by
  have ht' : (0:ℝ) < t := ht
  have hst' : (s:ℝ) ≤ t := hst
  have hs' : (0:ℝ) ≤ s := s.2
  have hd : dist (γ s) (γ t) = c * (t - s) := by
    rw [h s t, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hst')]
  apply eq_geodesic_of_dist_le ⟨div_nonneg hs' ht'.le, (div_le_one ht').2 hst'⟩
  · rw [h.dist_zero_left2, h.dist_zero_left2]; apply le_of_eq; field_simp
  · rw [hd, h.dist_zero_left2]; apply le_of_eq; field_simp

theorem isConstSpeedGeodesic.antitoneOn_corrected_rayPairingApprox (h : isConstSpeedGeodesic γ c) (n : X) :
    AntitoneOn (fun t : ℝ≥0 => rayPairingApprox γ n t + dist n (γ 0) ^ 2 / (2 * t)) (Ioi 0) := by
  intro s hs t ht hst
  have hs' : (0:ℝ) < s := hs
  have ht' : (0:ℝ) < t := ht
  have hst' : (s:ℝ) ≤ t := hst
  have hSegmentEstimate := dist_sq_interp_le (γ 0) (γ t) n (t := (s:ℝ) / t)
    ⟨div_nonneg hs'.le ht'.le, (div_le_one ht').2 hst'⟩
  rw [← h.eq_geodesic_point_div hst ht, h.dist_zero_left2] at hSegmentEstimate
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = (s:ℝ) / t := ⟨_, rfl⟩
  rw [← hτ] at hSegmentEstimate
  have hSEqTauMulT : (s:ℝ) = τ * t := by rw [hτ, div_mul_cancel₀ _ ht'.ne']
  simp only [rayPairingApprox, h.dist_zero_left2]
  rw [← add_div, ← add_div, div_le_div_iff₀ (by positivity) (by positivity), hSEqTauMulT]
  nlinarith [mul_le_mul_of_nonneg_left hSegmentEstimate ht'.le]

omit [CompleteCATZeroSpace X] in
theorem isConstSpeedGeodesic.corrected_rayPairingApprox_lower_bound (h : isConstSpeedGeodesic γ c) (n : X) {t : ℝ≥0} (ht : 0 < t) :
    -(c * dist n (γ 0)) ≤ rayPairingApprox γ n t + dist n (γ 0) ^ 2 / (2 * t) := by
  have ht' : (0:ℝ) < t := ht
  have hc := h.speed_nonneg
  have hDistGammaLe : dist n (γ t) ≤ dist n (γ 0) + c * t :=
    (dist_triangle _ _ _).trans_eq (by rw [h.dist_zero_left2])
  have h0 : 0 ≤ dist n (γ t) := dist_nonneg
  simp only [rayPairingApprox, h.dist_zero_left2]
  rw [← add_div, le_div_iff₀ (by positivity)]
  nlinarith [mul_le_mul hDistGammaLe hDistGammaLe h0 (by positivity)]

theorem isConstSpeedGeodesic.tendsto_rayPairingApprox_and_le (h : isConstSpeedGeodesic γ c) (n : X) :
    Tendsto (rayPairingApprox γ n) atTop (𝓝 (busemannSlope γ n)) ∧
    ∀ t, 0 < t → busemannSlope γ n ≤ rayPairingApprox γ n t + dist n (γ 0) ^ 2 / (2 * t) := by
  have : Nonempty (Ioi (0:ℝ≥0)) := ⟨⟨1, one_pos⟩⟩
  have hbdd : BddBelow (range fun t : Ioi (0:ℝ≥0) =>
      rayPairingApprox γ n t + dist n (γ 0) ^ 2 / (2 * (t : ℝ≥0))) :=
    ⟨-(c * dist n (γ 0)), by rintro _ ⟨t, rfl⟩; exact h.corrected_rayPairingApprox_lower_bound n t.2⟩
  obtain ⟨L, hL⟩ : ∃ L, L = ⨅ t : Ioi (0:ℝ≥0), rayPairingApprox γ n t + dist n (γ 0) ^ 2 / (2 * (t : ℝ≥0)) :=
    ⟨_, rfl⟩
  have hle : ∀ t : ℝ≥0, 0 < t → L ≤ rayPairingApprox γ n t + dist n (γ 0) ^ 2 / (2 * t) := fun t ht =>
    hL ▸ ciInf_le hbdd ⟨t, ht⟩
  have hF : Tendsto (fun t : ℝ≥0 => rayPairingApprox γ n t + dist n (γ 0) ^ 2 / (2 * t)) atTop (𝓝 L) := by
    refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
    · filter_upwards [eventually_gt_atTop 0] with t ht using ha.trans_le (hle t ht)
    · rw [hL] at hb
      obtain ⟨t₀, ht₀⟩ := exists_lt_of_ciInf_lt hb
      have h0 : (0:ℝ≥0) < t₀ := t₀.2
      filter_upwards [eventually_ge_atTop (t₀ : ℝ≥0)] with t ht
      exact (h.antitoneOn_corrected_rayPairingApprox n h0 (show (0:ℝ≥0) < t from h0.trans_le ht) ht).trans_lt ht₀
  have hQ : Tendsto (rayPairingApprox γ n) atTop (𝓝 L) := by
    have := hF.sub (tendsto_const_div_two_mul (dist n (γ 0) ^ 2))
    rw [sub_zero] at this
    exact this.congr fun t => add_sub_cancel_right _ _
  rw [rayPairing_eq_of_tendsto hQ]
  exact ⟨hQ, hle⟩

theorem isConstSpeedGeodesic.tendsto_rayPairingApprox (h : isConstSpeedGeodesic γ c) (n : X) : Tendsto (rayPairingApprox γ n) atTop (𝓝 (busemannSlope γ n)) :=
  (h.tendsto_rayPairingApprox_and_le n).1

theorem isConstSpeedGeodesic.dist_sq_at_one_le (h : isConstSpeedGeodesic γ c) (n : X) :
    dist n (γ 1) ^ 2 ≤ dist n (γ 0) ^ 2 + c ^ 2 - 2 * busemannSlope γ n := by
  have := (h.tendsto_rayPairingApprox_and_le n).2 1 one_pos
  simp only [rayPairingApprox, h.dist_zero_left2, NNReal.coe_one, mul_one] at this
  linarith

theorem isConstSpeedGeodesic.rayPairing_sub_sub_le (h : isConstSpeedGeodesic γ c) (h' : isConstSpeedGeodesic γ' c') {D : ℝ}
    (hD : ∀ t, dist (γ t) (γ' t) ≤ D * t) (n n' : X) :
    (busemannSlope γ n - busemannSlope γ' n) - (busemannSlope γ n' - busemannSlope γ' n') ≤ D * dist n n' := by
  refine le_of_tendsto (((h.tendsto_rayPairingApprox n).sub (h'.tendsto_rayPairingApprox n)).sub
    ((h.tendsto_rayPairingApprox n').sub (h'.tendsto_rayPairingApprox n'))) ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  have ht' : (0:ℝ) < t := ht
  have hq := normalize_to_quadric n n' (γ t) (γ' t)
  have hm := mul_le_mul_of_nonneg_left (hD t)
    (mul_nonneg zero_le_two (dist_nonneg (x := n) (y := n')))
  have e : ∀ a b d e : ℝ, a / (2 * t) - b / (2 * t) - (d / (2 * t) - e / (2 * t)) =
      (a - b - (d - e)) / (2 * t) := by intros; ring
  simp only [rayPairingApprox]
  rw [e, div_le_iff₀ (by positivity)]
  nlinarith

theorem isConstSpeedGeodesic.abs_rayPairing_sub_sub_le (h : isConstSpeedGeodesic γ c) (h' : isConstSpeedGeodesic γ' c') {D : ℝ}
    (hD : ∀ t, dist (γ t) (γ' t) ≤ D * t) (n n' : X) :
    |(busemannSlope γ n - busemannSlope γ' n) - (busemannSlope γ n' - busemannSlope γ' n')| ≤ D * dist n n' := by
  refine abs_sub_le_iff.2 ⟨h.rayPairing_sub_sub_le h' hD n n', ?_⟩
  rw [dist_comm]; exact h.rayPairing_sub_sub_le h' hD n' n

theorem isConstSpeedGeodesic.abs_rayPairing_sub_le (h : isConstSpeedGeodesic γ c) (n n' : X) : |busemannSlope γ n - busemannSlope γ n'| ≤ c * dist n n' := by
  have := h.abs_rayPairing_sub_sub_le (isRay_const (γ 0)) (D := c)
    (fun t => (dist_comm _ _).trans_le (h.dist_zero_left2 t).le) n n'
  simpa [rayPairing_const] using this

theorem isConstSpeedGeodesic.continuous_rayPairing (h : isConstSpeedGeodesic γ c) : Continuous (busemannSlope γ) :=
  (LipschitzWith.of_dist_le_mul (K := ⟨c, h.speed_nonneg⟩) fun n n' => by
    rw [Real.dist_eq]; exact h.abs_rayPairing_sub_le n n').continuous

theorem isConstSpeedGeodesic.rayPairing_reparametrize (h : isConstSpeedGeodesic γ c) (ξ : ℝ≥0) (n : X) :
    busemannSlope (fun t => γ (t * ξ)) n = ξ * busemannSlope γ n := by
  rcases eq_zero_or_pos ξ with hξ | hξ
  · subst hξ; simp [rayPairing_const]
  · apply rayPairing_eq_of_tendsto
    have hXiRealPos : (0:ℝ) < ξ := hξ
    refine (((h.tendsto_rayPairingApprox n).comp (tendsto_id.atTop_mul_const hξ)).const_mul (ξ:ℝ)).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    have ht' : (0:ℝ) < t := ht
    simp only [Function.comp, id, rayPairingApprox, zero_mul, NNReal.coe_mul]
    field_simp

end CompleteCATZeroSpace
end AuxiliaryTheory
