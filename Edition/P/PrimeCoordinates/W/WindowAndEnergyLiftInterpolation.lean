/- Reading edition
Constructs lifts for interpolated level functions, bounds errors from truncating energy
weights, and decomposes projective interpolation into pencil and companion contributions.
-/

module

public import P.PrimeCoordinates.L.LiftedProjectiveShiftGeometry
public import P.PrimeCoordinates.A.AffineWindowWeightGeometry

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.ProjectiveLifts
open MetricCone CompleteCATZeroSpace
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {j : ℕ} {D : WeightedSupportSystem W} {η l : ℝ} {G : LevelFunction W j}

abbrev interpolated (G : LevelFunction W j) (G' : LevelFunction W (j + 1)) (α : ℝ≥0) : LevelFunction W (j + 1) := fun E => (1 - α) • G.up (j + 1) E ⊞₂ α • G' E

omit [Fact p.Prime] in
private theorem scaled_window_weight_formulas (h : Orthogonal2 p η l) {α : ℝ≥0} (hα : α ≤ 1) {k : ℕ} (hk : 2 * Real.exp (dyadicScale η) ≤ k * α)
    {γ : ℝ → ℝ≥0} (e : ∀ μ, (γ μ : ℝ) = lo η l * α * windowIndicator η l μ) (μ : ℝ) :
    (γ μ = 0 ∨ 2 * μ ≤ k * (γ μ : ℝ) ∧ (γ μ : ℝ) ≤ μ) ∧
      (scaledWeightExcess k γ μ : ℝ) = (k * α * lo η l - μ) * windowIndicator η l μ ∧ (supportIdentityWeight γ μ : ℝ) = μ * windowIndicator η l μ := by
  have hLoPos := lo_pos h
  by_cases hw : μ ∈ joinShiftedUnit η l
  · have e₁ : (γ μ : ℝ) = lo η l * α := by simpa [window_indicator_of_mem hw] using e μ
    have two : 2 * μ ≤ k * (γ μ : ℝ) := by
      have := mul_le_mul_of_nonneg_left hk hLoPos.le
      have := hw.2.trans_eq (upper_scale_eq_lo_mul_exp_variance h)
      rw [e₁]
      linarith
    obtain ⟨a, b⟩ := split_weights_of_double_le (hLoPos.trans hw.1) two
    refine ⟨.inr ⟨two, e₁ ▸ (mul_le_of_le_one_right hLoPos.le hα).trans hw.1.le⟩, ?_, ?_⟩
    · rw [a, e₁, window_indicator_of_mem hw, NNReal.coe_one]
      ring
    · rw [b, window_indicator_of_mem hw, NNReal.coe_one,    mul_one]
  · have e₀ : γ μ = 0 := by simpa [window_indicator_of_not_mem hw] using e μ
    simp [e₀, split_weights_of_zero (k     := k) e₀, window_indicator_of_not_mem hw]

private theorem abs_scaled_window_error_le (h : Orthogonal2 p η l) {k : ℝ} (hk : 0 < k) (μ : ℝ) :
    |(μ / (k * lo η l) - k⁻¹) * windowIndicator η l μ| ≤ η / k * windowIndicator η l μ := by
  by_cases hw : μ ∈ joinShiftedUnit η l
  · have hLoPos := lo_pos h
    have up : μ ≤ lo η l * (1 + η) := (hw.2.trans_eq (upper_scale_eq_lo_mul_exp_variance h)).le.trans (by gcongr; exact h.variance_le_two.2.2)
    have e : μ / (k * lo η l) - k⁻¹ = (μ - lo η l) / lo η l / k := by field_simp
    rw [window_indicator_of_mem hw, NNReal.coe_one, mul_one, mul_one, e,
      abs_of_nonneg (div_nonneg (div_nonneg (sub_nonneg.2 hw.1.le) hLoPos.le) hk.le)]
    gcongr
    rw [div_le_iff₀ hLoPos]
    linarith
  · simp [window_indicator_of_not_mem hw]

private def truncatedEnergy (η l : ℝ) (k : ℕ) : ℝ → ℝ≥0 := {μ | 2 * μ ≤ k * (energy η l μ : ℝ)}.indicator (energy η l)
private theorem truncated_energy_admissible (k : ℕ) : isAdmissibleWeight p (truncatedEnergy η l k) := (energy_admissible η l).indicator3 (measurableSet_le
  (measurable_id.const_mul 2) ((measurable_coe_nnreal_real.comp (energy_admissible (p := p) η l).1).const_mul _))
private theorem truncated_energy_error_bounds (h : Orthogonal2 p η l) (k : ℕ) {μ : ℝ} (hμ : μ ∈ Set.Ico (1 : ℝ) p) :
    (truncatedEnergy η l k μ = 0 ∨ 2 * μ ≤ k * (truncatedEnergy η l k μ : ℝ) ∧ (truncatedEnergy η l k μ : ℝ) ≤ μ) ∧
      |(k * energy η l μ : ℝ) - k * truncatedEnergy η l k μ| ≤ 2 * upperWindow η l * windowIndicator η l μ ∧
      |(scaledWeightExcess k (truncatedEnergy η l k) μ : ℝ) - k * truncatedEnergy η l k μ| ≤ upperWindow η l * windowIndicator η l μ ∧
      |(supportIdentityWeight (truncatedEnergy η l k) μ : ℝ) - 0| ≤ upperWindow η l * windowIndicator η l μ := by
  have hMuPos : 0 < μ := zero_lt_one.trans_le hμ.1
  have hInvNonneg4 : 0 ≤ upperWindow η l := mul_nonneg (by linarith [h.routing_lower_bound]) (by linarith [h.hEtaNonneg3])
  obtain ⟨small, supp⟩ := h.energy_bound_and_pos_iff μ
  by_cases hundred_le_lam : 2 * μ ≤ k * (energy η l μ : ℝ)
  · have e : truncatedEnergy η l k μ = energy η l μ := Set.indicator_of_mem (s := {μ | 2 * μ ≤ k * (energy η l μ : ℝ)}) hundred_le_lam _
    have hw : μ ∈ joinShiftedUnit η l := supp.1 (pos_of_ne_zero fun e₀ => by rw [e₀] at hundred_le_lam; simp at hundred_le_lam; linarith)
    obtain ⟨a, b⟩ := split_weights_of_double_le (γ := truncatedEnergy η l k) hMuPos (e ▸ hundred_le_lam)
    have low : η * l / 2 ≤ lo η l := by rw [lo]; nlinarith [h.routing_lower_bound, h.hEtaNonneg3, h.eta_lt_quarter]
    rw [a, b, e, window_indicator_of_mem hw]
    refine ⟨.inr ⟨hundred_le_lam, small.trans (low.trans hw.1.le)⟩, by simpa using hInvNonneg4, ?_, ?_⟩ <;>
      simpa [abs_of_pos hMuPos] using hw.2.le
  · have e : truncatedEnergy η l k μ = 0 := Set.indicator_of_notMem (s := {μ | 2 * μ ≤ k * (energy η l μ : ℝ)}) hundred_le_lam _
    obtain ⟨a, b⟩ := split_weights_of_zero (k := k) e
    rw [a, b, e]
    refine ⟨.inl rfl, ?_, by simpa using mul_nonneg hInvNonneg4 (NNReal.coe_nonneg _),
      by simpa using mul_nonneg hInvNonneg4 (NNReal.coe_nonneg _)⟩
    rw [NNReal.coe_zero, mul_zero, sub_zero, abs_of_nonneg (by positivity)]
    by_cases hw : μ ∈ joinShiftedUnit η l
    · rw [window_indicator_of_mem hw, NNReal.coe_one]
      linarith [hw.2, not_le.1 hundred_le_lam]
    · simp [window_indicator_of_not_mem hw, nonpos_iff_eq_zero.1 (not_lt.1 (mt supp.1 hw))]

variable [W.IsDense] {O : GrowthActionCompatibility D η l G} (h : Orthogonal2 p η l) (hG : Good D η l j G)
include h hG
theorem lift_level_step {G' : LevelFunction W (j + 1)} (hG' : O.Lift 1 (windowIndicator η l) G') {α : ℝ≥0} (hα : α ≤ 1) :
    O.Lift 1 (α • windowIndicator η l) (interpolated G G' α) := by
  simpa [tsub_add_cancel_of_le hα] using ((O.lift_up_zero h hG).smul h hG (1 - α)).box h hG (hG'.smul h hG α)

omit [W.IsDense] h hG in
private theorem rat_indicator_eq_pencil_box {γ : ℝ → ℝ≥0} (hγ : isAdmissibleWeight p γ) (g : LinearGroup p j) (C : Finset (OnePoint (ZMod p)))
    (e : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ = 0 ∨ 2 * μ ≤ C.card * (γ μ : ℝ) ∧ (γ μ : ℝ) ≤ μ) (s) :
    ratIndicator O γ g C s = O.Z.F (scaledWeightExcess C.card γ) (generatorPencil g s) ⊞₂ O.Z.F (supportIdentityWeight γ) (generatorPencil g (companionPoint s)) :=
  O.Z.projective_two_direction_formula (generator_forms_independent g) hγ C e (ne_companion_point s)

theorem level_step_projective_estimate {G' : LevelFunction W (j + 1)} (hG' : O.Lift 1 (windowIndicator η l) G') {α : ℝ≥0} (hα : α ≤ 1) (g : LinearGroup p j)
    (C : Finset (OnePoint (ZMod p))) (hk : 2 * Real.exp (dyadicScale η) ≤ C.card * α) (s) :
    let c : ℝ≥0 := (lo η l).toNNReal
    let x := scaledShiftFamily (fun E => c • interpolated G G' α E) (fun E => c • G.up (j + 1) E) g
    norm2 (fibreInterp p C x s) ^ 2 = C.card ^ 2 * norm2 (x s) ^ 2 - 2 * C.card * α * lo η l * (upperWindow η l - lo η l) +
      (upperWindow η l ^ 2 - lo η l ^ 2) ∧
    dist (fibreInterp p C x s) ((C.card : ℝ≥0) • x s) ^ 2 = upperWindow η l ^ 2 - lo η l ^ 2 ∧
    dist (((C.card : ℝ≥0) * c)⁻¹ • fibreInterp p C x s) (scaledShiftFamily (interpolated G G' (α - (C.card : ℝ≥0)⁻¹)) (interpolated G G' (C.card : ℝ≥0)⁻¹) g s) ≤
      η * √(2 * dyadicScale η) / C.card := by
  intro c x
  have hLoPos := lo_pos h
  have hc : (c : ℝ) = lo η l := Real.coe_toNNReal _ hLoPos.le
  have hq : O.Lift c (c • α • windowIndicator η l) fun E => c • interpolated G G' α E := by
    simpa using (lift_level_step h hG hG' hα).smul h hG c
  set γ := c • α • windowIndicator η l
  have eγ : ∀ μ, (γ μ : ℝ) = lo η l * α * windowIndicator η l μ := fun μ => by simp [γ, hc, mul_assoc]
  have weight3 := scaled_window_weight_formulas h hα hk eγ
  have hWeight := rat_indicator_eq_pencil_box (O := O) hq.weight3 g C (fun μ _ => (weight3 μ).1) s
  have law := O.extendedGroupLaw h hG
  have d₀ := generator_pencil_ne_zero g s
  have d₁ := generator_pencil_ne_zero g (companionPoint s)
  have ind := pencil_companion_independent (generator_forms_independent g) s
  have on := scaled_weight_excess_admissible hq.weight3 C.card
  have off := support_identity_weight_admissible hq.weight3
  have hOffDiag := norm_sq_of_affine_window O.Z law h d₁ off 0 1 fun μ _ => by rw [(weight3 μ).2.2]; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [interpolated_shift_norm_sq h hG hq, scaled_shift_norm_sq h hG hq, hWeight, normOf_box_sq, O.Z.gram_F_F_indep on off ind, hOffDiag,
      norm_sq_of_affine_window O.Z law h d₀ on (C.card * α * lo η l) (-1) fun μ _ => by rw [(weight3 μ).2.1]; ring,
      norm_sq_of_affine_window O.Z law h d₀ hq.weight3 (lo η l * α) 0 fun μ _ => by rw [eγ]; ring]
    ring
  · rw [interpolated_shift_dist_eq h hG hq, hWeight, ← box_zero (O.Z.F (_ • γ) _), ← embed_base_eq_zero O.Z d₁,
      dist_sq_box_independent_weights O.Z ind on off (hq.weight3.smul _) zero_weight_admissible, embed_base_eq_zero O.Z d₁, ← norm2, hOffDiag,
      dist_sq_of_affine_window_diff O.Z law h d₀ on (hq.weight3.smul _) 0 (-1) fun μ _ => by simp [(weight3 μ).2.1, eγ]; ring]
    ring
  have hTwoLeCardMul : (2 : ℝ) ≤ C.card * α := le_trans (by linarith [Real.add_one_le_exp (dyadicScale η), h.variance_le_two.1, h.hEtaNonneg3]) hk
  have hTwoLeCard : (2 : ℝ) ≤ C.card := hTwoLeCardMul.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) hα)
  have hK6 : (0 : ℝ) < C.card := by linarith
  have inv : (C.card : ℝ≥0)⁻¹ ≤ α := by
    rw [← NNReal.coe_le_coe, NNReal.coe_inv, NNReal.coe_natCast, inv_le_iff_one_le_mul₀' hK6]
    linarith
  have hCardMulNe : (C.card : ℝ≥0) * c ≠ 0 := by
    rw [← NNReal.coe_ne_zero, NNReal.coe_mul, hc]
    exact (mul_pos hK6 hLoPos).ne'
  have l₀ := lift_level_step h hG hG' (tsub_le_self.trans hα : α - (C.card : ℝ≥0)⁻¹ ≤ 1)
  have l₁ := lift_level_step h hG hG' (inv.trans hα)
  obtain ⟨mem, inducedMap⟩ := interpolated_shift_mem_and_image h hG hq g C s
  obtain ⟨mem', hSpec⟩ := lifted_shift_growth_and_image h hG l₀ l₁ g s
  have T := eq_zero_of_zsmul_eq_zero O h hG g
  rw [← (map_preserves_cone_geometry h hG O.T ((isSubcone_and_isClosed h hG g).1.smul _ _ mem) (EventuallyMatchesGrowth.mem_growth_matching_closure mem')).1, O.T.transfer_smul2, ← GrowthActionCompatibility.inducedMap, ← GrowthActionCompatibility.inducedMap,
    inducedMap, hSpec, smul_box _ (ratIndicator O γ g C s), smul_smul, inv_mul_cancel₀ hCardMulNe, hWeight, smul_box, ← O.Z.F_smul_weight on _ d₀,
    ← O.Z.F_smul_weight off _ d₁,
    T.dist_box_eq_of_compatible (T.orthogonal_to_both_box (weighted_form_orthogonal_to_pair O h hG g (on.smul _) d₀) (weighted_form_orthogonal_to_pair O h hG g (off.smul _) d₁))
      (T.orthogonal_to_both_box (weighted_form_orthogonal_to_pair O h hG g l₀.weight3 d₀) (weighted_form_orthogonal_to_pair O h hG g l₁.weight3 d₁))]
  have hEtaNonneg3 : 0 ≤ η / C.card := div_nonneg h.hEtaNonneg3.le hK6.le
  have b₀ := dist_embed_le_sqrt_sum O.Z law h d₀ (on.smul ((C.card : ℝ≥0) * c)⁻¹) l₀.weight3 hEtaNonneg3 fun μ _ => by
    refine (abs_scaled_window_error_le h hK6 μ).trans_eq' ((abs_neg _).symm.trans (congrArg _ ?_))
    simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, NNReal.coe_inv, NNReal.coe_sub inv, NNReal.coe_natCast,
      hc, (weight3 μ).2.1]
    field_simp
    ring
  have b₁ := dist_embed_le_sqrt_sum O.Z law h d₁ (off.smul ((C.card : ℝ≥0) * c)⁻¹) l₁.weight3 hEtaNonneg3 fun μ _ => by
    refine (abs_scaled_window_error_le h hK6 μ).trans_eq' (congrArg _ ?_)
    simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, NNReal.coe_inv, NNReal.coe_natCast, hc, (weight3 μ).2.2]
    ring
  have hScaleNonneg : 0 ≤ dyadicScale η := by linarith [h.variance_le_two.1, h.hEtaNonneg3]
  refine (sq_le_sq₀ dist_nonneg (div_nonneg (mul_nonneg h.hEtaNonneg3.le (Real.sqrt_nonneg _)) hK6.le)).1 ?_
  rw [dist_sq_box_independent_weights O.Z ind (on.smul _) (off.smul _) l₀.weight3 l₁.weight3]
  refine (add_le_add (pow_le_pow_left₀ dist_nonneg b₀ 2) (pow_le_pow_left₀ dist_nonneg b₁ 2)).trans_eq ?_
  rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hScaleNonneg, Real.sq_sqrt (by linarith)]
  ring

theorem energy_lift_projective_estimate {q : LevelFunction W (j + 1)} (hq : O.Lift (upperThreshold η l) (energy η l) q) (g : LinearGroup p j) (C : Finset (OnePoint (ZMod p))) (s) :
    let Φ := scaledShiftFamily q (fun E => upperThreshold η l • G.up (j + 1) E) g
    dist (fibreInterp p C Φ s) ((C.card : ℝ≥0) • Φ s) ≤ 7 * l * √(dyadicScale η) := by
  intro Φ
  have law := O.extendedGroupLaw h hG
  have ψ' := truncated_energy_admissible (p := p) (η := η) (l := l) C.card
  have hInvNonneg4 : 0 ≤ upperWindow η l := mul_nonneg (by linarith [h.routing_lower_bound]) (by linarith [h.hEtaNonneg3])
  have pass : ∀ v, dist (O.Z.F ((C.card : ℝ≥0) • energy η l) (generatorPencil g v))
      (O.Z.F ((C.card : ℝ≥0) • truncatedEnergy η l C.card) (generatorPencil g v)) ≤ 2 * upperWindow η l * √(dyadicScale η) := fun v => dist_embed_le_sqrt_sum O.Z law h (generator_pencil_ne_zero g v) (hq.weight3.smul _) (ψ'.smul _)
    (by linarith) fun μ hμ => by simpa using (truncated_energy_error_bounds h C.card hμ).2.1
  have hDistLe : dist (ratIndicator O (energy η l) g C s) (ratIndicator O (truncatedEnergy η l C.card) g C s) ≤ 2 * upperWindow η l * √(dyadicScale η) := by
    rcases C.eq_empty_or_nonempty with rfl | ne
    · exact (dist_projective_op_le_sum _ s).trans (by rw [Finset.sum_empty]; positivity)
    have hK6 : (0 : ℝ) < C.card := by exact_mod_cast ne.card_pos
    refine (dist_projective_op_le_sum C s).trans ((Finset.sum_le_card_nsmul _ _ (2 * upperWindow η l * √(dyadicScale η) / C.card) fun v _ => ?_).trans_eq ?_)
    · have := pass v
      rw [O.Z.F_smul_weight hq.weight3 _ (generator_pencil_ne_zero g v), O.Z.F_smul_weight ψ' _ (generator_pencil_ne_zero g v), MetricCone.dist_smul_smul] at this
      rwa [le_div_iff₀' hK6]
    · rw [nsmul_eq_mul, mul_div_cancel₀ _ hK6.ne']
  have han : dist (ratIndicator O (truncatedEnergy η l C.card) g C s) (O.Z.F ((C.card : ℝ≥0) • truncatedEnergy η l C.card) (generatorPencil g s)) ≤
      upperWindow η l * √(dyadicScale η) + upperWindow η l * √(dyadicScale η) := by
    rw [rat_indicator_eq_pencil_box ψ' g C fun μ hμ => (truncated_energy_error_bounds h C.card hμ).1, ← box_zero (O.Z.F (_ • _) _),
      ← embed_base_eq_zero O.Z (generator_pencil_ne_zero g (companionPoint s))]
    exact (dist_box_eq_of_compatible _ _ _ _).trans (add_le_add
      (dist_embed_le_sqrt_sum O.Z law h (generator_pencil_ne_zero g s) (scaled_weight_excess_admissible ψ' _) (ψ'.smul _) hInvNonneg4 fun μ hμ => by
        simpa using (truncated_energy_error_bounds h C.card hμ).2.2.1)
      (dist_embed_le_sqrt_sum O.Z law h (generator_pencil_ne_zero g _) (support_identity_weight_admissible ψ') zero_weight_admissible hInvNonneg4 fun μ hμ =>
        (truncated_energy_error_bounds h C.card hμ).2.2.2))
  have hSixLeSeven : 6 * upperWindow η l ≤ 7 * l := by rw [upperWindow]; nlinarith [h.routing_lower_bound, h.eta_lt_quarter]
  rw [interpolated_shift_dist_eq h hG hq]
  refine (dist_triangle4 _ _ _ _).trans ((add_le_add_three hDistLe han ((dist_comm _ _).trans_le (pass s))).trans ?_)
  linarith [mul_le_mul_of_nonneg_right hSixLeSeven (Real.sqrt_nonneg (dyadicScale η))]

end AuxiliaryTheory.PrimeCoordinates.ProjectiveLifts
