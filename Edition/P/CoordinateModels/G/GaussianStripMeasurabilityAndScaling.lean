/- Reading edition
Establishes measurability of admissible, exceptional and strip regions of Gaussian pair
configurations, computes volumes of strip slices, and constructs scaled parameters where
the Gaussian law is nearly flat on strips.
-/

module

public import P.CoordinateModels.W.WeightedSimplexVolumeCounting
import P.CoordinateModels.P.PlanarGaussianDensityEstimates

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate
open FiniteRankModel SubmoduleModel

variable {B : Type} [Fintype B]

instance (j : B → ℕ) (κ : ℝ) : IsProbabilityMeasure (coordinateFamily j κ) := by unfold coordinateFamily; infer_instance
theorem measurable_weightedSum (s t : B → ℝ≥0) : Measurable (ratio_scalar_descends s t) := by
  unfold ratio_scalar_descends; fun_prop
theorem measurable_coordSum : Measurable (lowerUnit : logT B → B → ℝ) := by
  unfold lowerUnit; fun_prop
namespace AuxiliaryEstimateParameters
variable (P : AuxiliaryEstimateParameters)
theorem measurableSet_lower_region : MeasurableSet (P.admissibleRegion : Set (logT B)) := by
  unfold admissibleRegion lowerUnit; measurability
theorem measurableSet_boundary_region : MeasurableSet (P.exceptionalRegion : Set (logT B)) := by
  unfold exceptionalRegion lowerUnit
  exact P.measurableSet_lower_region.inter
    (.union (by measurability) (measurableSet_le measurable_const (by fun_prop)))
theorem measurableSet_sum_strip : MeasurableSet (P.sumStrip : Set (logT B)) := by
  unfold sumStrip lowerUnit; measurability
theorem measurableSet_truncated_strip : MeasurableSet (P.boundedStrip : Set (logT B)) := by
  unfold boundedStrip sumStrip lowerUnit; measurability
theorem measurable_y : Measurable (P.y : logT B → B → ℝ) := by
  unfold y; fun_prop
theorem measurableSet_second_slice {G : Set (B → ℝ)} (h : MeasurableSet G) : MeasurableSet (P.secondCoordSlice G) :=
  P.measurableSet_sum_strip.inter (h.preimage (f := fun ω : logT B => fun β => (ω β).2) (by fun_prop))
theorem measurableSet_y_slice {G : Set (B → ℝ)} (h : MeasurableSet G) : MeasurableSet (P.reflectedCoordSlice G) :=
  P.measurableSet_sum_strip.inter (h.preimage P.measurable_y)

private theorem volume_strip_inter_preimage (hΔ : 0 ≤ P.Δ) {g : ℝ × ℝ → ℝ}
    (hg : MeasurePreserving (fun u : ℝ × ℝ => (u.1 + u.2, g u)) volume volume)
    {G : Set (B → ℝ)} (h : MeasurableSet G) :
    volume (P.sumStrip ∩ {ω : logT B | (fun β => g (ω β)) ∈ G}) =
      ENNReal.ofReal (P.Δ ^ Fintype.card B) * volume G := by
  have hF := (volume_measurePreserving_arrowProdEquivProdArrow ℝ ℝ B).comp
    (measurePreserving_pi _ _ fun _ : B => hg)
  refine Eq.trans ?_ ((hF.measure_preimage (((MeasurableSet.univ_pi fun _ : B =>
    measurableSet_Ico (a := P.A) (b := P.A + P.Δ)).prod h).nullMeasurableSet)).trans ?_)
  · congr 1
    ext ω
    exact ⟨fun h => ⟨fun i _ => h.1 i, h.2⟩, fun h => ⟨fun i => h.1 i trivial, h.2⟩⟩
  · rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_pi_Ico]
    simp [ENNReal.ofReal_pow hΔ]

theorem volume_second_slice (hΔ : 0 ≤ P.Δ) {G : Set (B → ℝ)} (h : MeasurableSet G) :
    volume (P.secondCoordSlice G) = ENNReal.ofReal (P.Δ ^ Fintype.card B) * volume G :=
  P.volume_strip_inter_preimage hΔ (g := fun u => u.2) (measurePreserving_add_prod (volume : Measure ℝ) volume) h
theorem volume_y_slice (hΔ : 0 ≤ P.Δ) {G : Set (B → ℝ)} (h : MeasurableSet G) :
    volume (P.reflectedCoordSlice G) = ENNReal.ofReal (P.Δ ^ Fintype.card B) * volume G :=
  P.volume_strip_inter_preimage hΔ (g := fun u => P.A + P.Δ - u.1) (((MeasurePreserving.id volume).prod
    (Measure.measurePreserving_sub_left volume _)).comp (Measure.measurePreserving_swap.comp
    (measurePreserving_prod_add (volume : Measure ℝ) volume))) h

private theorem flat (j : B → ℕ) {κ : ℝ} (hκ : 0 < κ) (hε : 0 < P.ε)
    (hε' : 100 * (Fintype.card B + 1) * P.ε ≤ 1) (hA : 0 ≤ P.A) (hΔ : 0 ≤ P.Δ)
    (hAN : P.A * P.N = P.ε * κ) (hN : P.N ^ 2 ≤ P.ε ^ 2 * κ)
    (hr : P.r = (GaussianDensities.productWeight j κ fun _ => (P.A, 0)) * P.Δ ^ Fintype.card B)
    {G : Set (B → ℝ)} (hG : ∀ x ∈ G, ∀ β, 0 ≤ x β ∧ x β ≤ 4 * P.N) {S : Set (logT B)}
    (hS : MeasurableSet S)
    (hvol : volume S = ENNReal.ofReal (P.Δ ^ Fintype.card B) * volume G)
    (hMeasurable2 : ∀ ω ∈ S, ∀ β, |(ω β).1 - P.A| ≤ 4 * P.N ∧ |(ω β).2| ≤ 4 * P.N) :
    |(coordinateFamily j κ).real S - P.r * volume.real G| ≤
      10 * Fintype.card B * P.ε * (P.r * volume.real G) := by
  have hsub : G ⊆ Set.univ.pi fun _ => Set.Icc (0 : ℝ) (4 * P.N) := fun x hx =>
    Set.mem_univ_pi.2 fun β => hG x hx β
  have hfin : volume S ≠ ⊤ := by
    rw [hvol]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ((measure_mono hsub).trans_lt
      (isCompact_univ_pi fun _ => isCompact_Icc).measure_lt_top).ne
  have hVolumeScale : volume.real S = P.Δ ^ Fintype.card B * volume.real G := by
    simp only [measureReal_def, hvol, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hΔ _)]
  have := GaussianDensities.measure_real_near_const_density j hκ hS hfin fun ω hω =>
    GaussianDensities.product_density_near_bound j hκ hε hε' hA hAN hN (hMeasurable2 ω hω)
  simpa only [hVolumeScale, hr, mul_assoc] using this
end AuxiliaryEstimateParameters

private theorem exists_gaussian_tail_cutoff (b : ℕ) {n ε : ℝ} (hn : 0 < n) (hε : 0 < ε) :
    ∃ A : ℝ, 1 ≤ A ∧ 20 * n ≤ A ∧ Real.exp (-(A / (4 * n)) ^ 2) * 3 ^ b ≤ ε ^ 2 * ε ^ b := by
  have ht : Tendsto (fun A : ℝ => Real.exp (-(A / (4 * n)) ^ 2) * 3 ^ b) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp ((tendsto_pow_atTop two_ne_zero).comp
      (tendsto_id.atTop_div_const (by positivity : (0 : ℝ) < 4 * n)))).mul_const ((3 : ℝ) ^ b)
  exact ((eventually_ge_atTop 1).and ((eventually_ge_atTop (20 * n)).and
    (ht.eventually (eventually_le_nhds (by positivity))))).exists

private theorem exists_large_inverse_square_bound (m a : ℝ) {c : ℝ} (hc : 0 < c) : ∃ ρ : ℝ, 0 < ρ ∧ a ≤ ρ ∧ m / ρ ^ 2 ≤ c :=
  ((eventually_gt_atTop 0).and ((eventually_ge_atTop a).and
    ((tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)).eventually
      (eventually_le_nhds hc)))).exists

private theorem gaussian_density_scale_cancel (j : B → ℕ) (A d : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    (GaussianDensities.productWeight j (σ ^ 2) fun _ => (A * σ, 0)) * (d * σ) ^ Fintype.card B *
        σ ^ Fintype.card B =
      (GaussianDensities.productWeight j 1 fun _ => (A, 0)) * d ^ Fintype.card B := by
  simp only [GaussianDensities.productWeight, GaussianDensities.planar_gaussian_pdf_rescale _ hσ, Finset.prod_div_distrib,
    Finset.prod_const, Finset.card_univ]
  field_simp
  ring

theorem exists_scaled_parameters (j : B → ℕ) {ε : ℝ} (hε : 0 < ε) (hε' : 100 * (Fintype.card B + 1) * ε ≤ 1) :
    ∃ A ρ v₀ σ₀ : ℝ, 0 < A ∧ 0 < v₀ ∧ ∀ σ, σ₀ ≤ σ → ∃ P : AuxiliaryEstimateParameters, P.A = A * σ ∧ P.N = ε / A * σ ∧
      P.R = ρ * σ ∧
      P.ε = ε ∧ P.withinBounds j (σ ^ 2) ∧ v₀ ≤ P.r * volume.real (simplex B P.N) := by
  obtain ⟨n, hn, hjn⟩ : ∃ n : ℝ, 0 < n ∧ ∀ β, (j β : ℝ) + 1 ≤ n :=
    ⟨(Finset.univ.sup j : ℕ) + 1, by positivity, fun β => by
      exact_mod_cast Nat.add_le_add_right (Finset.le_sup (f := j) (Finset.mem_univ β)) 1⟩
  obtain ⟨A, hA1, hASpec, hARest⟩ := exists_gaussian_tail_cutoff (Fintype.card B) hn hε
  have hA : 0 < A := by linarith
  have hEpsLeOne : ε ≤ 1 := by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card B)) hε.le]
  set ν := ε / A
  have hNuPos : 0 < ν := by positivity
  have hNuLeEps : ν ≤ ε := div_le_self hε.le hA1
  have hANuEq : A * ν = ε := mul_div_cancel₀ ε hA.ne'
  have hd : ∀ κ : ℝ, 0 < κ → ∀ ω, 0 < GaussianDensities.productWeight j κ ω := fun κ hκ ω =>
    Finset.prod_pos fun β _ => GaussianDensities.planar_gaussian_pdf_pos _ hκ _
  set c := (GaussianDensities.productWeight j 1 fun _ => (A, 0)) * (ε * ν) ^ Fintype.card B
  have hc0 : 0 < c := mul_pos (hd 1 one_pos _) (by positivity)
  obtain ⟨ρ, hρ, hRhoBound, hRhoRest⟩ := exists_large_inverse_square_bound (∑ β, ((j β : ℝ) + 1)) (5 * ν)
    (by positivity : 0 < ε ^ 2 * (c * (ε * ν) ^ Fintype.card B))
  have hPowPos : 0 < (ν / Fintype.card B) ^ Fintype.card B := by
    rcases (Fintype.card B).eq_zero_or_pos with h | h
    · simp [h]
    · exact pow_pos (div_pos hNuPos (Nat.cast_pos.2 h)) _
  refine ⟨A, ρ, c * (ν / Fintype.card B) ^ Fintype.card B, max 3 (8 / (ε ^ 2 * ν)), hA,
    mul_pos hc0 hPowPos, fun σ hσ => ?_⟩
  have hThreeLe : 3 ≤ σ := le_of_max_le_left hσ
  have hDivLe4 := (div_le_iff₀ (by positivity : (0 : ℝ) < ε ^ 2 * ν)).1 (le_of_max_le_right hσ)
  have hSigmaPos : 0 < σ := by linarith
  have hκ : (0 : ℝ) < σ ^ 2 := by positivity
  have hn' := hn.ne'
  have hσ' := hSigmaPos.ne'
  obtain ⟨r, hr⟩ : ∃ r, r = (GaussianDensities.productWeight j (σ ^ 2) fun _ => (A * σ, 0)) *
      (ε * (ν * σ)) ^ Fintype.card B := ⟨_, rfl⟩
  have hrs : r * σ ^ Fintype.card B = c := by
    rw [hr, ← mul_assoc ε ν σ]; exact gaussian_density_scale_cancel j A (ε * ν) hSigmaPos
  have hr0 : 0 < r := by rw [hr]; exact mul_pos (hd _ hκ _) (by positivity)
  obtain ⟨P, hPA, hPN, hPDelta, hPR, hPε, hPProp, hPs⟩ : ∃ P : AuxiliaryEstimateParameters, P.A = A * σ ∧ P.N = ν * σ ∧
      P.Δ = ε * (ν * σ) ∧ P.R = ρ * σ ∧ P.ε = ε ∧ P.r = r ∧ P.s = A * σ / (2 * n) :=
    ⟨⟨_, _, _, _, _, _, _⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hPNPos : 0 < P.N := by rw [hPN]; positivity
  have hPDeltaNonneg : 0 ≤ P.Δ := by rw [hPDelta]; positivity
  have hPDeltaLeN : P.Δ ≤ P.N := by rw [hPDelta, hPN]; nlinarith [mul_pos hNuPos hSigmaPos]
  have hPAPos : 0 < P.A := by rw [hPA]; positivity
  have hAN : P.A * P.N = P.ε * σ ^ 2 := by rw [hPA, hPN, hPε]; linear_combination σ ^ 2 * hANuEq
  have hNN : P.N ^ 2 ≤ P.ε ^ 2 * σ ^ 2 := by rw [hPN, hPε, ← mul_pow]; gcongr
  have hPR2 : P.r = (GaussianDensities.productWeight j (σ ^ 2) fun _ => (P.A, 0)) * P.Δ ^ Fintype.card B := by
    rw [hPProp, hPA, hPDelta, hr]
  have hMeasurable2 : ∀ {G : Set (B → ℝ)}, (∀ x ∈ G, ∀ β, 0 ≤ x β ∧ x β ≤ 4 * P.N) →
      (∀ ω ∈ P.secondCoordSlice G, ∀ β, |(ω β).1 - P.A| ≤ 4 * P.N ∧ |(ω β).2| ≤ 4 * P.N) ∧
      ∀ ω ∈ P.reflectedCoordSlice G, ∀ β, |(ω β).1 - P.A| ≤ 4 * P.N ∧ |(ω β).2| ≤ 4 * P.N := by
    intro G hG
    refine ⟨fun ω hω β => ?_, fun ω hω β => ?_⟩
    all_goals
      have h1 := hω.1 β
      have h2 := hG _ hω.2 β
      simp only [lowerUnit, AuxiliaryEstimateParameters.y] at h1 h2
      exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
  refine ⟨P, hPA, hPN, hPR, hPε, ⟨hPε ▸ hε, hPε ▸ hε', by rw [hPDelta, hPε, hPN], ?_, hPAPos,
    ?_, hPProp ▸ hr0, fun G hG hGSpec20 => P.flat j hκ (hPε ▸ hε) (hPε ▸ hε') hPAPos.le hPDeltaNonneg hAN hNN hPR2 hGSpec20
      (P.measurableSet_second_slice hG) (P.volume_second_slice hPDeltaNonneg hG) (hMeasurable2 hGSpec20).1,
    fun G hG hGSpec20 => P.flat j hκ (hPε ▸ hε) (hPε ▸ hε') hPAPos.le hPDeltaNonneg hAN hNN hPR2 hGSpec20
      (P.measurableSet_y_slice hG) (P.volume_y_slice hPDeltaNonneg hG) (hMeasurable2 hGSpec20).2, ?_, by rw [hPs]; positivity,
    ?_, ?_⟩, ?_⟩
  · rw [hPε, hPDelta]; linarith [show ε * (ε * (ν * σ)) = σ * (ε ^ 2 * ν) by ring]
  · rw [hPN, hPR, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hRhoBound hSigmaPos.le
  · refine (GaussianDensities.measure_tail_second_coord_le j hκ (by rw [hPR]; positivity)).trans ?_
    rw [hPR, mul_pow, mul_div_mul_right _ _ (pow_ne_zero 2 hσ'), hPε, hPProp, hPDelta]
    convert hRhoRest using 2
    rw [← hrs]; ring
  · intro β
    rw [hPs, hPA, hPDelta, hPN]
    have hq : 5 * σ ≤ A * σ / (4 * n) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith only [hASpec, hSigmaPos]
    have h4 := div_le_div₀ (by positivity)
      (le_add_of_nonneg_right (a := A * σ) (by positivity : 0 ≤ ε * (ν * σ))) (by positivity)
      (hjn β)
    have : ν * σ ≤ σ := by nlinarith only [hNuLeEps, hEpsLeOne, hSigmaPos]
    linarith [show A * σ / (2 * n) = 2 * (A * σ / (4 * n)) by ring,
      show A * σ / n = 4 * (A * σ / (4 * n)) by ring]
  · rw [hPs, hPN, hPε, hPDelta, show -(A * σ / (2 * n)) ^ 2 / (4 * σ ^ 2) = -(A / (4 * n)) ^ 2 by
      field_simp; ring]
    have := mul_le_mul_of_nonneg_right hARest
      (pow_nonneg (by positivity : (0 : ℝ) ≤ ν * σ) (Fintype.card B))
    convert this using 1 <;> ring
  · rw [hPProp]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (simplex_volume_lower_bound hPNPos) hr0.le)
    rw [hPN, ← hrs]; ring

end AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate
