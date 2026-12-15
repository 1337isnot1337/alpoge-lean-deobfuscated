/- Reading edition
Computes logarithmic window moments, bounds the triangular energy profile and its
integrated residual, and derives projective weight decompositions and an integral formula
for squared norms.
-/

module

public import P.PrimeCoordinates.W.WeightedFamilyTransportAndLineNorms
import P.PrimeCoordinates.F.FibreInterpolationForAdmissibleWeights

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
set_option linter.unusedSectionVars false
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace

def lo (η l : ℝ) : ℝ := l * (1 - η / 4)
def upperWindow (η l : ℝ) : ℝ := l * (1 + η / 2)
def dyadicScale (η : ℝ) : ℝ := Real.log ((1 + η / 2) / (1 - η / 4))
def joinShiftedUnit (η l : ℝ) : Set ℝ := Set.Ioo (lo η l) (upperWindow η l)
def doubleLowerThreshold (η l : ℝ) : ℝ≥0 := (l * (2 - η / 2)).toNNReal
def upperThreshold (η l : ℝ) : ℝ≥0 := (upperWindow η l).toNNReal
def energy (η l : ℝ) (μ : ℝ) : ℝ≥0 := (min (upperWindow η l - μ) (2 * μ - 2 * lo η l)).toNNReal
def windowIndicator (η l : ℝ) : ℝ → ℝ≥0 := (joinShiftedUnit η l).indicator 1
structure Orthogonal2 (p : ℕ) (η l : ℝ) : Prop where
  hScaledBound8 : 7 ≤ p
  hEtaNonneg3 : 0 < η
  eta_lt_quarter : η < 1 / 4
  routing_lower_bound : 2 ≤ l
  lp : 2 * l ≤ p

variable {p : ℕ} [Fact p.Prime]
private theorem Orthogonal2.lower_scale_ge_fifteen_sixteenths {η l : ℝ} (h : Orthogonal2 p η l) : 15 / 16 * l ≤ lo η l := by
  rw [lo]; nlinarith [h.eta_lt_quarter, h.routing_lower_bound]
private theorem Orthogonal2.lower_scale_lt_upper_scale {η l : ℝ} (h : Orthogonal2 p η l) : lo η l < upperWindow η l := by
  rw [lo, upperWindow]; nlinarith [h.hEtaNonneg3, h.routing_lower_bound]
private theorem Orthogonal2.upper_scale_le_nine_eighths {η l : ℝ} (h : Orthogonal2 p η l) : upperWindow η l ≤ 9 / 8 * l := by
  rw [upperWindow]; nlinarith [h.eta_lt_quarter, h.routing_lower_bound]
theorem Orthogonal2.window_subset_Ico {η l : ℝ} (h : Orthogonal2 p η l) : joinShiftedUnit η l ⊆ Set.Ico 1 (p : ℝ) := fun _ hμ =>
  ⟨by linarith [hμ.1, h.lower_scale_ge_fifteen_sixteenths, h.routing_lower_bound], by linarith [hμ.2, h.upper_scale_le_nine_eighths, h.routing_lower_bound, h.lp]⟩
theorem window_indicator_admissible (η l : ℝ) : isAdmissibleWeight p (windowIndicator η l) := (isAdmissibleWeight.const 1).indicator3 measurableSet_Ioo
theorem energy_admissible (η l : ℝ) : isAdmissibleWeight p (energy η l) := by
  refine ⟨by unfold energy; fun_prop, (upperWindow η l).toNNReal, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact Real.toNNReal_mono ((min_le_left _ _).trans (by linarith [hμ.1]))
private theorem Orthogonal2.window_integral_eq_interval {η l : ℝ} (h : Orthogonal2 p η l) (f : ℝ → ℝ) :
    ∫ μ in joinShiftedUnit η l, f μ ∂logMeasure p = ∫ μ in lo η l..upperWindow η l, μ⁻¹ * f μ := by
  have hMeasWindow : MeasurableSet (joinShiftedUnit η l) := measurableSet_Ioo
  rw [logMeasure, setIntegral_withDensity_eq_setIntegral_toReal_smul (by fun_prop) (by simp) _ hMeasWindow,
    Measure.restrict_restrict hMeasWindow, Set.inter_eq_left.2 h.window_subset_Ico, intervalIntegral.integral_of_le h.lower_scale_lt_upper_scale.le,
    integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun hMeasWindow fun μ hμ => ?_
  rw [ENNReal.toReal_ofReal (inv_nonneg.2 (zero_le_one.trans (h.window_subset_Ico hμ).1)), smul_eq_mul]
private theorem Orthogonal2.integral_pow_mul_window_indicator {η l : ℝ} (h : Orthogonal2 p η l) (n : ℕ) :
    ∫ μ, μ ^ (n + 1) * (windowIndicator η l μ : ℝ) ∂logMeasure p = (upperWindow η l ^ (n + 1) - lo η l ^ (n + 1)) / (n + 1) := by
  have ind : (fun μ => μ ^ (n + 1) * (windowIndicator η l μ : ℝ)) = (joinShiftedUnit η l).indicator fun μ => μ ^ (n + 1) := by
    funext μ
    by_cases hμ : μ ∈ joinShiftedUnit η l <;> simp [windowIndicator, hμ]
  rw [ind, integral_indicator (s := joinShiftedUnit η l) measurableSet_Ioo, h.window_integral_eq_interval, ← integral_pow]
  refine intervalIntegral.integral_congr fun μ hμ => ?_
  rw [Set.uIcc_of_le h.lower_scale_lt_upper_scale.le] at hμ
  have : μ ≠ 0 := by linarith [hμ.1, h.lower_scale_ge_fifteen_sixteenths, h.routing_lower_bound]
  rw [pow_succ', inv_mul_cancel_left₀ this]
theorem Orthogonal2.window_indicator_moments {η l : ℝ} (h : Orthogonal2 p η l) : ∫ μ, (windowIndicator η l μ : ℝ) ∂logMeasure p = dyadicScale η ∧
    ∫ μ, μ * (windowIndicator η l μ : ℝ) ∂logMeasure p = upperWindow η l - lo η l ∧
    ∫ μ, μ ^ 2 * (windowIndicator η l μ : ℝ) ∂logMeasure p = (upperWindow η l ^ 2 - lo η l ^ 2) / 2 := by
  refine ⟨?_, by simpa using h.integral_pow_mul_window_indicator 0, by simpa [one_add_one_eq_two] using h.integral_pow_mul_window_indicator 1⟩
  have ind : (fun μ => (windowIndicator η l μ : ℝ)) = (joinShiftedUnit η l).indicator fun _ => 1 := by
    funext μ
    by_cases hμ : μ ∈ joinShiftedUnit η l <;> simp [windowIndicator, hμ]
  have pos : 0 < lo η l := by linarith [h.lower_scale_ge_fifteen_sixteenths, h.routing_lower_bound]
  rw [ind, integral_indicator (s := joinShiftedUnit η l) measurableSet_Ioo, h.window_integral_eq_interval]
  simp only [mul_one]
  rw [integral_inv_of_pos pos (pos.trans h.lower_scale_lt_upper_scale), upperWindow, lo, mul_div_mul_left _ _ (by linarith [h.routing_lower_bound]), dyadicScale]
theorem Orthogonal2.energy_bound_and_pos_iff {η l : ℝ} (h : Orthogonal2 p η l) (μ : ℝ) :
    (energy η l μ : ℝ) ≤ η * l / 2 ∧ (0 < energy η l μ ↔ μ ∈ joinShiftedUnit η l) := by
  constructor
  · have h₁ := min_le_left (upperWindow η l - μ) (2 * μ - 2 * lo η l)
    have h₂ := min_le_right (upperWindow η l - μ) (2 * μ - 2 * lo η l)
    rw [energy, Real.coe_toNNReal']
    refine max_le ?_ (by nlinarith [h.hEtaNonneg3, h.routing_lower_bound])
    simp only [upperWindow, lo] at h₁ h₂ ⊢
    linarith
  · rw [energy, Real.toNNReal_pos, lt_min_iff]
    exact ⟨fun e => ⟨by linarith [e.2], by linarith [e.1]⟩, fun e => ⟨by linarith [e.2], by linarith [e.1]⟩⟩
theorem Orthogonal2.variance_le_two {η l : ℝ} (h : Orthogonal2 p η l) : η / 2 ≤ dyadicScale η ∧ dyadicScale η ≤ η ∧ Real.exp (dyadicScale η) ≤ 1 + η := by
  have h₀ := h.hEtaNonneg3
  have h₁ : 0 < 1 - η / 4 := by linarith [h.eta_lt_quarter]
  have pos : 0 < (1 + η / 2) / (1 - η / 4) := by positivity
  have le : (1 + η / 2) / (1 - η / 4) ≤ 1 + η := by rw [div_le_iff₀ h₁]; nlinarith [h.eta_lt_quarter]
  refine ⟨le_trans ?_ (Real.one_sub_inv_le_log_of_pos pos), (Real.log_le_sub_one_of_pos pos).trans (by linarith),
    by rwa [dyadicScale, Real.exp_log pos]⟩
  rw [inv_div, le_sub_comm, div_le_iff₀ (by positivity)]
  nlinarith [h.eta_lt_quarter]
private theorem positive_part_sq_le_exp {l x : ℝ} (hl : 0 < l) : (max (l - x) 0) ^ 2 ≤ l ^ 2 * Real.exp (-2 * x / l) := by
  have h₁ : l - x ≤ l * Real.exp (-x / l) := by
    have := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-x / l)) hl.le
    rwa [mul_add, mul_div_cancel₀ _ hl.ne', mul_one, neg_add_eq_sub] at this
  rw [show -2 * x / l = (2 : ℕ) * (-x / l) by push_cast; ring, Real.exp_nat_mul, ← mul_pow]
  exact pow_le_pow_left₀ (le_max_right _ _) (max_le h₁ (by positivity)) 2
theorem Orthogonal2.integral_energy_residual_sq_le {η l : ℝ} (h : Orthogonal2 p η l) {ρ : ℝ} (hρ : 1 ≤ ρ) :
    ∫ μ in joinShiftedUnit η l, (max (l - ρ * energy η l μ) 0) ^ 2 ∂logMeasure p ≤ l ^ 2 / ρ := by
  have hl : 0 < l := by linarith [h.routing_lower_bound]
  have hlo : 0 < lo η l := by linarith [h.lower_scale_ge_fifteen_sixteenths]
  have hRhoPos : 0 < ρ := zero_lt_one.trans_le hρ
  let E₁ : ℝ → ℝ := fun μ => Real.exp (-2 * (ρ * (upperWindow η l - μ)) / l)
  let E₂ : ℝ → ℝ := fun μ => Real.exp (-2 * (ρ * (2 * μ - 2 * lo η l)) / l)
  have deriv : ∀ μ, HasDerivAt (fun μ => l / (2 * ρ) * E₁ μ - l / (4 * ρ) * E₂ μ) (E₁ μ + E₂ μ) μ := fun μ => by
    have d₁ := (((((hasDerivAt_id μ).const_sub (upperWindow η l)).const_mul ρ).const_mul (-2)).div_const l).exp
    have d₂ := ((((((hasDerivAt_id μ).const_mul 2).sub_const (2 * lo η l)).const_mul ρ).const_mul (-2)).div_const
      l).exp
    refine ((d₁.const_mul (l / (2 * ρ))).sub (d₂.const_mul (l / (4 * ρ)))).congr_deriv ?_
    simp only [E₁, E₂, id]
    field_simp
    ring
  have cont : Continuous fun μ => E₁ μ + E₂ μ := by fun_prop
  have bound : ∀ μ ∈ Set.Icc (lo η l) (upperWindow η l),
      μ⁻¹ * (max (l - ρ * energy η l μ) 0) ^ 2 ≤ (lo η l)⁻¹ * l ^ 2 * (E₁ μ + E₂ μ) := fun μ hμ => by
    rw [mul_assoc]
    refine mul_le_mul (inv_anti₀ hlo hμ.1) ((positive_part_sq_le_exp hl).trans ?_) (sq_nonneg _) (by positivity)
    rw [energy, Real.coe_toNNReal _ (le_min (by linarith [hμ.2]) (by linarith [hμ.1]))]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg l)
    rcases min_choice (upperWindow η l - μ) (2 * μ - 2 * lo η l) with e | e <;> rw [e]
    exacts [le_add_of_nonneg_right (Real.exp_pos _).le, le_add_of_nonneg_left (Real.exp_pos _).le]
  have int : IntervalIntegrable (fun μ => μ⁻¹ * (max (l - ρ * energy η l μ) 0) ^ 2) volume (lo η l) (upperWindow η l) := by
    refine (ContinuousOn.mul (continuousOn_inv₀.mono fun μ hμ => ?_) (by unfold energy; fun_prop)).intervalIntegrable
    rw [Set.uIcc_of_le h.lower_scale_lt_upper_scale.le] at hμ
    exact (hlo.trans_le hμ.1).ne'
  rw [h.window_integral_eq_interval]
  refine (intervalIntegral.integral_mono_on h.lower_scale_lt_upper_scale.le int
    ((cont.const_mul _).intervalIntegrable _ _) bound).trans ?_
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun μ _ => deriv μ)
    (cont.intervalIntegrable _ _)]
  have e₁ : E₁ (upperWindow η l) = 1 := by simp [E₁]
  have e₂ : E₂ (lo η l) = 1 := by simp [E₂]
  have p₁ : 0 ≤ l / (2 * ρ) * E₁ (lo η l) := by positivity
  have p₂ : 0 ≤ l / (4 * ρ) * E₂ (upperWindow η l) := by positivity
  calc _ ≤ (lo η l)⁻¹ * l ^ 2 * (l / (2 * ρ) + l / (4 * ρ)) := by
        rw [e₁, e₂]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = l ^ 2 / ρ * (3 / 4 * l / lo η l) := by field_simp; ring
    _ ≤ l ^ 2 / ρ := mul_le_of_le_one_right (by positivity) ((div_le_one hlo).2 (by linarith [h.lower_scale_ge_fifteen_sixteenths]))

namespace TransportedFamily
variable {M : FiniteRankModel.{0} (PrimeFieldClosure p)} (B : TransportedFamily p M) {d d' : CoordSpace p} (hd : LinearIndependent (ZMod p) ![d, d'])
  {γ : ℝ → ℝ≥0} (hγ : isAdmissibleWeight p γ)
include hd hγ
theorem projective_box_split_orthogonal (N : Finset (OnePoint (ZMod p))) (y : OnePoint (ZMod p) → M.F) (hy : ∀ v ∈ N, B.isCancelledAll (y v)) (s) :
    fibreInterp p N (fun v => B.F γ (pencilLine p d d' v) ⊞₂ y v) s = fibreInterp p N (fun v => B.F γ (pencilLine p d d' v)) s ⊞₂ fibreInterp p N y s ∧
    pairing2 (fibreInterp p N (fun v => B.F γ (pencilLine p d d' v)) s) (fibreInterp p N y s) = 0 := by
  obtain ⟨B', -, hSubsetB, e⟩ := WeightedProjectiveInterpolation.exists_renaming_transport B hd
  have hy' := fun v hv => hSubsetB _ (hy v hv)
  simp only [e γ hγ]
  rw [WeightedProjectiveInterpolation.fibreInterp_eq_interpField B' N s hγ, inner_comm]
  exact ⟨WeightedProjectiveInterpolation.interpolationFormula_of_admissible B' N s hy' hγ, (WeightedProjectiveInterpolation.admissibleScale_weightTarget N s hγ).gram_field_eq_zero_of_cancelled B' (B'.isFibreClosedCone_cancelled.fib N y s hy')⟩
theorem projective_add_disjoint_weights {γ' : ℝ → ℝ≥0} (hγ' : isAdmissibleWeight p γ') (h0 : ∀ μ, γ μ * γ' μ = 0) (N : Finset (OnePoint (ZMod p))) (s) :
    fibreInterp p N (fun v => B.F (γ + γ') (pencilLine p d d' v)) s =
      fibreInterp p N (fun v => B.F γ (pencilLine p d d' v)) s ⊞₂ fibreInterp p N (fun v => B.F γ' (pencilLine p d d' v)) s := by
  obtain ⟨B', -, -, e⟩ := WeightedProjectiveInterpolation.exists_renaming_transport B hd
  simp only [e γ hγ, e γ' hγ', e _ (hγ.add hγ')]
  rw [WeightedProjectiveInterpolation.fibreInterp_eq_interpField B' N s hγ, WeightedProjectiveInterpolation.fibreInterp_eq_interpField B' N s hγ', WeightedProjectiveInterpolation.fibreInterp_eq_interpField B' N s (hγ.add hγ'), WeightedProjectiveInterpolation.interpField_add_of_disjoint B' N s hγ hγ' h0]
theorem projective_two_direction_formula (N : Finset (OnePoint (ZMod p)))
    (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ = 0 ∨ 2 * μ ≤ N.card * (γ μ : ℝ) ∧ (γ μ : ℝ) ≤ μ) {s t} (hst : s ≠ t) :
    fibreInterp p N (fun v => B.F γ (pencilLine p d d' v)) s =
      B.F (fun μ => N.card * γ μ - μ.toNNReal) (pencilLine p d d' s) ⊞₂
        B.F ({μ | γ μ ≠ 0}.indicator Real.toNNReal) (pencilLine p d d' t) := by
  obtain ⟨B', -, -, e⟩ := WeightedProjectiveInterpolation.exists_renaming_transport B hd
  have admissibleScale_weightTarget := WeightedProjectiveInterpolation.admissibleScale_weightTarget N s hγ
  have r := fun μ (hμ : μ ∈ Set.Ico (1 : ℝ) p) => WeightedProjectiveInterpolation.hom_coeffs_of_large_weight N s hμ.1 (h μ hμ)
  have h₁ : isAdmissibleWeight p fun μ => N.card * γ μ - μ.toNNReal := (hγ.smul N.card).sub2 measurable_real_toNNReal
  have h₂ : isAdmissibleWeight p ({μ | γ μ ≠ 0}.indicator Real.toNNReal) :=
    isAdmissibleWeight.id2.indicator3 (hγ.1 (measurableSet_singleton 0).compl)
  simp only [e γ hγ]
  rw [e _ h₁, e _ h₂, WeightedProjectiveInterpolation.fibreInterp_eq_interpField B' N s hγ, WeightedProjectiveInterpolation.ratIndicator, admissibleScale_weightTarget.field_eq_of_two_point_support B' hst fun u hu _ μ hμ => (r μ hμ).2.1 u hu]
  congr 1
  · exact WeightedProjectiveInterpolation.F_congr_ae B' (admissibleScale_weightTarget.base.add (admissibleScale_weightTarget.importedHeightGapProof s)) h₁ (projectiveVector_ne_zero s) fun μ hμ => (r μ hμ).2.2
  · exact WeightedProjectiveInterpolation.F_congr_ae B' (admissibleScale_weightTarget.base.add (admissibleScale_weightTarget.importedHeightGapProof t)) h₂ (projectiveVector_ne_zero t) fun μ hμ => by
      rw [Pi.add_apply, (r μ hμ).1, (r μ hμ).2.1 t hst.symm, add_zero]
end TransportedFamily
theorem exists_projective_norm_integrand (N : Finset (OnePoint (ZMod p))) : ∃ Q : ℝ → ℝ≥0 → ℝ, (∀ μ, Q μ 0 = 0) ∧
    (∀ γ, isAdmissibleWeight p γ → ∀ m : Measure ℝ, IsFiniteMeasure m → m (Set.Ico 1 (p : ℝ))ᶜ = 0 →
      Integrable (fun μ => Q μ (γ μ)) m) ∧
    ∀ (M : FiniteRankModel.{0} (PrimeFieldClosure p)) (B : TransportedFamily p M) (d d' : CoordSpace p), LinearIndependent (ZMod p) ![d, d'] →
      ∀ γ, isAdmissibleWeight p γ → ∀ s, norm2 (fibreInterp p N (fun v => B.F γ (pencilLine p d d' v)) s) ^ 2 = ∫ μ, Q μ (γ μ) ∂B.m := by
  refine ⟨fun μ τ => WeightedProjectiveInterpolation.fieldEnergy (WeightedProjectiveInterpolation.hom (WeightedProjectiveInterpolation.base_proof N) (fun _ => τ) μ)
    fun t => WeightedProjectiveInterpolation.hom (WeightedProjectiveInterpolation.importedHeightGapProof N OnePoint.infty t) (fun _ => τ) μ, fun μ => ?_,
    fun γ hγ m _ hm => (WeightedProjectiveInterpolation.admissibleScale_weightTarget N _ hγ).integrable_fieldEnergy hm, fun M B d d' hd γ hγ s => ?_⟩
  · simp [WeightedProjectiveInterpolation.fieldEnergy, (WeightedProjectiveInterpolation.baseCoeff_lipschitz N).hom_eq_zero, (WeightedProjectiveInterpolation.pointCoeff_lipschitz N _ _).hom_eq_zero]
  · obtain ⟨B', hm, -, e⟩ := WeightedProjectiveInterpolation.exists_renaming_transport B hd
    simp only [e γ hγ]
    rw [WeightedProjectiveInterpolation.norm_fibreInterp_independent N s OnePoint.infty, WeightedProjectiveInterpolation.fibreInterp_eq_interpField B' N _ hγ, WeightedProjectiveInterpolation.ratIndicator, (WeightedProjectiveInterpolation.admissibleScale_weightTarget N _ hγ).norm_field_sq_eq_integral, hm]
    rfl
private theorem Orthogonal2.three_point_weight_identities {η l : ℝ} (h : Orthogonal2 p η l) {μ : ℝ} (hμ : μ ∈ Set.Ico (1 : ℝ) p) {x hSixth g₂ : ℝ≥0}
    (hx : x = WeightedProjectiveInterpolation.hom (WeightedProjectiveInterpolation.base_proof (zeroTwoThreePoints p)) (fun _ => l.toNNReal) μ)
    (h₆ : hSixth = WeightedProjectiveInterpolation.hom (WeightedProjectiveInterpolation.importedHeightGapProof (zeroTwoThreePoints p) (6 : ZMod p) (6 : ZMod p)) (fun _ => l.toNNReal) μ)
    (h₂ : g₂ = WeightedProjectiveInterpolation.hom (WeightedProjectiveInterpolation.importedHeightGapProof (zeroTwoThreePoints p) (6 : ZMod p) (2 : ZMod p)) (fun _ => l.toNNReal) μ) :
    x + g₂ ≤ doubleLowerThreshold η l ∧ x + hSixth - doubleLowerThreshold η l = energy η l μ ∧ (x + hSixth + (x + g₂) : ℝ) = 3 * l := by
  have hl : 0 < l := by linarith [h.routing_lower_bound]
  have pos : 0 < μ := zero_lt_one.trans_le hμ.1
  set ω : ℝ≥0 := l.toNNReal / μ.toNNReal
  have hω : μ * ω = l := by rw [WeightedProjectiveInterpolation.coe_div_toNNReal pos.le, Real.coe_toNNReal l hl.le]; field_simp
  have hθ : (doubleLowerThreshold η l : ℝ) = 3 * l - upperWindow η l := by
    rw [doubleLowerThreshold, Real.coe_toNNReal _ (by nlinarith [h.eta_lt_quarter]), upperWindow]; ring
  have hThetaEq : (doubleLowerThreshold η l : ℝ) = 2 * lo η l := by rw [hθ, upperWindow, lo]; ring
  have ex : (x : ℝ) = (3 * l - μ * uniformLimitDensity (zeroTwoThreePoints p) ω) / 2 := by
    rw [hx, WeightedProjectiveInterpolation.coe_hom_of_nonneg pos.le, WeightedProjectiveInterpolation.coe_baseCoeff, WeightedProjectiveInterpolation.card_zeroTwoThree h.hScaledBound8]
    change μ * (((3 : ℕ) * ω - uniformLimitDensity (zeroTwoThreePoints p) ω) / 2) = _
    push_cast
    linarith
  have eg : (hSixth + g₂ : ℝ) = μ * uniformLimitDensity (zeroTwoThreePoints p) ω := by
    rw [h₆, h₂, WeightedProjectiveInterpolation.coe_hom_of_nonneg pos.le, WeightedProjectiveInterpolation.coe_hom_of_nonneg pos.le, ← mul_add, ← NNReal.coe_add, (WeightedProjectiveInterpolation.triple_six_coeffs_supported_six_two h.hScaledBound8 ω).1]
  have hlo := h.lower_scale_ge_fifteen_sixteenths
  have hhi := h.upper_scale_le_nine_eighths
  have nn : 0 ≤ μ * uniformLimitDensity (zeroTwoThreePoints p) ω := by positivity
  rw [← NNReal.coe_le_coe, ← NNReal.coe_inj, energy, Real.coe_toNNReal', NNReal.coe_sub_def, NNReal.coe_add,
    NNReal.coe_add]
  refine and_assoc.1 ⟨?_, by linarith⟩
  by_cases joinShiftedUnit : 2 < 3 * (ω : ℝ) ∧ 3 * (ω : ℝ) < 4
  · have w := WeightedProjectiveInterpolation.parameter_bounds h.hScaledBound8 joinShiftedUnit.1 joinShiftedUnit.2 (6 : ZMod p)
    have e₂ : (g₂ : ℝ) = 0 := by
      simp [h₂, WeightedProjectiveInterpolation.hom, ω, (WeightedProjectiveInterpolation.pointCoeff_eq_of_target _ _ _ fun _ => w.2).2 _ (WeightedProjectiveInterpolation.projective_six_ne_two h.hScaledBound8).symm]
    have gp : μ * uniformLimitDensity (zeroTwoThreePoints p) ω = min (3 * l - 2 * μ) (4 * μ - 3 * l) := by
      rw [w.1, mul_min_of_nonneg _ _ pos.le, ← hω]
      congr 1 <;> ring
    refine ⟨by linarith, congrArg (max · 0) ?_⟩
    rcases le_total (3 * l - 2 * μ) (4 * μ - 3 * l) with c | c
    · rw [min_eq_left c] at gp
      rw [min_eq_left (by linarith)]
      linarith
    · rw [min_eq_right c] at gp
      rw [min_eq_right (by linarith)]
      linarith
  · have w := WeightedProjectiveInterpolation.triple_density_bound_outside_middle h.hScaledBound8 (ω := ω) (by nlinarith [hμ.2, h.routing_lower_bound, ω.coe_nonneg])
      (by nlinarith [hμ.1, h.lp, ω.coe_nonneg]) joinShiftedUnit
    have gp : 5 * (μ * uniformLimitDensity (zeroTwoThreePoints p) ω) ≤ 3 * l := by nlinarith
    refine ⟨by linarith [hSixth.coe_nonneg], ?_⟩
    rw [max_eq_right (by linarith [g₂.coe_nonneg]), max_eq_right]
    rcases not_and_or.1 joinShiftedUnit with c | c
    · exact (min_le_left _ _).trans (by nlinarith [not_lt.1 c])
    · exact (min_le_right _ _).trans (by nlinarith [not_lt.1 c])
theorem exists_three_point_weight_split {η l : ℝ} (h : Orthogonal2 p η l) : ∃ leftWeight2 rightWeight3 : ℝ → ℝ≥0, isAdmissibleWeight p leftWeight2 ∧ isAdmissibleWeight p rightWeight3 ∧
    (∀ μ ∈ Set.Ico (1 : ℝ) p, rightWeight3 μ ≤ doubleLowerThreshold η l ∧ leftWeight2 μ - doubleLowerThreshold η l = energy η l μ ∧ (leftWeight2 μ + rightWeight3 μ : ℝ) = 3 * l) ∧
    ∀ (M : FiniteRankModel.{0} (PrimeFieldClosure p)) (B : TransportedFamily p M) (d d' : CoordSpace p), LinearIndependent (ZMod p) ![d, d'] →
      ∀ S : Set ℝ, MeasurableSet S →
        fibreInterp p (zeroTwoThreePoints p) (fun v => B.F (S.indicator fun _ => l.toNNReal) (pencilLine p d d' v)) (6 : ZMod p) =
          B.F (S.indicator leftWeight2) (pencilLine p d d' (6 : ZMod p)) ⊞₂ B.F (S.indicator rightWeight3) (pencilLine p d d' (2 : ZMod p)) := by
  have hc : isAdmissibleWeight p fun _ => l.toNNReal := .const _
  have admissibleScale_weightTarget := WeightedProjectiveInterpolation.admissibleScale_weightTarget (zeroTwoThreePoints p) (6 : ZMod p) hc
  have hp := admissibleScale_weightTarget.base.add (admissibleScale_weightTarget.importedHeightGapProof (6 : ZMod p))
  have hm := admissibleScale_weightTarget.base.add (admissibleScale_weightTarget.importedHeightGapProof (2 : ZMod p))
  refine ⟨_, _, hp, hm, fun μ hμ => h.three_point_weight_identities hμ rfl rfl rfl, fun M B d d' hd S hS => ?_⟩
  obtain ⟨B', -, -, e⟩ := WeightedProjectiveInterpolation.exists_renaming_transport B hd
  simp only [e _ (hc.indicator3 hS)]
  rw [e _ (hp.indicator3 hS), e _ (hm.indicator3 hS), WeightedProjectiveInterpolation.fibreInterp_eq_interpField B' _ _ (hc.indicator3 hS), WeightedProjectiveInterpolation.ratIndicator,
    (WeightedProjectiveInterpolation.admissibleScale_weightTarget _ _ (hc.indicator3 hS)).field_eq_of_two_point_support B' (WeightedProjectiveInterpolation.projective_six_ne_two h.hScaledBound8)
      fun u h₆ h₂ μ _ => by simp [WeightedProjectiveInterpolation.hom, (WeightedProjectiveInterpolation.triple_six_coeffs_supported_six_two h.hScaledBound8 _).2 u h₆ h₂]]
  simp only [(WeightedProjectiveInterpolation.baseCoeff_lipschitz _).hom_indicator, (WeightedProjectiveInterpolation.pointCoeff_lipschitz _ _ _).hom_indicator, ← Set.indicator_add']

end AuxiliaryTheory.PrimeCoordinates
