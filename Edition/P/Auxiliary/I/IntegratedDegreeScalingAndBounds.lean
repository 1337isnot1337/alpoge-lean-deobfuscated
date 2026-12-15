/- Reading edition
Expresses integrated degree through a centered integrand, proves scaling and distance
bounds, and gives integrability criteria and order bounds for truncations.
-/

module

public import P.Auxiliary.F.FiltrationGramIntegralLimits
public import P.Auxiliary.I.IntegratedDegreeLinearity

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
namespace Filtration2
open MetricCone ValuedLattice
variable {L : Type*} [CompleteValuedLattice L] {χ ψ : L → ℝ} {x y : Filtration2 L}

def degreeIntegrand (χ : L → ℝ) (x : Filtration2 L) (a : ℝ) : ℝ := χ (x.step a) - if a ≤ 0 then χ ⊤ else 0

theorem integratedDegree_eq_integral (int : Integrable (degreeIntegrand χ x)) : integratedDegree χ x = ∫ a, degreeIntegrand χ x a :=
  integratedDegree_eq_integral_of_int int

theorem integratedDegree_zero (h₀ : χ ⊥ = 0) : integratedDegree χ (0 : Filtration2 L) = 0 := by rw [← indicator_bot, integratedDegree_boolIndicator h₀, h₀]

theorem integratedDegree_const_mul (c : ℝ) (χ : L → ℝ) (x : Filtration2 L) : integratedDegree (fun S => c * χ S) x = c * integratedDegree χ x := by
  simp only [integratedDegree, ← mul_sub, integral_const_mul, mul_add]

private theorem setIntegral_div_of_invariant {s : Set ℝ} (hs : MeasurableSet s) {t : ℝ} (ht : 0 < t)
    (bounded_images_form_sublattice : ∀ a, a / t ∈ s ↔ a ∈ s) (f : ℝ → ℝ) : ∫ a in s, f (a / t) = t * ∫ a in s, f a := by
  classical
  rw [← integral_indicator hs, ← integral_indicator hs, ← smul_eq_mul, ← abs_of_pos ht,
    ← Measure.integral_comp_div, abs_of_pos ht]
  exact integral_congr_ae (.of_forall fun a => by simp only [indicator_apply, bounded_images_form_sublattice])

theorem integratedDegree_smul (h₀ : χ ⊥ = 0) (t : ℝ≥0) (x : Filtration2 L) : integratedDegree χ (t • x) = t * integratedDegree χ x := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [MetricCone.zero_smul2, integratedDegree_zero h₀, NNReal.coe_zero, zero_mul]
  have pos : (0 : ℝ) < t := NNReal.coe_pos.2 (pos_iff_ne_zero.2 ht)
  simp only [integratedDegree, smul_step_of_ne_zero ht, mul_add]
  rw [setIntegral_div_of_invariant measurableSet_Ioi pos (fun a => by simp [div_pos_iff_of_pos_right pos])
      fun a => χ (x.step a),
    setIntegral_div_of_invariant measurableSet_Iic pos (fun a => by simp [div_le_iff₀ pos]) fun a => χ (x.step a) - χ ⊤]

theorem lintegral_step_smul {ε : L → ℝ≥0∞} (h₀ : ε ⊥ = 0) (h₁ : ε ⊤ = 0) (t : ℝ≥0) (x : Filtration2 L) :
    ∫⁻ a, ε ((t • x).step a) = t * ∫⁻ a, ε (x.step a) := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp [zero_step, apply_ite ε, h₀, h₁]
  have ht' : (t : ℝ)⁻¹ ≠ 0 := by simpa
  have := lintegral_map_equiv (μ := volume) (fun a => ε (x.step a)) (MeasurableEquiv.mulRight₀ _ ht')
  rw [MeasurableEquiv.coe_mulRight₀, Real.map_volume_mul_right ht', lintegral_smul_measure, inv_inv,
    abs_of_nonneg t.coe_nonneg, ENNReal.ofReal_coe_nnreal, smul_eq_mul] at this
  simp only [smul_step_of_ne_zero ht, div_eq_mul_inv, this]

theorem integratedDegree_sub_le_dist {C : ℝ} (hC : 0 ≤ C) (distBound2 : ∀ S T, χ S - χ T ≤ C * dist2 S T)
    (hx : Integrable (degreeIntegrand χ x)) (hy : Integrable (degreeIntegrand χ y)) :
    integratedDegree χ x - integratedDegree χ y ≤ C * √(mass2 L) * dist x y := by
  rw [integratedDegree_eq_integral hx, integratedDegree_eq_integral hy, ← integral_sub hx hy, mul_assoc]
  refine (integral_mono (hx.sub hy) ((integrable_step_dist_and_bound x y).1.const_mul C) fun a => ?_).trans ?_
  · simpa only [Pi.sub_apply, degreeIntegrand, sub_sub_sub_cancel_right] using distBound2 _ _
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (integrable_step_dist_and_bound x y).2 hC

theorem _root_.AuxiliaryTheory.ValuedLattice.sub_le_dist_of_comparable_bound {C : ℝ} (hComparableLipschitz : ∀ S T, T ≤ S → |χ S - χ T| ≤ C * (val S - val T))
    (S T : L) : χ S - χ T ≤ C * dist2 S T := by
  have h₁ := (abs_le.1 (hComparableLipschitz S (S ⊓ T) inf_le_left)).2
  have h₂ := (abs_le.1 (hComparableLipschitz T (S ⊓ T) inf_le_right)).1
  rw [dist_eq_val_sub_two_inf]
  linarith

theorem integrable_degreeIntegrand_of_bounds {lo hi : ℝ → ℝ} (measurable_coe_real : Measurable fun a => χ (x.step a))
    (hlo : Integrable fun a => lo a - if a ≤ 0 then χ ⊤ else 0)
    (hhi : Integrable fun a => hi a - if a ≤ 0 then χ ⊤ else 0)
    (le : ∀ a, lo a ≤ χ (x.step a) ∧ χ (x.step a) ≤ hi a) : Integrable (degreeIntegrand χ x) :=
  integrable_of_le_of_le (measurable_coe_real.sub (Measurable.ite measurableSet_Iic measurable_const
    measurable_const)).aestronglyMeasurable (.of_forall fun a => sub_le_sub_right (le a).1 _)
    (.of_forall fun a => sub_le_sub_right (le a).2 _) hlo hhi

theorem truncate_mem_inf_sup_zero (A : ℝ≥0) (x : Filtration2 L) : x.truncate2 A ∈ Icc (x ⊓ 0) (x ⊔ 0) := by
  refine ⟨fun a => ?_, fun a => ?_⟩
  · rw [step_truncate, step_inf, zero_step]
    split_ifs <;> first | exact le_top | exact inf_le_left | exact inf_le_right | linarith [A.coe_nonneg]
  · rw [step_truncate, step_sup, zero_step]
    split_ifs <;> first | exact bot_le | exact le_sup_left | exact le_sup_right | linarith [A.coe_nonneg]

end Filtration2
end AuxiliaryTheory
