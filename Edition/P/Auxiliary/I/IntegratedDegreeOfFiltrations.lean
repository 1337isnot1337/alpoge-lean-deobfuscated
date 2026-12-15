/- Reading edition
Studies integrated degrees of filtrations, showing they vanish at zero, scale linearly
under nonnegative scalars, and are Lipschitz in distance for Lipschitz degree functions,
with integrability criteria by sandwiching.
-/

module

public import P.Auxiliary.F.FiltrationIntegralLimits
public import P.Auxiliary.I.IntegratedDegreeLinearityAndIntegrability

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
namespace Filtration2
open MetricCone ValuedLattice
variable {L : Type*} [CompleteValuedLattice L] {χ ψ : L → ℝ} {x y : Filtration2 L}

def degreeIntegrand (χ : L → ℝ) (x : Filtration2 L) (a : ℝ) : ℝ := χ (x.step a) - if a ≤ 0 then χ ⊤ else 0

theorem integratedDegree_eq_integral (int : Integrable (degreeIntegrand χ x)) :
    integratedDegree χ x = ∫ a, degreeIntegrand χ x a :=
  integratedDegree_eq_integral_of_int int

theorem integratedDegree_zero (h₀ : χ ⊥ = 0) : integratedDegree χ (0 : Filtration2 L) = 0 := by
  rw [integratedDegree, setIntegral_eq_zero_of_forall_eq_zero fun a ha => ?_,
    setIntegral_eq_zero_of_forall_eq_zero fun a ha => ?_, add_zero]
  · simp [zero_step, mem_Iic.1 ha]
  · simp [zero_step, not_le.2 (mem_Ioi.1 ha), h₀]

theorem integratedDegree_const_mul (c : ℝ) (χ : L → ℝ) (x : Filtration2 L) :
    integratedDegree (fun S => c * χ S) x = c * integratedDegree χ x := by
  simp only [integratedDegree, ← mul_sub, integral_const_mul, mul_add]

private theorem setIntegral_div_of_invariant {s : Set ℝ} (hs : MeasurableSet s) {t : ℝ} (ht : 0 < t)
    (bounded_images_form_sublattice : ∀ a, a / t ∈ s ↔ a ∈ s) (f : ℝ → ℝ) : ∫ a in s, f (a / t) = t * ∫ a in s, f a := by
  have e : (s.indicator fun a => f (a / t)) = fun a => s.indicator f (a / t) := by
    ext a
    by_cases h : a ∈ s <;> simp [indicator, h, bounded_images_form_sublattice]
  rw [← integral_indicator hs, ← integral_indicator hs, e, Measure.integral_comp_div, abs_of_pos ht,
    smul_eq_mul]

theorem integratedDegree_smul (h₀ : χ ⊥ = 0) (t : ℝ≥0) (x : Filtration2 L) :
    integratedDegree χ (t • x) = t * integratedDegree χ x := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp [integratedDegree_zero h₀]
  have ht' : (0 : ℝ) < t := by positivity
  simp only [integratedDegree, smul_step_of_ne_zero ht]
  rw [setIntegral_div_of_invariant measurableSet_Ioi ht'
      (fun a => by simp [lt_div_iff₀ ht']) (fun a => χ (x.step a)),
    setIntegral_div_of_invariant measurableSet_Iic ht'
      (fun a => by simp [div_le_iff₀ ht']) (fun a => χ (x.step a) - χ ⊤),
    mul_add]

theorem lintegral_step_smul {ε : L → ℝ≥0∞} (h₀ : ε ⊥ = 0) (h₁ : ε ⊤ = 0) (t : ℝ≥0) (x : Filtration2 L) :
    ∫⁻ a, ε ((t • x).step a) = t * ∫⁻ a, ε (x.step a) := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp [zero_step, apply_ite ε, h₀, h₁]
  have ht' : (t : ℝ)⁻¹ ≠ 0 := inv_ne_zero (NNReal.coe_ne_zero.2 ht)
  have e := lintegral_map_equiv (fun a => ε (x.step a)) (MeasurableEquiv.mulRight₀ _ ht')
    (μ := volume)
  rw [show ⇑(MeasurableEquiv.mulRight₀ _ ht') = (· * (t : ℝ)⁻¹) from rfl,
    Real.map_volume_mul_right ht', lintegral_smul_measure, inv_inv] at e
  simpa [smul_step_of_ne_zero ht, div_eq_mul_inv] using e.symm

theorem integratedDegree_sub_le_dist {C : ℝ} (hC : 0 ≤ C) (distBound2 : ∀ S T, χ S - χ T ≤ C * dist2 S T)
    (hx : Integrable (degreeIntegrand χ x)) (hy : Integrable (degreeIntegrand χ y)) :
    integratedDegree χ x - integratedDegree χ y ≤ C * √(mass2 L) * dist x y := by
  rw [integratedDegree_eq_integral hx, integratedDegree_eq_integral hy, ← integral_sub hx hy]
  have hd := integrable_step_dist_and_bound x y
  calc _ ≤ ∫ a, C * dist2 (x.step a) (y.step a) :=
        integral_mono (hx.sub hy) (hd.1.const_mul C) fun a => by
          simp only [degreeIntegrand, Pi.sub_apply]; linarith [distBound2 (x.step a) (y.step a)]
    _ ≤ _ := by rw [integral_const_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left hd.2 hC

theorem _root_.AuxiliaryTheory.ValuedLattice.sub_le_dist_of_comparable_bound {C : ℝ}
    (hLipschitz3 : ∀ S T, T ≤ S → |χ S - χ T| ≤ C * (val S - val T)) (S T : L) :
    χ S - χ T ≤ C * dist2 S T := by
  have hm : C * _ = C * _ := congrArg (C * ·) (ValuedLattice.val_sup_add_val_inf2 S T)
  rw [dist2]
  linarith [hLipschitz3 S (S ⊓ T) inf_le_left, hLipschitz3 T (S ⊓ T) inf_le_right,
    le_abs_self (χ S - χ (S ⊓ T)), neg_abs_le (χ T - χ (S ⊓ T))]

theorem integrable_degreeIntegrand_of_bounds {lo hi : ℝ → ℝ} (measurable_coe_real : Measurable fun a => χ (x.step a))
    (hlo : Integrable fun a => lo a - if a ≤ 0 then χ ⊤ else 0)
    (hhi : Integrable fun a => hi a - if a ≤ 0 then χ ⊤ else 0)
    (le : ∀ a, lo a ≤ χ (x.step a) ∧ χ (x.step a) ≤ hi a) : Integrable (degreeIntegrand χ x) := by
  refine integrable_of_le_of_le (measurable_coe_real.sub (Measurable.ite measurableSet_Iic measurable_const
    measurable_const)).aestronglyMeasurable (.of_forall fun a => ?_) (.of_forall fun a => ?_)
    hlo hhi
  all_goals simp only [degreeIntegrand]; linarith [le a]

theorem truncate_mem_inf_sup_zero (A : ℝ≥0) (x : Filtration2 L) : x.truncate2 A ∈ Icc (x ⊓ 0) (x ⊔ 0) := by
  refine ⟨fun a => ?_, fun a => ?_⟩ <;> simp only [step_inf, step_sup, zero_step, step_truncate] <;>
    split_ifs <;> first
      | exact le_top | exact bot_le | exact inf_le_left | exact le_sup_left
      | (exfalso; linarith [A.coe_nonneg]) | simp

end Filtration2
end AuxiliaryTheory
