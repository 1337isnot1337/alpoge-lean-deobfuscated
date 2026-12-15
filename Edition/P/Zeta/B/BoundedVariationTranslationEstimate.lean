/- Reading edition
Bounds the integral of the absolute difference between a measurable function and its
translate by the shift length times its total variation.
-/

module

public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.EMetricSpace.VariationOnFromTo

@[expose] public section

namespace ZetaTheory.BoundedVariationTranslation

theorem integral_abs_sub_shift_le_mul_variation {T h : ℝ} (hh : 0 < h) (hhLeT : h ≤ T) {F : ℝ → ℝ}
    (hm : Measurable F) (hbv : BoundedVariationOn F (Set.Icc 0 T)) :
    ∫ v in h..T, |F v - F (v - h)| ≤ h * (eVariationOn F (Set.Icc 0 T)).toReal := by
  set s := Set.Icc (0 : ℝ) T with hs
  have hT : 0 ≤ T := hh.le.trans hhLeT
  have hl : LocallyBoundedVariationOn F s := hbv.locallyBoundedVariationOn
  have h0 : (0 : ℝ) ∈ s := ⟨le_rfl, hT⟩
  have hHMem : h ∈ s := ⟨hh.le, hhLeT⟩
  have hTs : T ∈ s := ⟨hT, le_rfl⟩
  have hTSubHMem : T - h ∈ s := ⟨by linarith, by linarith⟩
  set V : ℝ → ℝ := variationOnFromTo F s 0 with hV
  have hVMono : MonotoneOn V s := variationOnFromTo.monotoneOn hl h0
  have hVIntegrable : ∀ a b, a ∈ s → b ∈ s → IntervalIntegrable V MeasureTheory.volume a b :=
    fun a b ha hb => (hVMono.mono (Set.uIcc_subset_Icc ha hb)).intervalIntegrable
  have hIntervalInt : IntervalIntegrable (fun v => V (v - h)) MeasureTheory.volume h T := by
    apply MonotoneOn.intervalIntegrable
    intro x hx y hy hxy
    rw [Set.uIcc_of_le hhLeT] at hx hy
    exact hVMono ⟨by linarith [hx.1], by linarith [hx.2]⟩ ⟨by linarith [hy.1], by linarith [hy.2]⟩
      (by linarith)
  have hAbsLeVar : ∀ v ∈ Set.Icc h T, |F v - F (v - h)| ≤ V v - V (v - h) := fun v hWitness =>
    variationOnFromTo.abs_sub_le_sub_of_le hl h0 ⟨by linarith [hWitness.1], by linarith [hWitness.2]⟩
      ⟨by linarith [hWitness.1], hWitness.2⟩ (by linarith)
  have hD : IntervalIntegrable (fun v => V v - V (v - h)) MeasureTheory.volume h T :=
    (hVIntegrable h T hHMem hTs).sub hIntervalInt
  have hAbsIntegrable : IntervalIntegrable (fun v => |F v - F (v - h)|) MeasureTheory.volume h T := by
    refine hD.mono_fun (by fun_prop : Measurable fun v => |F v - F (v - h)|).aestronglyMeasurable ?_
    rw [Set.uIoc_of_le hhLeT]
    refine (MeasureTheory.ae_restrict_iff' measurableSet_Ioc).mpr
      (Filter.Eventually.of_forall fun v hWitness => ?_)
    simp only [Real.norm_eq_abs, abs_abs]
    exact (hAbsLeVar v ⟨hWitness.1.le, hWitness.2⟩).trans (le_abs_self _)
  have hshift : ∫ v in h..T, V (v - h) = ∫ v in (0 : ℝ)..(T - h), V v := by
    have e := intervalIntegral.integral_comp_sub_right (f := V) (a := h) (b := T) h
    simpa only [sub_self] using e
  have e1 := intervalIntegral.integral_add_adjacent_intervals (hVIntegrable 0 h h0 hHMem) (hVIntegrable h T hHMem hTs)
  have e2 := intervalIntegral.integral_add_adjacent_intervals (hVIntegrable 0 (T - h) h0 hTSubHMem)
    (hVIntegrable (T - h) T hTSubHMem hTs)
  have hIntegralLe : ∫ v in (T - h)..T, V v ≤ h * V T := by
    have hc := intervalIntegral.integral_mono_on (by linarith) (hVIntegrable (T - h) T hTSubHMem hTs)
      (intervalIntegrable_const (c := V T)) (fun x hx => hVMono ⟨by linarith [hx.1], hx.2⟩ hTs hx.2)
    simpa using hc
  have hIntegralNonneg : 0 ≤ ∫ v in (0 : ℝ)..h, V v :=
    intervalIntegral.integral_nonneg hh.le (fun x hx => variationOnFromTo.nonneg_of_le F s hx.1)
  have hVTEq : V T = (eVariationOn F s).toReal := by
    rw [hV, variationOnFromTo.eq_of_le F s hT, hs, Set.inter_self]
  have hIntegralMono := intervalIntegral.integral_mono_on hhLeT hAbsIntegrable hD hAbsLeVar
  rw [intervalIntegral.integral_sub (hVIntegrable h T hHMem hTs) hIntervalInt, hshift] at hIntegralMono
  rw [← hVTEq]
  linarith

end ZetaTheory.BoundedVariationTranslation
