/- Reading edition
Bounds a weighted integral by local Poisson integrals around separated centers, a uniform
approximation error, and an absolute integral outside the neighborhoods.
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section

namespace ZetaTheory.SpectralPositivity

open MeasureTheory

theorem integral_le_local_poisson_sum_add_error {S : Finset ℝ} {r δ M A : ℝ} (hr : 0 < r) (hδ : 0 < δ) (hδr : δ ≤ r)
    (hM : 0 ≤ M) (hA : 0 ≤ A) (hS : ∀ c ∈ S, ∀ c' ∈ S, c ≠ c' → 2 * r < |c - c'|)
    {w q N m : ℝ → ℝ} (hw : Continuous w) (hq : Continuous q) (hN : Continuous N)
    (hNNonneg2 : ∀ t, 0 ≤ N t) (hqBound6 : ∀ t, |q t| ≤ A * N t)
    (hPeakApprox : ∀ c ∈ S, ∀ s, |s| ≤ r → |w (c + s) - m c * (δ / (δ ^ 2 + s ^ 2))| ≤ M)
    (hfin : ∫⁻ t, ENNReal.ofReal (|w t| * N t) ≠ ⊤) (hNAux13 : ∫⁻ t, ENNReal.ofReal (N t) ≠ ⊤) :
    ∫ t, w t * q t ≤ (∑ c ∈ S, m c * ∫ s in (-r)..r, δ / (δ ^ 2 + s ^ 2) * q (c + s)) +
      A * (M * (∫⁻ t, ENNReal.ofReal (N t)).toReal +
        (∫⁻ t, {t | ∀ c ∈ S, r < |t - c|}.indicator
          (fun t => ENNReal.ofReal (|w t| * N t)) t).toReal) := by
  have hmem : ∀ c t : ℝ, t ∈ Set.Icc (c - r) (c + r) ↔ |t - c| ≤ r := fun c t => by
    rw [Set.mem_Icc, abs_le]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hU : MeasurableSet (⋃ c ∈ S, Set.Icc (c - r) (c + r)) :=
    Finset.measurableSet_biUnion S fun c _ => measurableSet_Icc
  have hO : (⋃ c ∈ S, Set.Icc (c - r) (c + r))ᶜ = {t | ∀ c ∈ S, r < |t - c|} := by
    ext t
    simp [hmem]
  have hdisj : (S : Set ℝ).Pairwise (Function.onFun Disjoint fun c => Set.Icc (c - r) (c + r)) := by
    intro c hc c' hc' hCenterNe
    show Disjoint (Set.Icc (c - r) (c + r)) (Set.Icc (c' - r) (c' + r))
    refine Set.disjoint_left.mpr fun t h1 h2 => ?_
    rw [hmem, abs_le] at h1 h2
    have := hS c hc c' hc' hCenterNe
    rcases abs_cases (c - c') with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hgn : ∀ t, 0 ≤ |w t| * N t := fun t => mul_nonneg (abs_nonneg _) (hNNonneg2 t)
  have hg : Integrable (fun t => |w t| * N t) :=
    ⟨(hw.abs.mul hN).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ hgn)).mpr (lt_top_iff_ne_top.mpr hfin)⟩
  have hIntegrable : Integrable N :=
    ⟨hN.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ hNNonneg2)).mpr (lt_top_iff_ne_top.mpr hNAux13)⟩
  have hbound : ∀ t, |w t| * |q t| ≤ A * (|w t| * N t) := fun t => by
    exact (mul_le_mul_of_nonneg_left (hqBound6 t) (abs_nonneg _)).trans_eq (by ring)
  have hf : Integrable (fun t => w t * q t) := by
    refine (hg.const_mul A).mono' (hw.mul hq).aestronglyMeasurable (ae_of_all _ fun t => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact hbound t
  have hle : ∀ t, w t * q t ≤ A * (|w t| * N t) := fun t =>
    ((le_abs_self _).trans (abs_mul _ _).le).trans (hbound t)
  have hshift : ∀ (g : ℝ → ℝ) (c : ℝ),
      ∫ t in Set.Icc (c - r) (c + r), g t = ∫ s in (-r)..r, g (c + s) := by
    intro g c
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_comp_add_left g c, ← sub_eq_add_neg]
  have hPc : Continuous fun s : ℝ => δ / (δ ^ 2 + s ^ 2) :=
    continuous_const.div (continuous_const.add (continuous_pow 2)) fun s => by positivity
  have hLocalInt : ∀ c ∈ S, ∫ t in Set.Icc (c - r) (c + r), w t * q t ≤
      m c * (∫ s in (-r)..r, δ / (δ ^ 2 + s ^ 2) * q (c + s)) +
        A * M * ∫ t in Set.Icc (c - r) (c + r), N t := by
    intro c hc
    have hShiftCont : Continuous fun s : ℝ => c + s := continuous_const.add continuous_id
    have hqc : Continuous fun s => q (c + s) := hq.comp hShiftCont
    have hNShiftCont : Continuous fun s => N (c + s) := hN.comp hShiftCont
    have hwc : Continuous fun s => w (c + s) := hw.comp hShiftCont
    have hc1 : Continuous fun s => m c * (δ / (δ ^ 2 + s ^ 2) * q (c + s)) :=
      continuous_const.mul (hPc.mul hqc)
    have hScaledCont : Continuous fun s => A * M * N (c + s) := continuous_const.mul hNShiftCont
    have hc0 : Continuous fun s => w (c + s) * q (c + s) := hwc.mul hqc
    have heq : ∫ s in (-r)..r, (m c * (δ / (δ ^ 2 + s ^ 2) * q (c + s)) + A * M * N (c + s)) =
        m c * (∫ s in (-r)..r, δ / (δ ^ 2 + s ^ 2) * q (c + s)) +
          A * M * ∫ s in (-r)..r, N (c + s) := by
      rw [intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hScaledCont.intervalIntegrable _ _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rw [hshift (fun t => w t * q t) c, hshift N c, ← heq]
    refine intervalIntegral.integral_mono_on (by linarith) (hc0.intervalIntegrable _ _)
      ((hc1.add hScaledCont).intervalIntegrable _ _) fun s hs => ?_
    have h1 := hPeakApprox c hc s (abs_le.mpr hs)
    have h2 := hqBound6 (c + s)
    calc w (c + s) * q (c + s) = m c * (δ / (δ ^ 2 + s ^ 2) * q (c + s)) +
          (w (c + s) - m c * (δ / (δ ^ 2 + s ^ 2))) * q (c + s) := by ring
      _ ≤ m c * (δ / (δ ^ 2 + s ^ 2) * q (c + s)) + M * (A * N (c + s)) := by
        exact add_le_add_right (((le_abs_self _).trans (abs_mul _ _).le).trans
          (mul_le_mul h1 h2 (abs_nonneg _) hM)) _
      _ = m c * (δ / (δ ^ 2 + s ^ 2) * q (c + s)) + A * M * N (c + s) := by ring
  have hUnionInt : ∫ t in ⋃ c ∈ S, Set.Icc (c - r) (c + r), N t ≤ (∫⁻ t, ENNReal.ofReal (N t)).toReal := by
    rw [← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hNNonneg2) hN.aestronglyMeasurable]
    exact setIntegral_le_integral hIntegrable (ae_of_all _ hNNonneg2)
  have hoff : ∫ t in (⋃ c ∈ S, Set.Icc (c - r) (c + r))ᶜ, |w t| * N t =
      (∫⁻ t, {t | ∀ c ∈ S, r < |t - c|}.indicator
        (fun t => ENNReal.ofReal (|w t| * N t)) t).toReal := by
    rw [← hO, lintegral_indicator hU.compl,
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hgn) (hw.abs.mul hN).aestronglyMeasurable]
  have e1 : (∫ t, w t * q t) = (∑ c ∈ S, ∫ t in Set.Icc (c - r) (c + r), w t * q t) +
      ∫ t in (⋃ c ∈ S, Set.Icc (c - r) (c + r))ᶜ, w t * q t := by
    rw [← integral_add_compl hU hf,
      integral_biUnion_finset S (fun c _ => measurableSet_Icc) hdisj fun c _ => hf.integrableOn]
  have e2 : ∫ t in (⋃ c ∈ S, Set.Icc (c - r) (c + r))ᶜ, w t * q t ≤
      A * ∫ t in (⋃ c ∈ S, Set.Icc (c - r) (c + r))ᶜ, |w t| * N t := by
    rw [← integral_const_mul]
    exact setIntegral_mono hf.integrableOn (hg.const_mul A).integrableOn hle
  have hSumInt : (∑ c ∈ S, ∫ t in Set.Icc (c - r) (c + r), w t * q t) ≤
      (∑ c ∈ S, m c * ∫ s in (-r)..r, δ / (δ ^ 2 + s ^ 2) * q (c + s)) +
        A * M * ∫ t in ⋃ c ∈ S, Set.Icc (c - r) (c + r), N t := by
    rw [integral_biUnion_finset S (fun c _ => measurableSet_Icc) hdisj fun c _ => hIntegrable.integrableOn,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum hLocalInt
  have hScaledLe := mul_le_mul_of_nonneg_left hUnionInt (mul_nonneg hA hM)
  rw [e1, ← hoff]
  nlinarith [e2, hSumInt, hScaledLe]

end ZetaTheory.SpectralPositivity
