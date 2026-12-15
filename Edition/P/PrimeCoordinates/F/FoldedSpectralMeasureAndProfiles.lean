/- Reading edition
Folds spectral parameters into [1, p), transports the inverse-square weighted measure and
proves integral identities and extremality results for pulled-back profiles.
-/

module

public import P.PrimeCoordinates.R.ReciprocalSpectralReconstruction
public import P.PrimeCoordinates.B.BoundedProfileRealizations

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.FiltrationIntegration
open MetricCone CompleteCATZeroSpace EquivariantFiltrationPair NonnegativeLp
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : FiniteRankModel.{0} K} {a : GroupAction2 (finitaryGL p) M}

def foldToWindow (p : ℕ) (x : ℝ) : ℝ := if x < p then x else x / p
omit [Fact p.Prime] in
theorem measurable_foldToWindow : Measurable (foldToWindow p) := by
  unfold foldToWindow
  exact Measurable.ite measurableSet_Iio measurable_id (measurable_id.div_const _)

omit [Fact p.Prime] in
theorem foldToWindow_mem_Ico {lo x : ℝ} (h₁ : 1 < lo) (h₂ : lo < p) (hx : x ∈ Icc lo (p * lo)) :
    foldToWindow p x ∈ Ico (1 : ℝ) p := by
  have hp : (0 : ℝ) < p := by linarith
  unfold foldToWindow
  split_ifs with h
  · exact ⟨by linarith [hx.1], h⟩
  · exact ⟨(one_le_div hp).2 (not_lt.1 h), (div_lt_iff₀ hp).2 (by nlinarith [hx.2])⟩

def pull (γ : GaloisWeightFamily (p := p)) (x : ℝ) : ℝ := γ.1 (foldToWindow p x) * x⁻¹

namespace Spec
variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {X : EquivariantFiltrationPair a} {lo : ℝ} (S : Spec X lo)
def m : Measure ℝ := (S.n.withDensity fun x => (x⁻¹ * x⁻¹).toNNReal).map (foldToWindow p)
theorem integral_pull_mul_eq (γ γ' : GaloisWeightFamily (p := p)) :
    ∫ x, pull γ x * pull γ' x ∂S.n = ∫ μ, (γ.1 μ * γ'.1 μ : ℝ) ∂S.m := by
  have hγ : Measurable fun μ => (γ.1 μ * γ'.1 μ : ℝ) :=
    γ.2.1.coe_nnreal_real.mul γ'.2.1.coe_nnreal_real
  rw [Spec.m, integral_map measurable_foldToWindow.aemeasurable hγ.aestronglyMeasurable,
    integral_withDensity_eq_integral_smul
      (show Measurable fun x : ℝ => (x⁻¹ * x⁻¹).toNNReal by fun_prop)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [pull, NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (mul_self_nonneg x⁻¹)]
  ring

theorem indicator_image_extremal [IsAlgClosed K] (hM : M.mass2 = 1) {A : Set ℝ} (hA : MeasurableSet A) :
    (S.J.I (A.indicator fun _ => 1)).IsExtremal := by
  have h1 : IsAdmissibleExtension S.n fun _ => (1 : ℝ) := .const zero_le_one
  refine IsExtremal.coordinateSubmodule hM (S.J.sum_certificate_of_ae_add (h1.indicator3 hA) (h1.indicator3 hA.compl) h1
    (ae_of_all _ fun x => ?_)) ?_ S.hPreservesExtremal2
  · by_cases hx : x ∈ A <;> simp [hx]
  · rw [S.J.pairing2 (h1.indicator3 hA) (h1.indicator3 hA.compl)]
    exact integral_eq_zero_of_ae (ae_of_all _ fun x => by by_cases hx : x ∈ A <;> simp [hx])

variable (h₁ : 1 < lo) (h₂ : lo < p)
include h₁ h₂
theorem pull_admissible (γ : GaloisWeightFamily (p := p)) : IsAdmissibleExtension S.n (pull γ) := by
  obtain ⟨B, hB⟩ := γ.2.2
  refine .of_ae_bounds ((γ.2.1.comp measurable_foldToWindow).coe_nnreal_real.mul measurable_inv) B
    (S.supp.mono fun x hx => ?_)
  have hx1 : 1 ≤ x := h₁.le.trans hx.1
  have hγ : γ.1 (foldToWindow p x) ≤ B := hB ⟨_, foldToWindow_mem_Ico h₁ h₂ hx, rfl⟩
  exact ⟨mul_nonneg (NNReal.coe_nonneg _) (inv_nonneg.2 (by linarith)),
    (mul_le_of_le_one_right (NNReal.coe_nonneg _) (inv_le_one_of_one_le₀ hx1)).trans hγ⟩

theorem pull_indicator_extremal [IsAlgClosed K] (hM : M.mass2 = 1) (I : Set ℝ) (γ : GaloisWeightFamily (p := p))
    (h : ∀ μ, γ.1 μ = I.indicator Real.toNNReal μ) : (S.J.I (pull γ)).IsExtremal := by
  set G := foldToWindow p ⁻¹' {μ | γ.1 μ ≠ 0}
  have hG : MeasurableSet G := measurable_foldToWindow (γ.2.1 (measurableSet_singleton 0)).compl
  have h1 : IsAdmissibleExtension S.n fun _ => (1 : ℝ) := .const zero_le_one
  set c : ℝ≥0 := (p : ℝ≥0) ^ (-1 : ℤ)
  have hP : MeasurableSet (Iio (p : ℝ)) := measurableSet_Iio
  have hA := h1.indicator3 (hG.inter hP)
  have hB := h1.indicator3 (hG.diff hP)
  have hB' := hB.smul c
  have hX := S.indicator_image_extremal hM (hG.inter hP)
  refine IsExtremal.sum2 hM (S.J.sum_certificate_of_ae_add hA hB' (S.pull_admissible h₁ h₂ γ) ?_) ?_ hX
    (IsExtremal.congr hM ((S.indicator_image_extremal hM (hG.diff hP)).smul_zpow_p hM (-1))
      (eqv_symm (S.J.eqv_smul c hB hB' (ae_of_all _ fun _ => rfl))))
  · filter_upwards [S.supp] with x hx
    have hw := foldToWindow_mem_Ico h₁ h₂ hx
    have hw0 : 0 < foldToWindow p x := by linarith [hw.1]
    have e : foldToWindow p x = if x < p then x else x / p := rfl
    have hx0 : x ≠ 0 := by linarith [hx.1]
    by_cases hI : foldToWindow p x ∈ I <;> by_cases hxp : x < p <;>
      simp [G, pull, c, h, hI, hxp, hw0, max_eq_left hw0.le] <;> simp [e, hxp] <;>
      field_simp
  · rw [S.J.pairing2 hA hB']
    exact integral_eq_zero_of_ae (ae_of_all _ fun x => by
      by_cases hx : x ∈ G ∩ Iio (p : ℝ) <;> simp_all)

include S in
theorem coordinateTransport [IsAlgClosed K] (hM : M.mass2 = 1) : Nonempty (ProfileRealization X) := by
  have hlo : 0 < lo := by linarith
  have hi := S.inv_admissible hlo
  have : IsFiniteMeasure (S.n.withDensity fun x => ((x⁻¹ * x⁻¹).toNNReal : ENNReal)) :=
    isFiniteMeasure_withDensity_ofReal (hi.integrable_mul_comp hi).2
  have hadm := S.pull_admissible h₁ h₂
  exact ⟨{
    m := S.m
    fin := by unfold Spec.m; infer_instance
    supp := by
      rw [Spec.m, Measure.map_apply measurable_foldToWindow measurableSet_Ico.compl]
      exact withDensity_absolutelyContinuous _ _
        (ae_iff.1 (S.supp.mono fun x hx => foldToWindow_mem_Ico h₁ h₂ hx))
    weight3 := fun γ => S.J.I (pull γ)
    add := fun γ γ' gammaSum h => S.J.sum_certificate_of_ae_add (hadm γ) (hadm γ') (hadm gammaSum)
      (ae_of_all _ fun x => by simp [pull, h, add_mul])
    smul := fun c γ γ' h => S.J.eqv_smul c (hadm γ) (hadm γ')
      (ae_of_all _ fun x => by simp [pull, h, mul_assoc])
    inner_eq_integral_mul := fun γ γ' => (S.J.pairing2 (hadm γ) (hadm γ')).trans (S.integral_pull_mul_eq γ γ')
    one := eqv_trans (S.J.torsion_eq_iff_mod_eq (S.inv_admissible hlo) (hadm _)
      (ae_of_all _ fun x => by simp [pull, GaloisWeightFamily.const])) (S.inv_image_eqv hlo)
    indicatorProfile := fun I γ h => S.pull_indicator_extremal h₁ h₂ hM I γ h }⟩

end Spec

end AuxiliaryTheory.PrimeCoordinates.FiltrationIntegration
