/- Reading edition
Establishes integration by parts for Wirtinger derivatives against an exponential weight,
with a compactly supported smooth factor and the derivative correction from the weight.
-/

import P.Hyperbolicity.P.PlurisubharmonicHormanderFramework

noncomputable section

open MeasureTheory Complex ComplexConjugate
open scoped ContDiff

namespace ArithmeticCore.Hyperbolic2.WeightedWirtingerAdjoint

open ArithmeticCore.Hyperbolic2

variable {n : ℕ}

theorem weighted_wirtinger_integration_by_parts {φ : ComplexVec n → ℝ} {A G : ComplexVec n → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hA : ContDiff ℝ ∞ A) (hACompact : HasCompactSupport A) (hG : ContDiff ℝ ∞ G) (u : ComplexVec n) :
    ∫ y, (exists_conjugating A y u - exists_conjugating (fun z => (φ z : ℂ)) y u * A y) * conj (G y) * (Real.exp (-φ y) : ℂ) =
      -∫ y, A y * conj (wirtingerDbar G y u) * (Real.exp (-φ y) : ℂ) := by
  set W : ComplexVec n → ℂ := fun y => ((Real.exp (-φ y) : ℝ) : ℂ) with hW
  set F : ComplexVec n → ℂ := fun y => A y * W y with hF
  set g : ComplexVec n → ℂ := fun y => conjCLE (G y) with hg
  have hPhiDeriv : ∀ y, HasFDerivAt φ (fderiv ℝ φ y) y := fun y =>
    (hφ.differentiable (by simp) y).hasFDerivAt
  have hWDeriv : ∀ y, HasFDerivAt W (ofRealCLM.comp (Real.exp (-φ y) • -(fderiv ℝ φ y))) y := fun y =>
    ofRealCLM.hasFDerivAt.comp y ((hPhiDeriv y).neg.exp)
  have hADeriv : ∀ y, HasFDerivAt A (fderiv ℝ A y) y := fun y =>
    (hA.differentiable (by simp) y).hasFDerivAt
  have hFDeriv : ∀ y, HasFDerivAt F (A y • ofRealCLM.comp (Real.exp (-φ y) • -(fderiv ℝ φ y)) +
      W y • fderiv ℝ A y) y := fun y => (hADeriv y).mul (hWDeriv y)
  have hgh : ∀ y, HasFDerivAt g ((conjCLE : ℂ →L[ℝ] ℂ).comp (fderiv ℝ G y)) y := fun y =>
    (conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp y ((hG.differentiable (by simp) y).hasFDerivAt)
  have hφc : ∀ y v, fderiv ℝ (fun z => (φ z : ℂ)) y v = (fderiv ℝ φ y v : ℂ) := fun y v => by
    have h : HasFDerivAt (fun z => (φ z : ℂ)) (ofRealCLM.comp (fderiv ℝ φ y)) y :=
      ofRealCLM.hasFDerivAt.comp y (hPhiDeriv y)
    rw [h.fderiv]; rfl
  have hFDerivApply : ∀ y v, fderiv ℝ F y v = fderiv ℝ A y v * W y - A y * (fderiv ℝ φ y v : ℂ) * W y := by
    intro y v; rw [(hFDeriv y).fderiv]; simp [hW]; ring
  have hConjDeriv : ∀ y v, fderiv ℝ g y v = conj (fderiv ℝ G y v) := by
    intro y v; rw [(hgh y).fderiv]; simp
  have hWSmooth : ContDiff ℝ ∞ W := ofRealCLM.contDiff.comp (Real.contDiff_exp.comp hφ.neg)
  have hFSmooth : ContDiff ℝ ∞ F := hA.mul hWSmooth
  have hgd : ContDiff ℝ ∞ g := (conjCLE : ℂ →L[ℝ] ℂ).contDiff.comp hG
  have hFc : HasCompactSupport F := hACompact.mul_right
  have hFDerivCont : Continuous (fderiv ℝ F) := hFSmooth.continuous_fderiv (by simp)
  have hGDerivCont : Continuous (fderiv ℝ g) := hgd.continuous_fderiv (by simp)
  have hIntByParts2 : ∀ v, ∫ y, F y * fderiv ℝ g y v = -∫ y, fderiv ℝ F y v * g y := fun v =>
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (((hFDerivCont.clm_apply continuous_const).mul hgd.continuous).integrable_of_hasCompactSupport
        ((hFc.fderiv_apply (𝕜 := ℝ) v).mul_right))
      ((hFSmooth.continuous.mul (hGDerivCont.clm_apply continuous_const)).integrable_of_hasCompactSupport
        hFc.mul_right)
      ((hFSmooth.continuous.mul hgd.continuous).integrable_of_hasCompactSupport hFc.mul_right)
      (fun x _ => (hFDeriv x).differentiableAt) (fun x _ => (hgh x).differentiableAt)
  have e1 : ∀ y, (exists_conjugating A y u - exists_conjugating (fun z => (φ z : ℂ)) y u * A y) * conj (G y) * ((Real.exp (-φ y) : ℝ) : ℂ) =
      (fderiv ℝ F y u * g y - I * (fderiv ℝ F y (I • u) * g y)) / 2 := by
    intro y; simp only [exists_conjugating, hφc, hFDerivApply, hg, hW, conjCLE_apply]; ring
  have e2 : ∀ y, A y * conj (wirtingerDbar G y u) * ((Real.exp (-φ y) : ℝ) : ℂ) =
      (F y * fderiv ℝ g y u - I * (F y * fderiv ℝ g y (I • u))) / 2 := by
    intro y; simp only [wirtingerDbar, hConjDeriv, hF, hW, map_div₀, map_add, map_mul, conj_I, map_ofNat]; ring
  have hLeftIntegrable : ∀ v, Integrable (fun y => fderiv ℝ F y v * g y) :=  fun v =>
    ((hFDerivCont.clm_apply continuous_const).mul hgd.continuous).integrable_of_hasCompactSupport
        ((hFc.fderiv_apply (𝕜 := ℝ) v).mul_right)
  have hRightIntegrable : ∀ v, Integrable (fun y => F y * fderiv ℝ g y v) := fun v =>
    (hFSmooth.continuous.mul (hGDerivCont.clm_apply continuous_const)).integrable_of_hasCompactSupport
        hFc.mul_right
  simp_rw [e1, e2]
  rw [integral_div, integral_div, integral_sub (hLeftIntegrable u) ((hLeftIntegrable _).const_mul I),
    integral_sub (hRightIntegrable u) ((hRightIntegrable _).const_mul I), integral_const_mul, integral_const_mul, hIntByParts2, hIntByParts2]
  ring

end ArithmeticCore.Hyperbolic2.WeightedWirtingerAdjoint
