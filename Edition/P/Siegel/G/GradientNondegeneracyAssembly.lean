/- Reading edition
Derives a gradient nondegeneracy statement from two imported hypotheses, one being the
vanishing principle for analytic functions that vanish on rational points.
-/

import Mathlib
import P.Siegel.T.ThetaUniformizationAssembly
set_option autoImplicit false

noncomputable section
namespace Siegel2.AnalyticUniformization
open Matrix

theorem gradient_nondegeneracy_from_inputs : GradientNondegeneracyFromInputs := by
  intro hb hd g v hV hy
  obtain ⟨y₀, hy₀⟩ := hy
  obtain ⟨hBound, hSpec⟩ := hb g
  let w : (hNLeMul3 g → ℚ) → (Fin g → ℂ) := fun y => thetaGradient (sym v) fun i => (y i : ℂ)
  by_cases hs : Submodule.span ℂ (Set.range w) = ⊤
  · obtain ⟨b, hbs, hSpan, hli⟩ := exists_linearIndependent ℂ (Set.range w)
    let B : Module.Basis b ℂ (Fin g → ℂ) := Module.Basis.mk hli (by
      rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hSpan, hs])
    let e : b ≃ Fin g := B.indexEquiv (Pi.basisFun ℂ (Fin g))
    have hmem : ∀ a : Fin g, ∃ y, w y = (e.symm a : Fin g → ℂ) := fun a => hbs (e.symm a).2
    choose y hyw using hmem
    refine ⟨y, ?_⟩
    have hcols : LinearIndependent ℂ (of fun j a => w (y a) j).col := by
      have : (of fun j a => w (y a) j).col = fun a => ((e.symm a : b) : Fin g → ℂ) := by
        funext a j
        simp [Matrix.col_apply, hyw]
      rw [this]
      exact hli.comp _ e.symm.injective
    exact ((Matrix.isUnit_iff_isUnit_det _).1
      (Matrix.linearIndependent_cols_iff_isUnit.1 hcols)).ne_zero
  · exfalso
    obtain ⟨f, hFNeZero, hf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hs)
    have han : AnalyticOnNhd ℂ (fun y : hNLeMul3 g → ℂ => f (thetaGradient (sym v) y)) Set.univ := by
      intro y _
      have hw : AnalyticAt ℂ (fun y : hNLeMul3 g → ℂ => thetaGradient (sym v) y) y := by
        refine analyticAt_pi_iff.2 fun j => ?_
        exact ((hSpec v hV y).2.1 j).comp (AnalyticAt.prod analyticAt_const analyticAt_id)
      exact (LinearMap.toContinuousLinearMap f).analyticAt _ |>.comp hw
    have hD := hd (hNLeMul3 g) _ han fun y => by
      exact hf (Submodule.subset_span ⟨y, rfl⟩)
    obtain ⟨t, ht⟩ : ∃ t, f t ≠ 0 := by
      obtain ⟨t, ht⟩ := DFunLike.ne_iff.1 hFNeZero
      exact ⟨t, ht⟩
    let y₁ : hNLeMul3 g → ℂ := fun i => (y₀ i : ℂ)
    obtain ⟨κ, hκ, hshift⟩ := (hSpec v hV y₁).2.2.2 t
    have h1 := hD (y₁ + fromRows (sym v) (1 : CoordinateFamily g) *ᵥ t)
    have h2 := hD y₁
    rw [hshift, map_smul, map_sub, map_smul, h2] at h1
    have hθ : complexEquality (sym v) y₁ ≠ 0 := by rw [← hBound]; exact hy₀
    simp only [smul_eq_mul, zero_sub, mul_neg, neg_eq_zero] at h1
    exact mul_ne_zero hκ (mul_ne_zero hθ ht) h1

end Siegel2.AnalyticUniformization
