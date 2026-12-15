/- Reading edition
Combines frame coordinates, holomorphy and growth inputs to derive a local approximation
statement by estimating determinants of frame matrices.
-/

import P.PureShimura.Z.ZilberPinkReductionStatements
import P.PureShimura.P.PolynomialGrowthAutomorphicForms

set_option autoImplicit false
noncomputable section
namespace PureShimura2.FiniteCoords.Ingredients
open Matrix Complex Set HermitianTransfer.B HermitianTransfer.FrameTransport PureShimura2.HasLocalProductExpansion
open PureShimura2.EntrywiseAnalyticAt (domainActionMatrix)

theorem frameworkReduction_holds : FrameworkReduction := fun lv fr ho D => by
  obtain ⟨B, T, d, c, c0, hFrameAux, ⟨E, e⟩, h⟩ := fr D
  have complexDimension2 : ∀ (F : Matrix (Fin D.n) (Fin (PureShimura2.complexDimension2 D.L D.y₀)) ℂ) (u : SquareMatrix (PureShimura2.complexDimension2 D.L D.y₀) ℂ), d (F * u :) = d F * u.det := fun F u =>
    (e _).trans (((congrArg det (Matrix.mul_assoc E F u).symm).trans (det_mul _ _)).trans (congrArg (· * _) (e F).symm))
  refine ⟨fun y => parameterFiber D B y, fun y u => (h y u).1, fun y F b => ?_, fun Γ le k => ⟨fun f a => ?_, fun f a l ⟨C, hC⟩ => ?_⟩⟩
  · obtain ⟨w, w0, hWidthBound, -⟩ := ((h y b.1).2.2.2.2.2 F b).2
    refine ⟨w.det⁻¹, inv_ne_zero w0, fun Γ k f a => (congrArg f hWidthBound).trans ?_⟩
    rw [inv_pow, eq_inv_mul_iff_mul_eq₀ (pow_ne_zero k w0), mul_comm]
    exact a.wt _ _ (h y b.1).1 w w0
  · obtain ⟨C, hC⟩ := a.bdd
    refine ⟨⟨_, a.holo.differentiableOn.comp (f := fun ξ i j => (D.e2 ξ * of B) i j) (fun ξ _ =>
      ((entrywiseAnalytic_e2 ξ).mul (HermitianTransfer.AnalyticFrames.EntrywiseAnalyticAt.const _)).stack.differentiableAt.differentiableWithinAt)
      (forall_mem_image.2 fun y u => ⟨y, (h y u).1⟩), fun _ _ => rfl⟩, fun γ v y u => ?_, C / c ^ k, fun y u => ?_⟩
    · have u' := arithmeticAction_mem_of_terms lv (le v) u
      obtain ⟨w, w0, hWidthBound, periodVector3⟩ := ((h _ u').2.2.2.2.2 _ (frame_of_aut (isAut_unipotent_real lv (le v)) (h y u).1)).2
      exact (a.wt _ _ (h _ u').1 w w0).symm.trans ((mul_comm _ _).trans (congrArg₂ (· ^ k * ·)
        (periodVector3.symm.trans ((h y u).2.2.2.2.1 _)) ((congrArg f hWidthBound.symm).trans (a.inv γ v y _ (h y u).1))))
    · rw [le_div_iff₀ (by positivity), mul_assoc, ← mul_pow, mul_comm _ c, ← (h y u).2.2.2.1]
      exact hC y _ (h y u).1
  · obtain ⟨φ, p1, p2⟩ := ((ho D).2.1 f a).2.1
    have v : ∀ y F, IsAdaptedFrame2 D.L D.y₀ y F → φ (T F) = f y ∧ d F ≠ 0 := fun y F b =>
      have := (h y b.1).2.2.2.2.2 F b
      ⟨(congrArg φ this.1).trans (p2 y b.1).symm, this.2.elim fun _ w => w.2.2.trans_ne w.1⟩
    refine ⟨fun F => φ (T F) / d F ^ k, ⟨fun F ⟨y, b⟩ => (((p1 _ ⟨y, b.1, ((h y b.1).2.2.2.2.2 F b).1.symm⟩).comp
      ((hFrameAux F).2 (v y F b).2)).div ((hFrameAux F).1.pow k) (pow_ne_zero _ (v y F b).2)).analyticWithinAt, fun y F b u u0 => ?_,
      fun γ t y F b => ?_, C * c ^ k, fun y F b => ?_⟩, fun y u => ?_⟩
    · rw [(v y _ (mul_right3 b u0)).1, (v y F b).1, complexDimension2, mul_pow, ← div_div, div_mul_cancel₀ _ (pow_ne_zero _ u0)]
      rfl
    · obtain ⟨w, -, hWidthBound, periodVector3⟩ := ((h y b.1).2.2.2.2.2 F b).2
      obtain ⟨a1, a2⟩ := v _ _ (frame_of_aut (isAut_unipotent_real lv (le t)) b)
      have a3 : d (hgZero2 ℂ γ * of F :) = D.idx5 (domainActionMatrix D γ) y * d F :=
        (congrArg d ((congrArg (hgZero2 ℂ γ * ·) hWidthBound).trans (Matrix.mul_assoc _ _ w).symm)).trans
          ((complexDimension2 _ w).trans (congrArg₂ (· * ·) ((h y b.1).2.2.2.2.1 _) periodVector3.symm))
      rw [a3] at a2
      rw [a1, a3, (v y F b).1, l γ t y b.1, mul_pow, mul_div_mul_left _ _ (pow_ne_zero _ (left_ne_zero_of_mul a2))]
    · obtain ⟨w, w0, hWidthBound, periodVector3⟩ := ((h y b.1).2.2.2.2.2 F b).2
      have := norm_pos_iff.2 w0
      have g : ‖((of F)ᴴ * killingMatrix2 D.L ℂ * of F).det‖ = ‖w.det‖ ^ 2 * (c * EntrywiseAnalyticAt.blockMinGram D y) :=
        (congrArg (fun G : Matrix (Fin D.n) (Fin (PureShimura2.complexDimension2 D.L D.y₀)) ℂ => ‖(Gᴴ * killingMatrix2 D.L ℂ * G).det‖) hWidthBound).trans
          ((HermitianTransfer.FrameTransport.blockMinGram (parameterFiber D B y) w).trans (congrArg (‖w.det‖ ^ 2 * ·) (h y b.1).2.2.2.1))
      have e2 : (‖w.det‖ ^ 2) ^ k = (‖w.det‖ ^ k) ^ 2 := pow_right_comm _ _ _
      show ‖φ (T F) / d F ^ k‖ ^ 2 * ‖((of F)ᴴ * killingMatrix2 D.L ℂ * of F).det‖ ^ k ≤ _
      rw [(v y F b).1, g, periodVector3, norm_div, norm_pow]
      refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right (hC y b.1) (by positivity))
      rw [mul_pow, mul_pow, div_pow, e2, ← mul_assoc, div_mul_cancel₀ _ (by positivity)]
      ring
    · obtain ⟨w, w0, hWidthBound, periodVector3⟩ := ((h y u).2.2.2.2.2 _ (h y u).1).2
      have o := mul_left_cancel₀ (v y _ (h y u).1).2 (((complexDimension2 _ w).symm.trans (congrArg d hWidthBound.symm)).trans (mul_one _).symm)
      show φ (T (parameterFiber D B y)) / d (parameterFiber D B y) ^ k = _
      rw [(v y _ (h y u).1).1, periodVector3.trans o, one_pow, div_one]

end PureShimura2.FiniteCoords.Ingredients
