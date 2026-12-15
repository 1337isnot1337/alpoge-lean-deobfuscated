/- Reading edition
Proves that forms for a subgroup are exactly the functions holomorphic at the identity
with local product expansions and entrywise analyticity, using canonical heights and frame
data.
-/

import P.SpecialPoints.C.CoreStatementInterfaces
import P.PureShimura.P.PolynomialGrowthAutomorphicForms

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.B
open Matrix Complex Set PureShimura2 PureShimura2.HasLocalProductExpansion HermitianTransfer.B HermitianTransfer.FrameTransport
open PureShimura2.EntrywiseAnalyticAt (domainActionMatrix Control)

theorem heights_statement_holds (lv : F.CanonicalHeights2) (fr : LocalStructureStatement) (ho : HolomorphicFunctionAxioms) : FormCharacterization := fun D Γ le k Z => by
  obtain ⟨B, T, d, c, c0, hFrameAux, ⟨E, e⟩, h⟩ := fr D
  have complexDimension2 : ∀ (F : Matrix (Fin D.n) (Fin (PureShimura2.complexDimension2 D.L D.y₀)) ℂ) (u : SquareMatrix (PureShimura2.complexDimension2 D.L D.y₀) ℂ), d (F * u :) = d F * u.det := fun F u =>
    (e _).trans (((congrArg det (Matrix.mul_assoc E F u).symm).trans (det_mul _ _)).trans (congrArg (· * _) (e F).symm))
  have up : ∀ f, IsForm2 D.L D.y₀ Γ k f → (D.IsHolomorphicAtIdentity (fun y => f (parameterFiber D B y)) ∧ AutomorphyHypothesis D Γ k (fun y => f (parameterFiber D B y)) ∧
      Control D k fun y => f (parameterFiber D B y)) ∧ ∀ y ∈ D.X, f (parameterFiber D B y) = 0 ↔ ∀ F, IsAdaptedFrame2 D.L D.y₀ y F → f F = 0 := fun f a => by
    obtain ⟨C, hC⟩ := a.bdd
    refine ⟨⟨⟨_, a.holo.differentiableOn.comp (f := fun ξ i j => (D.e2 ξ * of B) i j) (fun ξ _ =>
      ((entrywiseAnalytic_e2 ξ).mul (HermitianTransfer.AnalyticFrames.EntrywiseAnalyticAt.const _)).stack.differentiableAt.differentiableWithinAt)
      (forall_mem_image.2 fun y u => ⟨y, (h y u).1⟩), fun _ _ => rfl⟩, fun γ v y u => ?_, C / c ^ k, fun y u => ?_⟩,
      fun y u => ⟨fun z F b => ?_, fun z => z _ (h y u).1⟩⟩
    · have u' := arithmeticAction_mem_of_terms lv (le v) u
      obtain ⟨w, w0, hWidthBound, periodVector3⟩ := ((h _ u').2.2.2.2.2 _ (frame_of_aut (isAut_unipotent_real lv (le v)) (h y u).1)).2
      exact (a.wt _ _ (h _ u').1 w w0).symm.trans ((mul_comm _ _).trans (congrArg₂ (· ^ k * ·)
        (periodVector3.symm.trans ((h y u).2.2.2.2.1 _)) ((congrArg f hWidthBound.symm).trans (a.inv γ v y _ (h y u).1))))
    · rw [le_div_iff₀ (by positivity), mul_assoc, ← mul_pow, mul_comm _ c, ← (h y u).2.2.2.1]
      exact hC y _ (h y u).1
    · obtain ⟨w, w0, hWidthBound, -⟩ := ((h y u).2.2.2.2.2 F b).2
      exact (congrArg f hWidthBound).trans ((mul_eq_zero_iff_right (pow_ne_zero k w0)).1 ((a.wt _ _ (h y u).1 w w0).trans z))
  have hZeroSetTransfer : ∀ f, D.IsHolomorphicAtIdentity f → AutomorphyHypothesis D Γ k f → Control D k f → ∃ f', IsForm2 D.L D.y₀ Γ k f' ∧ ∀ y ∈ D.X, f y = 0 ↔ f' (parameterFiber D B y) = 0 := by
    rintro f a l ⟨C, hC⟩
    obtain ⟨φ, p1, p2⟩ := ((ho D).2.1 f a).2.1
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
    · simp only [(v y _ (h y u).1).1, div_eq_zero_iff, pow_ne_zero k (v y _ (h y u).1).2, or_false]
  exact ⟨fun ⟨f, a, e⟩ => ⟨_, (up f a).1.1, (up f a).1.2.1, (up f a).1.2.2, e.trans (Set.ext fun y => and_congr_right fun u =>
    ((up f a).2 y u).symm)⟩, fun ⟨f, a, l, b, e⟩ => (hZeroSetTransfer f a l b).imp fun f' w => ⟨w.1, e.trans (Set.ext fun y => and_congr_right fun u =>
      (w.2 y u).trans ((up f' w.1).2 y u))⟩⟩
end PureShimuraBounds2.B
