/- Reading edition
Derives an analytic smallness statement from calculus inputs by studying the auxiliary
function χ(x) = 3 − x − eˣ and its derivative.
-/

import P.GeometricBounds.W.WeightedExtensionProofDependencies

noncomputable section

namespace ArithmeticCore.MilnorWood2.TensorValuationExtension

open Hyperbolic2 (leviFormCalculus holomorphicMeanValueAndMontel weakHormanderBasicEstimate weylLemmaDbar)

theorem exp_auxiliary_bound : DeriveTwistWeightBounds := by
  intro hAux n s y v L hs hs0
  set χ : ℝ → ℝ := fun x => 3 - x - Real.exp x with hχ
  have hDerivChi : deriv χ = fun x => -1 - Real.exp x := by
    funext x
    have h : HasDerivAt χ (0 - 1 - Real.exp x) x :=
      (((hasDerivAt_const x (3 : ℝ)).sub (hasDerivAt_id x)).sub (Real.hasDerivAt_exp x))
    rw [h.deriv]; ring
  have hSecondDerivChi : deriv (deriv χ) = fun x => -Real.exp x := by
    rw [hDerivChi]
    funext x
    have h : HasDerivAt (fun x => -1 - Real.exp x) (0 - Real.exp x) x :=
      (hasDerivAt_const x (-1 : ℝ)).sub (Real.hasDerivAt_exp x)
    rw [h.deriv]; ring
  have hχs : ContDiff ℝ 2 χ := (contDiff_const.sub contDiff_id).sub Real.contDiff_exp
  have hsDiff : DifferentiableAt ℝ s y := hs.differentiableAt (by norm_num)
  have hDerivComp : Hyperbolic2.leviForm2 (fun z => 3 - s z - Real.exp (s z)) y v =
      (-1 - Real.exp (s y)) * Hyperbolic2.leviForm2 s y v + (-Real.exp (s y)) * ‖realWirtingerDeriv s y v‖ ^ 2 := by
    have h := hAux.leviForm2.2.2.1 (Hyperbolic2.ComplexVec n) χ s y v hs hχs.contDiffAt
    rw [hSecondDerivChi, hDerivChi] at h
    exact h
  have hCompositeDeriv : realWirtingerDeriv (fun z => 3 - s z - Real.exp (s z)) y v =
      ((-1 - Real.exp (s y) : ℝ) : ℂ) * realWirtingerDeriv s y v := by
    have h := hAux.first.real n χ s y v hsDiff (hχs.differentiable (by norm_num) _)
    rw [hDerivChi] at h
    exact h
  set σ := s y with hσ
  set E := Real.exp σ with hE
  have hEPos : 0 < E := Real.exp_pos σ
  have hELeOne : E ≤ 1 := Real.exp_le_one_iff.mpr hs0
  have hinv : Real.exp (-σ) = E⁻¹ := Real.exp_neg σ
  have hmul : E * Real.exp (-σ) = 1 := by rw [hinv]; exact mul_inv_cancel₀ hEPos.ne'
  have hSigmaELe : -σ * E ≤ 1 - E := by
    have h1 := Real.add_one_le_exp (-σ)
    have h2 := mul_le_mul_of_nonneg_left h1 hEPos.le
    nlinarith [hmul]
  refine ⟨?_, ?_⟩
  · have : E * (3 - σ - E + 4 * Real.exp (-σ)) = 3 * E + (-σ * E) - E ^ 2 + 4 := by
      have := hmul; ring_nf; ring_nf at this; linarith
    rw [this]; nlinarith
  · intro hL hEq
    rw [hDerivComp, hCompositeDeriv, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, hinv]
    set t := ‖realWirtingerDeriv s y v‖ ^ 2 with ht
    have htNonneg : 0 ≤ t := sq_nonneg _
    have hFracEq : (-1 - E) ^ 2 * t / (4 * E⁻¹) = (1 + E) ^ 2 * t * E / 4 := by
      field_simp; ring
    rw [hFracEq]
    have hq : 0 ≤ E * t * (1 - (1 + E) ^ 2 / 4) := by
      apply mul_nonneg (mul_nonneg hEPos.le htNonneg); nlinarith
    have hNegSigmaNonneg : 0 ≤ -σ := by linarith
    nlinarith [mul_nonneg (show 0 ≤ 2 - σ - 2 * E by linarith) hL, mul_nonneg hEPos.le hEq]

end ArithmeticCore.MilnorWood2.TensorValuationExtension
