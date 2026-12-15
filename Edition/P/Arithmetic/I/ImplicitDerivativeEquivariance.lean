/- Reading edition
Proves that a field endomorphism sending one root to another also maps the corresponding
implicit derivative solution to the target solution whenever the partial derivative in the
dependent variable does not vanish.
-/

import P.Arithmetic.T.TangentBoundsPipelineStatements
import P.Vojta.L.LargeTangentScoreExceptionality

noncomputable section

namespace ArithmeticCore.TangentBounds
namespace SpecializedTangentFrame

open MvPolynomial Matrix ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.Field.ForwardStep

theorem endomorphism_eq_of_implicit_deriv {σ F : Type} [Fintype σ] [Field F] [CharZero F] (φ : F →+* F)
    (P : MvPolynomial (σ ⊕ Unit) ℤ) (c r : σ → ℚ) {t t' w w' : F} (ht : φ t = t')
    (h : ∑ j, aeval (Sum.elim (fun j => (c j : F)) fun _ => t) (pderiv (.inl j) P) * r j +
      aeval (Sum.elim (fun j => (c j : F)) fun _ => t) (pderiv (.inr ()) P) * w = 0)
    (h' : ∑ j, aeval (Sum.elim (fun j => (c j : F)) fun _ => t') (pderiv (.inl j) P) * r j +
      aeval (Sum.elim (fun j => (c j : F)) fun _ => t') (pderiv (.inr ()) P) * w' = 0)
    (hNonzero : aeval (Sum.elim (fun j => (c j : F)) fun _ => t') (pderiv (.inr ()) P) ≠ 0) : φ w = w' := by
  have hφ : ∀ Q : MvPolynomial (σ ⊕ Unit) ℤ, φ (aeval (Sum.elim (fun j => (c j : F)) fun _ => t) Q) =
      aeval (Sum.elim (fun j => (c j : F)) fun _ => t') Q := fun Q => by
    rw [TangentSpecialization.map_aeval_int]
    refine congrArg (fun s => aeval s Q) (funext fun i => ?_)
    rcases i with j | u
    · simp
    · simp [ht]
  have h2 := congrArg φ h
  simp only [map_add, map_sum, map_mul, hφ, map_ratCast, map_zero] at h2
  have hd : aeval (Sum.elim (fun j => (c j : F)) fun _ => t') (pderiv (.inr ()) P) * (φ w - w') = 0 := by
    linear_combination h2 - h'
  exact sub_eq_zero.1 ((mul_eq_zero.1 hd).resolve_left hNonzero)


end SpecializedTangentFrame
end ArithmeticCore.TangentBounds
