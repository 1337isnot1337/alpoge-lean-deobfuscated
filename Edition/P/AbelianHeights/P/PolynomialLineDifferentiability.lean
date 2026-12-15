/- Reading edition
Proves that line-wise complex differentiability on the symmetric positive-imaginary domain
holds for constants and is preserved by sums and products, and concludes by induction that
polynomial expressions remain regular.
-/

module

public import P.AbelianHeights.W.WeightedThetaAnalyticStatements

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial

variable {g : ℕ}

private theorem lineDifferentiable_const (a : ℂ) :
    complexLineDifferentiable (fun _ : Matrix (Fin g) (Fin g) ℂ => a) :=
  fun _ _ _ => differentiableAt_const a

private theorem lineDifferentiable_add {F G : Matrix (Fin g) (Fin g) ℂ → ℂ}
    (hF : complexLineDifferentiable F) (hG : complexLineDifferentiable G) :
    complexLineDifferentiable (fun τ => F τ + G τ) :=
  fun τ hτ D => (hF τ hτ D).add (hG τ hτ D)

private theorem lineDifferentiable_mul {F G : Matrix (Fin g) (Fin g) ℂ → ℂ}
    (hF : complexLineDifferentiable F) (hG : complexLineDifferentiable G) :
    complexLineDifferentiable (fun τ => F τ * G τ) :=
  fun τ hτ D => (hF τ hτ D).mul (hG τ hτ D)

public theorem polynomial_line_regularity : polynomialLineRegularity := by
  intro g σ F hF P
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [aeval_C]
    exact ⟨lineDifferentiable_const _, continuousOn_const⟩
  | add p q hp hq =>
    simp only [map_add]
    exact ⟨lineDifferentiable_add hp.1 hq.1, hp.2.add hq.2⟩
  | mul_X p s hp =>
    simp only [map_mul, aeval_X]
    exact ⟨lineDifferentiable_mul hp.1 (hF s).1, hp.2.mul (hF s).2⟩

end ArithmeticCore.AbelianHeights2
