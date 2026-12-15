/- Reading edition
Formulates the exact weight required of each truncated Witt coordinate obtained by
evaluating a weighted homogeneous integer polynomial on universal Witt variables.
-/

import P.ExplicitBounds.R.RothMethodComponentStatements

section

noncomputable section
namespace ArithBounds.RothTheorem2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

def wittEvaluationExactWeight : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι : Type) [Fintype ι] [DecidableEq ι] (w : ι → ℕ) (n d j : ℕ)
      (G : MvPolynomial ι ℤ),
    G.IsWeightedHomogeneous w d → j < n →
    (aeval (wittVariables p (fun _ : ι => n) (PrimeCoordinates.PrimeFieldClosure p)) G).coeff j ∈
      exactWeight p (fun _ : ι => n) (PrimeCoordinates.PrimeFieldClosure p) (fun l => (w l : ℝ))
              ((d : ℝ) * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)

end ArithBounds.RothTheorem2
