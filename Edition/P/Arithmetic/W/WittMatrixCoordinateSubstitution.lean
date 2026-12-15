/- Reading edition
Defines an algebra endomorphism of Witt coordinate polynomials by evaluating each block of
Witt variables at its matrix transform.
-/

import P.Arithmetic.D.DegreeDependentCoefficientScaling

section

open scoped BigOperators
noncomputable section
namespace ArithmeticCore
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField

def wittLinearSubstitution (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] (ι : Type) (d n : ℕ)
    (c : Fin d → Fin d → WittVector p K) :
    CoordPolynomial K (fun _ : ι × Fin d => n) →ₐ[K] CoordPolynomial K (fun _ : ι × Fin d => n) :=
  ev K (fun _ : ι × Fin d => n) (fun q => ∑ a : Fin d,
    WittVector.map (C : K →+* CoordPolynomial K (fun _ : ι × Fin d => n)) (c q.2 a) * wittVariables p
        (fun _ : ι × Fin d => n) K (q.1, a))

end ArithmeticCore
