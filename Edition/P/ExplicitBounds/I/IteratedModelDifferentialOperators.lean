/- Reading edition
Defines a differential operator using the model polynomials and both polynomial variables,
then iterates it over parameter lists with an increasing derivative index.
-/

import P.ExplicitBounds.F.FunctionFieldModelReductionStatements

noncomputable section
namespace ArithBounds.FunctionFieldReduction
open ArithmeticCore ArithmeticCore.PlaneModel2
open NumberField Polynomial IntermediateField Module WithZero ArithmeticCore.D

variable {K : Type} [Field K] [NumberField K] {δ : ℕ} {Λ : ℝ}

def coeffDerivative2 (P : (𝓞 K)[X][X]) : (𝓞 K)[X][X] := P.sum fun j p => monomial j (derivative p)

def modelDifferentialStep (M : BoundedMonicModel K δ Λ) (e c k : ℕ) (A : (𝓞 K)[X][X]) : (𝓞 K)[X][X] :=
  (e : (𝓞 K)[X][X]) * C M.R * (C M.Δ * coeffDerivative2 A - coeffDerivative2 M.g * M.B * derivative A -
    ((k + 1 : ℕ) : (𝓞 K)[X][X]) * C (derivative M.Δ) * A) + (c : (𝓞 K)[X][X]) * C
        (derivative M.R) * C M.Δ * A

def iterateModelDifferential (M : BoundedMonicModel K δ Λ) (l : List (ℕ × ℕ)) (A : (𝓞 K)[X][X]) (k : ℕ) : (𝓞 K)[X][X] :=
  (l.foldl (fun q p => (modelDifferentialStep M p.1 p.2 q.2 q.1, q.2 + 1)) (A, k)).1

def modelDifferentialBlock (M : BoundedMonicModel K δ Λ) (N m : ℕ) (A : (𝓞 K)[X][X]) : (𝓞 K)[X][X] :=
  iterateModelDifferential M ((List.range N).flatMap fun e => (List.range m).map fun i => (e + 1, m - i)) A 0

end ArithBounds.FunctionFieldReduction
