/- Reading edition
Defines coefficientwise differentiation, a polynomial numerator update and its iteration
over a prescribed list of pairs of natural numbers.
-/

import P.Arithmetic.P.PlaneModelHeightReductionFramework

noncomputable section
namespace ArithmeticCore.PlaneModel2
open NumberField Polynomial IntermediateField Module WithZero D

variable {K : Type} [Field K] [NumberField K] {δ : ℕ} {Λ : ℝ}

def coefficientDerivative (P : (𝓞 K)[X][X]) : (𝓞 K)[X][X] := P.sum fun j p => monomial j (derivative p)

def filterNumeratorStep (M : ImportedModel K δ Λ) (e c k : ℕ) (A : (𝓞 K)[X][X]) : (𝓞 K)[X][X] :=
  (e : (𝓞 K)[X][X]) * C M.R * (C M.Δ * coefficientDerivative A - coefficientDerivative M.g * M.B * derivative A -
    ((k + 1 : ℕ) : (𝓞 K)[X][X]) * C (derivative M.Δ) * A) + (c : (𝓞 K)[X][X]) * C (derivative M.R) * C M.Δ * A

def iterateFilterNumerator (M : ImportedModel K δ Λ) (l : List (ℕ × ℕ)) (A : (𝓞 K)[X][X]) (k : ℕ) : (𝓞 K)[X][X] :=
  (l.foldl (fun q p => (filterNumeratorStep M p.1 p.2 q.2 q.1, q.2 + 1)) (A, k)).1

def filterNumerator (M : ImportedModel K δ Λ) (N m : ℕ) (A : (𝓞 K)[X][X]) : (𝓞 K)[X][X] :=
  iterateFilterNumerator M ((List.range N).flatMap fun e => (List.range m).map fun i => (e + 1, m - i)) A 0

end ArithmeticCore.PlaneModel2
