/- Reading edition
Defines the Sylvester resultant of two homogeneous binary forms, their polynomial
iterates, products of iterate coordinates, a good reduction condition and the coefficient
supremum norm.
-/

module
public import P.Arithmetic.B.BinaryFormDynamicsDefinitions

@[expose] public section

noncomputable section

namespace ArithmeticCore.UniformDegreeBound2

open NumberField Height IsDedekindDomain Real Module MvPolynomial

namespace HomogeneousMap2

variable {F : Type} [Field F] {δ : ℕ} (f : HomogeneousMap2 F δ)

def formCoeff (e : Fin 2) (a : ℕ) : F := (f.form e).coeff (Finsupp.single 0 a + Finsupp.single 1 (δ - a))

def indexedFormCoeff (p : Fin 2 × Fin (δ + 1)) : F := f.formCoeff p.1 p.2

def sylvesterMatrix2 : Matrix (Fin 2 × Fin δ) (Fin 2 × Fin δ) F := fun r c =>
  if (r.2 : ℕ) ≤ (c.2 : ℕ) + δ * (c.1 : ℕ) ∧ (c.2 : ℕ) + δ * (c.1 : ℕ) ≤ δ + r.2 then
    f.formCoeff r.1 (δ + r.2 - ((c.2 : ℕ) + δ * (c.1 : ℕ)))
  else 0

def resultant3 : F := f.sylvesterMatrix2.det

def iterateForm : ℕ → Fin 2 → MvPolynomial (Fin 2) F
  | 0 => X
  | i + 1 => fun e => bind₁ (iterateForm i) (f.form e)

def iterateMonomial (j : ℕ) (a : Fin j → Fin δ) : MvPolynomial (Fin 2) F :=
  ∏ i : Fin j, f.iterateForm i 0 ^ (a i : ℕ) * f.iterateForm i 1 ^ (δ - 1 - a i)

def HasGoodReduction4 (v : AbsoluteValue F ℝ) : Prop :=
  IsNonarchimedean v ∧ v f.resultant3 = (⨆ p, v (f.indexedFormCoeff p)) ^ (2 * δ)

end HomogeneousMap2

def coeffSupNorm2 {F : Type} [Field F] {σ : Type} (P : MvPolynomial σ F) (v : AbsoluteValue F ℝ) : ℝ :=
  ⨆ s : P.support, v (P.coeff s)

end ArithmeticCore.UniformDegreeBound2
