/- Reading edition
Defines transformation, integrality, Galois action and coefficient conditions for Fricke
functions, together with Weierstrass difference units, matrix rigidity and Kronecker
congruences.
-/

module
public import P.Consequences.F.FrickeFunctionStatementsDuplicate
public import P.Consequences.M.ModularWitnessAndApproximationConditions

@[expose] public section

namespace ArithmeticResults.recursiveStep

open UpperHalfPlane Matrix Real
open scoped MatrixGroups NNReal

def frickeInvariance : Prop :=
  ∀ (k : Fin 3) (p : ℕ) [Fact (1 < p)] (g : SL(2, ℤ)) (v : Fin 2 → ZMod p) (τ : ℍ),
    frickeFunction k p ((g.1.map ((↑) : ℤ → ZMod p)).mulVec v) (g • τ) = frickeFunction k p v τ

def frickeIntegralExpansion : Prop :=
  ∀ (k : Fin 3) (p : ℕ) [Fact (1 < p)] (v : Fin 2 → ZMod p), v ≠ 0 → ∃ β : ℕ → ℂ,
    (∀ n, β n ∈ cyclotomicIntegers p) ∧
      HasShiftedQExpansion p p (fun τ => frickeScale k p * frickeFunction k p v τ) β

def frickeGaloisAction : Prop :=
  ∀ (k : Fin 3) (p : ℕ) [Fact (1 < p)] (v : Fin 2 → ZMod p) (s : ZMod p) (σ : ℂ ≃+* ℂ)
    (β β' : ℕ → ℂ), v ≠ 0 → IsUnit s → σ (rootOfUnity p) = rootOfUnity p ^ s.val →
    HasShiftedQExpansion p p (fun τ => frickeScale k p * frickeFunction k p v τ) β →
    HasShiftedQExpansion p p (fun τ => frickeScale k p * frickeFunction k p ![s * v 0, v 1] τ) β' →
      ∀ n, σ (β n) = β' n

def frickeRelations : Prop :=
  ∀ (p : ℕ) [Fact (1 < p)] (v : Fin 2 → ZMod p) (τ : ℍ),
    frickeFunction 0 p v τ ^ 2 = (modularJ τ - 1728) * frickeFunction 1 p v τ ∧
      frickeFunction 0 p v τ ^ 3 = modularJ τ * (modularJ τ - 1728) * frickeFunction 2 p v τ

def wpDifferenceUnits : Prop :=
  ∀ (p : ℕ) [Fact (1 < p)] (a b : Fin 2 → ZMod p), a ≠ 0 → b ≠ 0 → a ≠ b → a ≠ -b →
    (∀ τ, torsionWeierstrassP p a τ ≠ torsionWeierstrassP p b τ) ∧ ∃ (m A : ℕ) (β β' : ℕ → ℂ),
      (∀ n, β n ∈ cyclotomicIntegers p ∧ β' n ∈ cyclotomicIntegers p) ∧
      HasShiftedQExpansion p A (fun τ => p ^ m * wpDifferenceRatio p a b τ) β ∧
      HasShiftedQExpansion p A (fun τ => p ^ m / wpDifferenceRatio p a b τ) β'

def matrixAgreementRigidity : Prop :=
  ∀ (p : ℕ) [Fact (1 < p)] (μ : Finset (Matrix (Fin 2) (Fin 2) (ZMod p)))
    (M M' : Matrix (Fin 2) (Fin 2) (ZMod p)), 37 ≤ p → μ.card ≤ 6 → SixTorsionAgreement μ →
    IsUnit M'.det →
    (∀ a, ∃ U ∈ μ, M.mulVec a = U.mulVec (M'.mulVec a)) → ∃ U ∈ μ, M = U * M'

def kroneckerCongruence : Prop :=
  ∀ (k : Fin 3) (p l : ℕ) [Fact (1 < p)], l.Prime → ¬ l ∣ 6 * p →
    (∀ (g : SL(2, ℤ)) (τ : ℍ), kroneckerPolynomial k p l (g • τ) =
      MvPolynomial.rename (Option.map ((g.1.map ((↑) : ℤ → ZMod p)).mulVec ·))
        (kroneckerPolynomial k p l τ)) ∧
    ∀ (m : Option (Fin 2 → ZMod p) →₀ ℕ) (g : SL(2, ℤ)), ∃ (A : ℕ) (β : ℕ → ℂ),
      (∀ n, ∃ c ∈ cyclotomicIntegers p, β n = l * c) ∧
      HasShiftedQExpansion p A (fun τ => (kroneckerPolynomial k p l (g • τ)).coeff m) β

def weierstrassPTransform : Prop :=
  ∀ (p : ℕ) [Fact (1 < p)] (g : SL(2, ℤ)) (v : Fin 2 → ZMod p) (τ : ℍ),
    torsionWeierstrassP p ((g.1.map ((↑) : ℤ → ZMod p)).mulVec v) (g • τ) =
      ((g.1 1 0 : ℂ) * τ + g.1 1 1) ^ 2 * torsionWeierstrassP p v τ

def frickeFirstCoeffDifference : Prop :=
  ∀ (p : ℕ) [Fact (1 < p)], 3 ≤ p → ∃ c : ℤ, c ≠ 0 ∧ c ∣ 12 * p ∧
    ∀ (s s' : ZMod p) (β β' : ℕ → ℂ),
      HasShiftedQExpansion p p (fun τ => frickeScale 0 p * frickeFunction 0 p ![s, -1] τ) β →
      HasShiftedQExpansion p p (fun τ => frickeScale 0 p * frickeFunction 0 p ![s', -1] τ) β' →
      β 0 = β' 0 ∧ β 1 - β' 1 = c * (rootOfUnity p ^ s.val - rootOfUnity p ^ s'.val)

end ArithmeticResults.recursiveStep
