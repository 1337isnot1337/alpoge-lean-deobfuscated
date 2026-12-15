/- Reading edition
Defines directional derivatives of torsion translates, lattice and Galois compatibility
conditions, and hypotheses linking auxiliary functions and multiplicity estimates to
explicit prime bounds.
-/

module
public import P.Consequences.E.ExceptionalPrimesAndSpecialJEstimates

@[expose] public section

namespace ArithmeticResults.EllipticTorsionTheory

open StatementData Real Module Matrix
open scoped Classical

def ExplicitPrimeBoundConjunction : Prop := ExceptionalPrimePolynomialBound (10 ^ 700) 120 ∧ primeBoundHypothesis (10 ^ 700) 120

variable {p : ℕ}

noncomputable def torsionLift (Λ : PeriodPair) (a : Fin 2 → ZMod p) : ℂ :=
  ((a 0).val * Λ.ω₁ + (a 1).val * Λ.ω₂) / p

noncomputable def weightedWeierstrassPProductSum [NeZero p] (Λ : PeriodPair) (c : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ)
    (z : Fin 2 → ℂ) : ℂ :=
  ∑ m, c m * ∏ i, Λ.weierstrassP (z i + torsionLift Λ (m i))

noncomputable def torsionDirectionalDeriv [NeZero p] (Λ : PeriodPair) (c : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ)
    (v : Fin 2 → ℂ) (k : ℕ) : ℂ :=
  iteratedDeriv k (fun t : ℂ => weightedWeierstrassPProductSum Λ c (![Λ.ω₁ / 2, Λ.ω₂ / 2] + t • v)) 0

def IsReducedPeriodPair (Λ : PeriodPair) : Prop := ‖Λ.ω₁‖ ≤ ‖Λ.ω₂‖ ∧ |(Λ.ω₂ / Λ.ω₁).re| ≤ 1 / 2

def HasOnlyIntegralLatticeMultipliers (Λ : PeriodPair) : Prop :=
  ∀ α : ℂ, (∀ ω ∈ Λ.lattice, α * ω ∈ Λ.lattice) → ∃ n : ℤ, α = n

def VanishingOrderSubgroupBound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Λ : PeriodPair) (A : AddSubgroup (Matrix (Fin 2) (Fin 2) (ZMod p)))
    (c : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ) (T : ℕ), 3 ≤ p → HasOnlyIntegralLatticeMultipliers Λ → c ≠ 0 →
    (∀ a ∈ A, ∀ m, c (m + a) = c m) → 1 ≤ T → (∀ v, ∀ k < 10 * T, torsionDirectionalDeriv Λ c v k = 0) →
      Nat.card A * T ^ 2 ≤ (300 * p ^ 2) ^ 2 ∨ ∃ ν : Fin 2 → ℤ, IsCoprime (ν 0) (ν 1) ∧
        max (ν 0).natAbs (ν 1).natAbs ^ 2 *
          {v | ∃ a ∈ A, v = (fun i => (ν i : ZMod p)) ᵥ* a}.ncard * T ≤ 300 * p ^ 2

def AuxiliaryCombinationExists : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Λ : PeriodPair) (N T : ℕ) (l : ℝ)
    (c : Fin N → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ), 3 ≤ p → 10 ^ 8 ≤ l → IsReducedPeriodPair Λ →
    ‖Λ.ω₂ / Λ.ω₁‖ ≤ l → ‖Λ.ω₁‖⁻¹ ≤ exp (l / 100) → (p : ℝ) ≤ exp (l / 100) → l ^ 15 ≤ T → T ≤ p ^ 2 →
    N ≤ p ^ 4 → T ^ 2 ≤ 10 ^ 13 * N → (∀ i m, c i (m + 1) = c i m) → (∀ i m, ‖c i m‖ ≤ exp l) →
    (∀ b : Fin N → ℤ, (∀ i, |b i| ≤ 2 ^ T) → ∀ a ≤ T, ∀ k < T,
      torsionDirectionalDeriv Λ (∑ i, (b i : ℂ) • c i) ![1, (a : ℕ)] k = 0 ∨
        exp (-(l ^ 2 * T / 10)) ≤ ‖torsionDirectionalDeriv Λ (∑ i, (b i : ℂ) • c i) ![1, (a : ℕ)] k‖) →
      ∃ b : Fin N → ℤ, b ≠ 0 ∧ ∀ v, ∀ k < T, torsionDirectionalDeriv Λ (∑ i, (b i : ℂ) • c i) v k = 0

abbrev AlgebraicNumbers2 : Type := algebraicClosure ℚ ℂ

noncomputable def halfPeriodAddTorsionLift (Λ : PeriodPair) (h : Fin 2 → ZMod 2) (a : Fin 2 → ZMod p) : ℂ :=
  torsionLift Λ h + torsionLift Λ a

def IsCompatibleTorsionData (L : IntermediateField ℚ AlgebraicNumbers2) (j : L) (Λ : PeriodPair)
    (A : Set (Matrix (Fin 2) (Fin 2) (ZMod p))) : Prop :=
  Λ.g₂ ^ 3 - 27 * Λ.g₃ ^ 2 = 6 ^ 12 ∧ ((j : AlgebraicNumbers2) : ℂ) * 108 ^ 3 = Λ.g₂ ^ 3 ∧
  (∃ u v : L, ((u : AlgebraicNumbers2) : ℂ) = Λ.g₂ ∧ ((v : AlgebraicNumbers2) : ℂ) = Λ.g₃) ∧
  ∃ x y : (Fin 2 → ZMod 2) → (Fin 2 → ZMod p) → AlgebraicNumbers2,
    (∀ h a, (x h a : ℂ) = Λ.weierstrassP (halfPeriodAddTorsionLift Λ h a) ∧
      (y h a : ℂ) = Λ.derivWeierstrassP (halfPeriodAddTorsionLift Λ h a)) ∧
    ∀ σ ∈ L.fixingSubgroup, ∃ g ∈ A, IsUnit g ∧ ∀ h a,
      σ (x h a) = x h (a ᵥ* g) ∧ σ (y h a) = y h (a ᵥ* g)

def rowLineStabilizer (ν : Fin 2 → ZMod p) : Set (Matrix (Fin 2) (Fin 2) (ZMod p)) := {a | ∃ t : ZMod p, ν ᵥ* a = t • ν}

def matrixPencil (J : Matrix (Fin 2) (Fin 2) (ZMod p)) : Set (Matrix (Fin 2) (Fin 2) (ZMod p)) :=
  {a | ∃ s t : ZMod p, a = s • 1 + t • J}

def IsExceptionalMatrixSpace (A : Set (Matrix (Fin 2) (Fin 2) (ZMod p))) : Prop :=
  (∃ ν, ν ≠ 0 ∧ A = rowLineStabilizer ν) ∨ ∃ J, IsAnisotropicTraceless J ∧ A = matrixPencil J

noncomputable def torsionHeightBound (d : ℕ) (h : ℝ) (p : ℕ) : ℝ := 10 ^ 8 + 10 ^ 4 * d * (h + log p + 1)

def CompatibleTorsionPrimeBound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (L : IntermediateField ℚ AlgebraicNumbers2) [NumberField L] (j : L) (Λ : PeriodPair)
    (A : Set (Matrix (Fin 2) (Fin 2) (ZMod p))), IsReducedPeriodPair Λ → HasOnlyIntegralLatticeMultipliers Λ →
    IsExceptionalMatrixSpace A → IsCompatibleTorsionData L j Λ A → (p : ℝ) ≤ torsionHeightBound (finrank ℚ L) (ht j) p ^ 30

end ArithmeticResults.EllipticTorsionTheory
