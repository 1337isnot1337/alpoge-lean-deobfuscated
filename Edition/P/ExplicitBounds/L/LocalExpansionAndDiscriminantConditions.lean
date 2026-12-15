/- Reading edition
Defines compatible derivations on algebraic extensions, constrained linear expansions,
rational coefficient estimates, finite place discriminant bounds, and a determinant bound
for rank-one updates.
-/

import P.ExplicitBounds.R.RationalPlacesProductFormula
import P.ExplicitBounds.D.DerivationValuationBounds

section

noncomputable section
namespace ArithBounds.RationalHeights.Elimination3
open NumberField Module Filter Matrix Height

structure TowerConstants2 (K K₁ : Type) [Field K] [CharZero K] [Field K₁] [CharZero K₁] [Algebra K K₁]
    (s : ℕ) where
  κ : IntermediateField ℚ K
  T : Fin s → K
  basis : IsTranscendenceBasis κ T
  hAlg7 : Algebra.IsAlgebraic K K₁
  D : Fin s → Derivation ℚ K₁ K₁
  vertical : ∀ a, ∀ x ∈ κ, D a (algebraMap K K₁ x) = 0
  dual : ∀ a b, D a (algebraMap K K₁ (T b)) = if a = b then 1 else 0

def HasConstrainedExpansion {F Φ τ : Type} [Field F] [Fintype Φ] (ℓ : τ → F) (m : Φ → τ → F)
    (Q : Φ → F → Prop) : Prop :=
  ∃ γ : Φ → F, (∀ a, ℓ a = ∑ φ, γ φ * m φ a) ∧ ∀ φ, Q φ (γ φ)

def LocalCoefficientConditions {F Φ τ : Type} [Field F] [NumberField F] [Fintype Φ] (N : ℕ) (x : F) (ℓ : τ → F)
    (f : Φ → F)
    (m : Φ → τ → F) : Prop :=
  (∀ v : InfinitePlace F, HasConstrainedExpansion ℓ m fun _ γ => v γ ≤ N) ∧ ∀ w : FinitePlace F,
    HasConstrainedExpansion ℓ m fun φ γ => w (N * γ) ≤ 1 ∧ (w (N : F) = 1 → w x = 1 → w (f φ) = 1 ∨ w γ < 1)

def RationalRowEstimates {Φ τ : Type} (E : Finset Nat.Primes) (Λ : ℝ) (f : Φ → ℚ) (m : Φ → τ → ℚ) : Prop :=
  (∀ φ a, |(m φ a : ℝ)| ≤ Real.exp Λ) ∧ ∀ q : Nat.Primes, ∃ ρ : τ → ℚ, (q ∈ E → ρ = 0) ∧
    (∀ a, padicNorm q (ρ a) ≤ (q : ℕ)) ∧ ∀ φ a, padicNorm q (m φ a - padicValRat q (f φ) * ρ a) ≤ 1

def FinitePlaceDiscriminantBounds : Prop := ∀ (F : Type) [Field F] [NumberField F],
  ∃ (q : FinitePlace F → Nat.Primes) (n : FinitePlace F → ℕ),
    (∀ w, 0 < n w ∧ (∀ x : ℚ, w (x : F) = ((padicNorm (q w) x : ℚ) : ℝ) ^ n w) ∧
      Ideal.absNorm w.maximalIdeal.asIdeal ≤ (q w : ℕ) ^ n w ∧
      ∀ x : F, w x < 1 → w x ≤ (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹) ∧
    ∀ S : Finset (FinitePlace F), ∑ w ∈ S, (n w * Real.log (q w : ℕ) -
      Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) ≤ Real.log |(discr F : ℝ)|

def NonarchimedeanRankOneDetBound : Prop := ∀ (F : Type) [Field F] (w : AbsoluteValue F ℝ) (n : ℕ)
    (A : Matrix (Fin n) (Fin n) F)
  (ρ g : Fin n → F) (R : ℝ), IsNonarchimedean w → 1 ≤ R → (∀ a k, w (A a k) ≤ 1) →
    (∀ a k, w (ρ a * g k) ≤ R) → w (A + vecMulVec ρ g).det ≤ R

end ArithBounds.RationalHeights.Elimination3
