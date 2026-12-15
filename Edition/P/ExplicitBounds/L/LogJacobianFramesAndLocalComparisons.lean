/- Reading edition
Defines finite families of frames with nonzero logarithmic Jacobians, normalized point
heights and evaluation sequences, and states comparison bounds for local sums.
-/

import P.ExplicitBounds.L.LogJacobianSpecializationStatements

section

noncomputable section
namespace ArithBounds.PeriodBounds
open NumberField Height Module StatementData MvPolynomial

structure NondegenerateLogFrames (P : Pair) : Type 1 where
  B : Type
  [fintype : Fintype B]
  u : B → Fin P.n → P.K
  ne_zero : ∀ β i, u β i ≠ 0
  evalNeZero2 : ∀ β, P.logWronskian (u β) ≠ 0

attribute [instance] NondegenerateLogFrames.fintype

def normalizedPointHeight (P : Pair) {F : Type} [Field F] [NumberField F] (z : ArithmeticCore.V.RationalPoint2 P.K F) : ℝ :=
  logHeight (fun i => z.val (P.x i)) / finrank ℚ F

namespace NondegenerateLogFrames
variable {P : Pair} (𝒰 : NondegenerateLogFrames P)

abbrev CoordinateIndex2 : Type := Fin (P.M + 1) ⊕ (𝒰.B × Fin P.n) ⊕ 𝒰.B

def coordinate3 : 𝒰.CoordinateIndex2 → P.K :=
  Sum.elim P.x (Sum.elim (fun q => 𝒰.u q.1 q.2) fun β => P.logWronskian (𝒰.u β))

end NondegenerateLogFrames

def CoordinateHeightLeLogHeight : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (M : ℕ) (y : Fin (M + 1) → F), y 0 = 1 →
    ∀ i, logHeight₁ (y i) ≤ logHeight y

def LocalSumLeSumLogHeights : Prop :=
  ∀ (F B τ : Type) [Field F] [NumberField F] [Fintype B] (j : B → F) (u : B → τ → F)
    (a : InfinitePlace F → B) (b : FinitePlace F → B),
      ArithmeticCore.V.localHeightSum j u a b ≤ ∑ β, logHeight₁ (j β)

def LocalSumComparison : Prop :=
  ∀ (F B B' τ τ' η : Type) [Field F] [NumberField F] [Finite B] [Finite B'] [Finite τ]
    [Fintype η] (j : B → F) (u : B → τ → F) (j' : B' → F) (u' : B' → τ' → F) (y : η → F) (ψ : F)
    (N : ℕ), ψ ≠ 0 → (∀ β, j β ≠ 0) → (∀ β i, u β i ≠ 0) →
    (∀ (w : AbsoluteValue F ℝ) (μ : ℝ), 1 ≤ μ → (∀ k, w (y k) ≤ μ) → ∀ β, ∃ β',
      (∀ i', ∃ i, u' β' i' = u β i) ∧ w (ψ * j β) ≤ N * μ * w (j' β') ∧
        (IsNonarchimedean w → w (ψ * j β) ≤ μ * w (j' β'))) →
    ∀ a b, ∃ a' b', ArithmeticCore.V.localHeightSum j u a b ≤
      ArithmeticCore.V.localHeightSum j' u' a' b' + finrank ℚ F * (N + ∑ k, ht (y k))

def EliminationIdealIsEvalKernel {γ σ K : Type} [CommRing K] (I : Ideal (MvPolynomial (γ ⊕ σ) ℤ)) (e : σ → K) : Prop :=
  ∀ f : MvPolynomial σ ℤ, rename Sum.inr f ∈ I ↔ aeval e f = 0

end ArithBounds.PeriodBounds
