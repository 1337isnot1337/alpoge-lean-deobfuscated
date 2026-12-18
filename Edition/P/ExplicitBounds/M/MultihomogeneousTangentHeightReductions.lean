/- Reading edition
Defines multihomogeneous systems, normalized coordinates, frame determinants and
specialization conditions, and states the reduction propositions for uniform tangent
determinant height bounds. No reduction is proved in this file. Warning: `GridBoundary`
is the set of non-lead coordinates, `frameRatio` is a ratio plus an offset in `Fin 3`,
`frameLogJacobian2` is a determinant with no logarithm, and the `free` field of
`ImportedModel` is an equivalence, not a freeness statement. Those names are left
unchanged.
-/

import P.ExplicitBounds.L.LogJacobianSpecializationStatements
import P.AdditionalResults.W.WeightedTangentMinorHeightBounds

noncomputable section
namespace ArithBounds.CenteredGaussianCombinations
open StatementData NumberField Height MvPolynomial Module

structure System : Type 1 where
  σ : Type
  ν : Type
  B : Type
  [instFintypeSigma : Fintype σ]
  [instDecEqSigma : DecidableEq σ]
  [instFintypeNu : Fintype ν]
  [instDecEqNu : DecidableEq ν]
  [instFintypeB : Fintype B]
  [instDecEqB : DecidableEq B]
  β : σ ⊕ ν → B
  ρ : ν → MvPolynomial (σ ⊕ ν) ℤ
  homogeneous : ∀ i, ∃ k : B → ℕ, (ρ i).IsWeightedHomogeneous (fun l => Pi.single (β l) 1) k

attribute [instance] System.instFintypeSigma System.instDecEqSigma System.instFintypeNu System.instDecEqNu System.instFintypeB
    System.instDecEqB

namespace System
variable (S : System)

def IsTangentSolution {F : Type} [Field F] (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F) : Prop :=
  (∀ i, aeval x (S.ρ i) = 0) ∧ (Matrix.of fun i j => aeval x (pderiv (.inr j) (S.ρ i))).det ≠ 0 ∧
    (∀ s t, v s (.inl t) = if s = t then 1 else 0) ∧
    ∀ s i, ∑ l, v s l * aeval x (pderiv l (S.ρ i)) = 0

def maximalMinors {F : Type} [Field F] (v : S.σ → S.σ ⊕ S.ν → F) :
    {I : S.σ → S.σ ⊕ S.ν // S.β ∘ I = S.β ∘ Sum.inl} → F :=
  fun I => (Matrix.of fun s t => v s (I.1 t)).det

def heightBudget2 {F : Type} [Field F] [NumberField F] (ε : ℝ) (C : ℕ → ℝ) (x : S.σ ⊕ S.ν → F) : ℝ :=
  ∑ s, Arithmetic4.blockLogHeight S.β x (S.β (.inl s)) + ε * ∑ b, Arithmetic4.blockLogHeight S.β x b +
    C (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def HasSmallPolynomialRelation {F : Type} [Field F] (e : ℕ) (x : S.σ ⊕ S.ν → F) : Prop :=
  ∃ H : MvPolynomial S.σ ℤ, H ≠ 0 ∧ Arithmetic4.Small2 (S.β ∘ Sum.inl) e H ∧ aeval (x ∘ Sum.inl) H = 0

def UniformCoordinateBounds (ε : ℝ) (e : ℕ) (C : ℕ → ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F),
    S.IsTangentSolution x v → S.HasSmallPolynomialRelation e x ∨ logHeight (S.maximalMinors v) ≤ S.heightBudget2 ε C x

def IsLeadSection (lead : S.B → S.σ) : Prop := ∀ s, S.β (.inl (lead (S.β (.inl s)))) = S.β (.inl s)

def isNormalizedAt {F : Type} [Field F] (lead : S.B → S.σ) (x : S.σ ⊕ S.ν → F) : Prop :=
  (∀ s, x (.inl s) ≠ 0) ∧ ∀ s, x (.inl (lead (S.β (.inl s)))) = 1

def HeightBoundOrExceptional (lead : S.B → S.σ) (ε : ℝ) (e : ℕ) (C : ℕ → ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F),
    S.IsTangentSolution x v → S.isNormalizedAt lead x →
      S.HasSmallPolynomialRelation e x ∨ logHeight (S.maximalMinors v) ≤ S.heightBudget2 ε C x

abbrev GridBoundary (lead : S.B → S.σ) : Type := {s : S.σ // lead (S.β (.inl s)) ≠ s}

abbrev Frame : Type := (S.B → S.σ ⊕ S.ν) × (S.σ → S.σ ⊕ S.ν) × (S.σ → Fin 3)

def frameRatio {F : Type} [Field F] (lead : S.B → S.σ) (x : S.σ ⊕ S.ν → F) (k : S.Frame)
    (t : S.GridBoundary lead) : F :=
  x (k.2.1 t) / x (k.1 (S.β (.inl t))) + ((k.2.2 t : ℕ) : F)

def frameLogJacobian2 {F : Type} [Field F] (lead : S.B → S.σ) (x : S.σ ⊕ S.ν → F)
    (v : S.σ → S.σ ⊕ S.ν → F) (k : S.Frame) : F :=
  (Matrix.of fun s t : S.GridBoundary lead =>
    (v s.1 (k.2.1 t) * x (k.1 (S.β (.inl t.1))) - x (k.2.1 t) * v s.1 (k.1 (S.β (.inl t.1)))) /
      x (k.1 (S.β (.inl t.1))) ^ 2 / S.frameRatio lead x k t).det

structure ImportedModel (lead : S.B → S.σ) : Type 1 where
  P : Pair
  X : S.σ ⊕ S.ν → P.K
  zero : ∀ i, aeval X (S.ρ i) = 0
  jacobian : (Matrix.of fun i j => aeval X (pderiv (.inr j) (S.ρ i))).det ≠ 0
  hLeadOne2 : ∀ s, X (.inl (lead (S.β (.inl s)))) = 1
  hLeads : ∀ b, P.x b = 1 ∨ ∃ l, P.x b = X l
  coord : ∀ l, X l = 0 ∨ ∃ b, P.x b = X l
  free : Fin P.n ≃ S.GridBoundary lead
  dual : ∀ j s, P.derivBasis j (X (.inl s)) = if (free j).1 = s then 1 else 0

def ImportedModel.adjoinCoord {S : System} {lead : S.B → S.σ} (M : S.ImportedModel lead) (l : S.σ ⊕ S.ν) :
    Algebra.adjoin ℚ (Set.range M.X) :=
  ⟨M.X l, Algebra.subset_adjoin (Set.mem_range_self l)⟩

def HasModelSpecialisation (lead : S.B → S.σ) : Prop :=
  ∃ (k : ℕ) (M : Fin k → S.ImportedModel lead), ∀ G : (j : Fin k) → Finset (M j).P.K,
    ∃ (e : ℕ) (H : MvPolynomial S.σ ℤ), H ≠ 0 ∧ Arithmetic4.Small2 (S.β ∘ Sum.inl) e H ∧
      ∀ (F : Type) [Field F] [NumberField F] (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F),
        S.IsTangentSolution x v → S.isNormalizedAt lead x → aeval (x ∘ Sum.inl) H ≠ 0 →
        ∃ (j : Fin k) (z : ArithmeticCore.V.RationalPoint2 (M j).P.K F), (∀ g ∈ G j, g ∈ z.A) ∧
          (∀ q : ℚ, (q : (M j).P.K) ∈ z.A) ∧ ∀ l, ∃ h : (M j).X l ∈ z.A, z.φ ⟨_, h⟩ = x l

end System

open ArithBounds.CenteredGaussianCombinations.System

def uniformBoundsImplyWeightedBounds : Prop :=
  (∀ S : System, ∀ ε > (0 : ℝ), ∃ (e : ℕ) (C : ℕ → ℝ), S.UniformCoordinateBounds ε e C) → Arithmetic4.CenteredGaussianCombinations

def normalizationReduction2 : Prop := ∀ (S : System) (ε : ℝ), 0 < ε →
  (∀ lead, S.IsLeadSection lead → ∃ (e : ℕ) (C : ℕ → ℝ), S.HeightBoundOrExceptional lead ε e C) →
    ∃ (e : ℕ) (C : ℕ → ℝ), S.UniformCoordinateBounds ε e C

def _root_.ArithmeticCore.V.CenteredGaussianCombinations.NonPivotCoordsVanish : Prop := ∀ (S : System) (F : Type) [Field F]
    (x : S.σ ⊕ S.ν → F)
    (v : S.σ → S.σ ⊕ S.ν → F),
  S.IsTangentSolution x v → ∀ l, (∀ s, S.β (.inl s) ≠ S.β l) → x l = 0

def FiniteModelCover : Prop := ∀ (S : System) (lead : S.B → S.σ), S.IsLeadSection lead →
  ∃ (k : ℕ) (M : Fin k → S.ImportedModel lead), ∀ (F : Type) [Field F] [NumberField F]
    (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F), S.IsTangentSolution x v → S.isNormalizedAt lead x →
    ∃ (j : Fin k) (φ : Algebra.adjoin ℚ (Set.range (M j).X) →ₐ[ℚ] F),
      ∀ l, φ ((M j).adjoinCoord l) = x l

def genericSpecializationExtension : Prop := ∀ (S : System) (lead : S.B → S.σ), S.IsLeadSection lead →
  ∀ (M : S.ImportedModel lead) (G : Finset M.P.K),
    ∃ (e : ℕ) (H : MvPolynomial S.σ ℤ), H ≠ 0 ∧ Arithmetic4.Small2 (S.β ∘ Sum.inl) e H ∧
      ∀ (F : Type) [Field F] [NumberField F] (φ : Algebra.adjoin ℚ (Set.range M.X) →ₐ[ℚ] F),
        aeval (fun s => φ (M.adjoinCoord (.inl s))) H ≠ 0 →
          ∃ z : ArithmeticCore.V.RationalPoint2 M.P.K F, (∀ g ∈ G, g ∈ z.A) ∧
          (∀ q : ℚ, (q : M.P.K) ∈ z.A) ∧ ∀ l, ∃ h : M.X l ∈ z.A, z.φ ⟨_, h⟩ = φ (M.adjoinCoord l)

def finiteModelSpecializationReduction : Prop := FiniteModelCover → genericSpecializationExtension →
  ∀ (S : System) (lead : S.B → S.σ), S.IsLeadSection lead → S.HasModelSpecialisation lead

def PlacewiseHeightBound : Prop := ∀ (S : System) (lead : S.B → S.σ), S.IsLeadSection lead → ∃ c : ℝ,
  ∀ (F : Type) [Field F] [NumberField F] (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F),
    S.IsTangentSolution x v → S.isNormalizedAt lead x →
    ∃ (a : InfinitePlace F → S.Frame) (b : FinitePlace F → S.Frame),
      (∀ w, S.frameLogJacobian2 lead x v (a w) ≠ 0 ∧ ∀ t, S.frameRatio lead x (a w) t ≠ 0) ∧
      (∀ w, S.frameLogJacobian2 lead x v (b w) ≠ 0 ∧ ∀ t, S.frameRatio lead x (b w) t ≠ 0) ∧
      logHeight (S.maximalMinors v) ≤
        ArithmeticCore.V.localHeightSum (S.frameLogJacobian2 lead x v) (S.frameRatio lead x) a b +
        ∑ s, Arithmetic4.blockLogHeight S.β x (S.β (.inl s)) + c * finrank ℚ F

def BlockHeightBound : Prop := ∀ (ι B F : Type) [Fintype ι] [Fintype B] [DecidableEq B] [Field F]
    [NumberField F] (β : ι → B) (x : ι → F) (m : ℕ) (y : Fin (m + 1) → F),
  y 0 = 1 → (∀ j, y j = 1 ∨ ∃ l, y j = x l) → (∀ l, x l ≠ 0 → ∃ l', β l' = β l ∧ x l' = 1) →
    logHeight y ≤ ∑ b, Arithmetic4.blockLogHeight β x b

end ArithBounds.CenteredGaussianCombinations
