/- Reading edition
Defines the propositions used in a filtration argument for a Miyaoka–Yau type inequality,
including index bounds, quadratic defect bounds, slope filtrations, and the implications
linking them.
-/

import P.SurfaceInequalities.A.AbstractSubmoduleIntersectionInequality

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.AuxiliaryCoordinates2

open Module

def ForallSetups (p : ∀ (K W N : Type) [Field K] [AddCommGroup W] [Module K W] [AddCommGroup N] [Module ℚ N],
    IntersectionData K W N → Prop) : Prop := ∀ (K W N : Type) [Field K] [AddCommGroup W] [Module K W] [AddCommGroup N]
  [Module ℚ N] (Z : IntersectionData K W N), Z.BoxEstimates → p K W N Z

variable {K W N : Type} [Field K] [AddCommGroup W] [Module K W] [AddCommGroup N] [Module ℚ N] (Z : IntersectionData K W N)

def degreeDifference (s : ℝ) (A A' : Submodule K W) : ℝ := Z.B Z.H (Z.c A' - Z.c A) + s * Z.B Z.f (Z.c A' - Z.c A)

noncomputable def discriminantDefect (A A' : Submodule K W) : ℝ :=
  rankDifference A A' * (Z.ch A' - Z.ch A) - Z.B (Z.c A' - Z.c A) (Z.c A' - Z.c A)

def q (D : N) : ℝ := Z.B Z.H D ^ 2 - Z.B Z.H Z.H * Z.B D D

def IndexInequalities : Prop := ForallSetups fun _ _ N _ _ _ _ _ Z => 0 < Z.B Z.f Z.H ∧
  (∀ s : ℝ, 0 ≤ s → ∀ D, (Z.B Z.H Z.H + 2 * s * Z.B Z.f Z.H) * Z.B D D ≤ (Z.B Z.H D + s * Z.B Z.f D) ^ 2) ∧
  (∀ P D, 0 < Z.B P P → 0 < Z.B Z.f P → 0 < Z.B D D → 0 ≤ Z.B P D → 0 < Z.B Z.f D) ∧
  ∀ (m : ℕ) (D : Fin m → N) (b : Fin m → ℝ), (∀ i, 0 ≤ b i ∧ q Z (D i) ≤ b i ^ 2) → q Z (∑ i, D i) ≤ (∑ i, b i) ^ 2

def InductiveDefectBound : Prop := ForallSetups fun _ _ _ _ _ _ _ _ Z => ∀ r : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ s δ : ℝ, 0 ≤ s → 0 ≤ δ → ∀ A A', A ≤ A' →
  rankDifference A A' ≤ r → (∀ A'', A ≤ A'' → A'' ≤ A' → rankDifference A A' * degreeDifference Z s A A'' ≤ rankDifference A A'' * degreeDifference Z s A A' + δ) →
    (Z.B Z.H Z.H + 2 * s * Z.B Z.f Z.H) * discriminantDefect Z A A' ≤ C * δ ^ 2

def ApproximateFiltrationExists : Prop := ForallSetups fun _ _ _ _ _ _ _ _ Z => ∀ A, A ≠ ⊤ → ∀ η : ℝ, 0 < η → ∃ (A₁ : Submodule _ _) (μ : ℝ), A < A₁ ∧
  degreeDifference Z 0 A A₁ = μ * rankDifference A A₁ ∧ -η ≤ μ ∧ (∀ A'', A ≤ A'' → degreeDifference Z 0 A A'' ≤ (μ + η) * rankDifference A A'') ∧
  (∀ A'', A₁ ≤ A'' → degreeDifference Z 0 A₁ A'' ≤ (μ + η) * rankDifference A₁ A'') ∧ Z.B Z.H Z.H * discriminantDefect Z A A₁ ≤ η

def SlopeBoundProperty : Prop := ForallSetups fun _ _ _ _ _ _ _ _ Z => ∀ (A : Submodule _ _) (a : ℝ),
  (∀ A'', A ≤ A'' → degreeDifference Z 0 A A'' ≤ a * rankDifference A A'') → Z.B Z.H Z.H * (Z.ch ⊤ - Z.ch A) ≤ a * degreeDifference Z 0 A ⊤

def HasBoundedFibers : Prop := ForallSetups fun K W _ _ _ _ _ _ Z => ∀ (Q : Submodule K W) (a : ℝ), finrank K Q = 2 → ∃ C : ℝ, 0 < C ∧
  ∀ X, 0 ≤ Z.B X X → |Z.B Z.H X| ≤ a → ∀ m : ℕ, 0 < m → ∀ l : Fin m → Submodule K W,
    (∀ i, l i ≤ Q ∧ finrank K (l i) = 1) → ∀ E, E = (m : ℚ)⁻¹ • ∑ i, Z.c (l i) - (1 / 2 : ℚ) • Z.c Q + X → Z.Vojta E →
      -C ≤ Z.B E E ∧ Z.B Z.H E ≤ C

def RankTwoQuadraticEstimate : Prop := ForallSetups fun K W _ _ _ _ _ _ Z => ∀ Q : Submodule K W, finrank K Q = 2 → 0 < Z.B (Z.c Q) (Z.c Q) →
  0 ≤ Z.B Z.H (Z.c Q) → 3 * Z.ch Q ≤ Z.B (Z.c Q) (Z.c Q)

def IndexTheoremStatement : Prop := IndexInequalities
def IndexToDefectBound : Prop := IndexInequalities → InductiveDefectBound
def DefectBoundImpliesFiltration : Prop := InductiveDefectBound → ApproximateFiltrationExists
def SlopeBoundReduction : Prop := IndexInequalities → ApproximateFiltrationExists → SlopeBoundProperty
def FiberBoundReduction : Prop := IndexInequalities → HasBoundedFibers
def BogomolovReduction : Prop := IndexInequalities → HasBoundedFibers → RankTwoQuadraticEstimate
def MainReduction2 : Prop := IndexInequalities → ApproximateFiltrationExists → SlopeBoundProperty → RankTwoQuadraticEstimate → TopCharacteristicQuadraticBound

end ArithmeticCore.BogomolovMiyaokaYauTheory.AuxiliaryCoordinates2
