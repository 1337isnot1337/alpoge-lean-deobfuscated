/- Reading edition
Defines integral block splitting of period lattices and statements about torsion
uniformization, algebraic period matrices, balanced uniformizations, theta-null height
bounds, and an explicit constant for the final reduction.
-/

import P.AbelianHeights.M.ModularHypothesisChainStatements
import P.Periods.G.GaloisActionOnThetaValues
import P.AdditionalResults.E.EightfoldUniformizationWithRetraction
import P.AdditionalResults.E.ExplicitRootDiscriminantConstant

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Dual
open AbelianVarietyArithmetic Hypotheses Transcendence.K Torsion5 Jacobian2 diagonalEqualizer diagonalEqualizer.stepFiber NumberField Module Height

def IsIntegralBlockSplit {g : ℕ} (L : AddSubgroup (RatCharSpace (Fin g))) (φ : Fin 8 → RatCharSpace (Fin (8 * g)) →ₗ[ℚ] RatCharSpace (Fin g)) : Prop :=
  ∃ a : Matrix (Fin 4) (Fin 4) ℤ, ∀ b, b ∈ Torsion5.intLattice _ ↔ ∀ i : Fin 4,
    PairsIntegrally L (φ (i.castAdd 4) b) ∧ φ (i.natAdd 4) b - ∑ j, a i j • φ (j.castAdd 4) b ∈ L

def TorsionUniformizationLevel : Prop := ∀ (K M : ComplexSubfield) (A : AbelianVariety3 K) (e : AlgNumbers →+* ℂ) (ε : ℚ → AlgNumbers) (g : ℕ) (X : Ab M e ε (Fin g))
  (π : RatCharSpace (Fin g) →+ Hypotheses.GeometricPoint2 A), TorsionUniformization A X π →
    ∃ W φ l, IsLevelStructure X π W φ l ∧ (∀ γ, FixingAutomorphisms A ε γ → HasCompatibleGaloisLift ε π φ γ) ∧ IsIntegralBlockSplit π.ker φ

def TermModelAlgebraic : Prop := ∀ [Algebra AlgebraicNumbers3 ℂ] (g : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) c ε θ,
  ArithmeticThetaValues (algebraMap AlgebraicNumbers3 ℂ) Ω c ε θ → IsAlgebraicPeriod Ω

def BalancedUniformizationExists : Prop := ∀ [Algebra AlgebraicNumbers3 ℂ] (K M : ComplexSubfield) [NumberField K] (A : AbelianVariety2 K) (ε : ℚ → AlgNumbers) (g : ℕ)
  (X : Ab M (algebraMap AlgebraicNumbers3 ℂ) ε (Fin g)) π, TorsionUniformization (⟨A.toOver, A.grp, A.proper, A.integral⟩ : AbelianVariety3 K) X π →
    ∃ m u, 0 < m ∧ IsThetaUniformization A (algebraMap K AlgebraicNumbers3) X.Ω m u ∧
      ∀ b : RatCharSpace (Fin g), Dual.remaining_condition X.Ω (Sum.elim b.1 b.2) ∈ u.ker ↔ b ∈ π.ker

def ShearedProductLattice : Prop := ∀ (g l : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) (W : Matrix (Fin (8 * g)) (Fin (8 * g)) ℂ)
  (L : AddSubgroup (RatCharSpace (Fin g))) (φ : Fin 8 → RatCharSpace (Fin (8 * g)) →ₗ[ℚ] RatCharSpace (Fin g)) (Λ : AddSubgroup (Fin g → ℂ)),
  CellAssignment Ω → CellAssignment W → EquivariantBasisChanges W Ω φ l → (∀ x : Fin 8 → RatCharSpace (Fin g), ∃ b, ∀ i, φ i b = x i) → IsIntegralBlockSplit L φ →
  (∀ z ∈ Λ, IsComplexStructure Ω 1 z) → (∀ b : RatCharSpace (Fin g), Dual.remaining_condition Ω (Sum.elim b.1 b.2) ∈ Λ ↔ b ∈ L) → ∃ T, isLatticeDualEmbedding Ω Λ W T

def ThetaNullHeightBound : Prop := ∀ (g R : ℕ) (W : Matrix (Fin g) (Fin g) ℂ) (L : Type) [Field L] [NumberField L] (i : L →+* ℂ)
  (y : ThetaCharacteristic g R → L), thetaConstant R W ≠ 0 → isScaledEmbedding i (thetaConstant R W) y →
    ThetaHeightBounded W R (2 * logHeight y / finrank ℚ L)

def finalHeightConstant2 (R : ℕ → ℕ → ℕ) (C : ℕ → ℕ) (g n d : ℕ) : ℕ :=
  let D := FieldOfDefinitionBounds.torsionFieldDegreeBound (g + R g n + d)
  (4 * g + 1) * (D.factorial + FieldOfDefinitionBounds.ramificationConst D) + C (8 * g + n + R g n + D)

def ThetaToHeightReduction : Prop := ThetaAnalyticFacts → TorsionUniformizationLevel → TermModelAlgebraic → BalancedUniformizationExists → ShearedProductLattice → ThetaNullHeightBound →
  ∀ (M₁ R : ℕ → ℕ → ℕ) (C : ℕ → ℕ), Monotone C → (VectorFiltrationSystem.thetaHeightDiscriminantBound2 M₁ fun g n M d => C (g + n + M + d)) →
    (∀ g n, 0 < R g n ∧ 8 ∣ R g n ∧ M₁ (8 * g) n ∣ R g n) → ThetaHeightBoundForAbelian R (finalHeightConstant2 R C)

end ArithmeticCore.AbelianHeights2.Dual
