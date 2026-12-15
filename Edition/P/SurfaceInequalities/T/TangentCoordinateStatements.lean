/- Reading edition
Defines width conditions on coordinates relative to polynomial sets, statements producing
tangent coordinates with small heights over number fields and the algebraic closure, and
small cover polynomial statements with reductions.
-/

import P.SurfaceInequalities.C.CoreBoundStatements
import P.SurfaceInequalities.C.ChartDerivationReductionStatement

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.TangentFrame

open Module NumberField Coordinates4 MvPolynomial
open scoped Classical

section

variable {k : Type} [Field k] {s r : ℕ} (b : Fin s → k) (u : Fin r → Fin s → k)

def IsAdmissible9 (A : Finset (MvPolynomial (Fin s) ℤ)) (Z : ∀ n, Finset (MvPolynomial (Fin n) ℤ)) : Prop :=
  (∀ a, ∀ p ∈ A, aeval b p = 0 → ∑ i, u a i * evalPartialDeriv2 b p i = 0) ∧
    ∀ n ≤ s, ∀ T : Fin n → Fin s, (∃ p ∈ Z n, aeval (b ∘ T) p = 0) ∨ LinearIndependent k fun t a => u a (T t)

end

def NumberFieldTangentCoords : Prop := ∀ (d s : ℕ) (A : Finset (MvPolynomial (Fin s) ℤ)) (ε : ℝ), 0 < ε →
  ∃ Z : ∀ n, Finset (MvPolynomial (Fin n) ℤ), (∀ n, 0 ∉ Z n) ∧ ∀ (E : Type) [Field E] [NumberField E] (b : Fin s → E),
    finrank ℚ E ≤ d → Function.Injective b → (∀ i, b i ≠ 0) → ∃ (r : ℕ) (u : Fin r → Fin s → E), IsAdmissible9 b u A Z ∧
      (∀ (φ : E →+* E) i j, φ (b i) = b j → ∀ a, φ (u a i) = u a j) ∧
      (∀ v : InfinitePlace E, HasBoundedRatiosAndSlopes v b u (ε * (∑ i, Height.logHeight₁ (b i) + 1))) ∧
      ∀ (w : FinitePlace E) (p : ℕ), p.Prime → w p < 1 → AuxiliaryParameters2 w b u p
def TangentFrameFieldReduction : Prop := ChartDerivationReduction → NumberFieldTangentCoords

def AdmissibleTangentCoords : Prop := ∀ (d s : ℕ) (A : Finset (MvPolynomial (Fin s) ℤ)) (ε : ℝ), 0 < ε →
  ∃ Z : ∀ n, Finset (MvPolynomial (Fin n) ℤ), (∀ n, 0 ∉ Z n) ∧ ForallNumberField fun F _ _ _ => finrank ℚ F ≤ d →
    ∀ b : Fin s → Qbar, PointBounds2 F b → ∃ (r : ℕ) (u : Fin r → Fin s → Qbar), IsAdmissible9 b u A Z ∧
      AdmissibleCoords F b u (ε * (ht b + 1))
def SplitRectangleBound : Prop := PlaceProperties → UniformRepresentability → NumberFieldTangentCoords → AdmissibleTangentCoords

def SmallCoverPolynomials : Prop := ∀ (d s : ℕ) (ε : ℝ), 0 < ε → ∃ P : Finset (Σ n, Fin n → MvPolynomial (Fin s) ℤ),
  ForallNumberField fun F _ _ _ => finrank ℚ F ≤ d → ∀ b : Fin s → Qbar, PointBounds2 F b →
    ∃ p ∈ P, ∃ (r : ℕ) (u : Fin r → Fin s → Qbar), IsRegularLocalData p.2 b u ∧ AdmissibleCoords F b u (ε * (ht b + 1))
def SmallCoverReduction : Prop := AdmissibleTangentCoords → LocalCharacterization → CoordinateConditions → SmallCoverPolynomials

def FixedFieldPreperiodicBoundReduction : Prop := PlaceProperties → SmallCoverPolynomials → MainInputs2 → Core → UniformAuxiliaryEstimates → UniformPlaneHeightEstimate

end ArithmeticCore.BogomolovMiyaokaYauTheory.TangentFrame
