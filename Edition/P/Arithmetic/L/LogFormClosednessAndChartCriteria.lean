/- Reading edition
Formulates algebraic and analytic criteria for closedness of logarithmic forms using dual
derivations, residue fields, complex charts and transformation laws for determinant
expressions.
-/

import P.Arithmetic.L.LogPluriformsAndIndependentRatios
import P.Arithmetic.C.ComplexChartIntegrationAndVanishing
import P.Arithmetic.L.LocalRingsOfAffineCharts

noncomputable section

open MvPolynomial ArithmeticCore.V.SchemeSetting2 ArithmeticCore.PluriformRegularity

namespace ArithmeticCore.imports

variable {L K : Type} [Field L] [Field K] [Algebra L K] {t p n : ℕ}

def wedgeEvaluation (D : Fin (p + 1) → Derivation L K K) (c : Fin t → K) (y : Fin t → Fin p → K) (r : K) : K :=
  ∑ a, c a * jacobianDet7 D (Fin.cons r (y a))

def wedgeDerivativeEvaluation (D : Fin (p + 1) → Derivation L K K) (c : Fin t → K) (y : Fin t → Fin p → K) : K :=
  ∑ a, jacobianDet7 D (Fin.cons (c a) (y a))

def IsGlobalLogForm (ω : ⋀[K]^p Ω[K⁄L]) : Prop := ∀ O : ValuationSubring K, (∀ a : L, algebraMap L K a ∈ O) → IsLogForm2 O ω

def HasValueAt2 (X : ImportedModel L K) (r : K) (y : Fin (X.M + 1) → L) (v : L) : Prop :=
  ∃ (G H : MvPolynomial (Fin (X.M + 1)) L) (e : ℕ), G.IsHomogeneous e ∧ H.IsHomogeneous e ∧ aeval y H ≠ 0 ∧
    r = aeval X.x G / aeval X.x H ∧ v = aeval y G / aeval y H

def modelWithLocalDifferentialGenerators : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (n : ℕ) (T : Finset K),
  Nonempty (ImportedModel L K) → HasTrdeg2 L K n → ∃ X : ImportedModel L K, IsSmoothModel X ∧ ∀ b (q : PrimeSpectrum (X.chart2 b)),
    q.asIdeal.IsMaximal → ∃ z : Fin n → K, (∀ i, z i ∈ X.localRing2 b q) ∧
      (∀ w ∈ X.localRing2 b q, ∃ c : Fin n → K, (∀ i, c i ∈ X.localRing2 b q) ∧
        KaehlerDifferential.D L K w = ∑ i, c i • KaehlerDifferential.D L K (z i)) ∧
      ∀ O : ValuationSubring K, X.localRing2 b q ⊆ O → (∀ i, O.valuation (z i) = 1) → ∀ a ∈ T, a ∈ O

def ProjectiveChartBounds : Prop := ∀ (K : Type) [Field K] [Algebra ℂ K] (X : ImportedModel ℂ K) (n : ℕ), HasTrdeg2 ℂ K n → IsSmoothModel X →
  ∃ (s r : ℕ) (G : Fin s → MvPolynomial (Fin (X.M + 1)) ℂ), n + 1 + r = X.M + 1 ∧ (∀ j, ∃ e, (G j).IsHomogeneous e) ∧
    (∀ y, IsProjectivePoint X y ↔ y ≠ 0 ∧ ∀ j, eval y (G j) = 0) ∧ ∀ y, IsProjectivePoint X y → ∃ μ : Fin r → Fin s,
      LinearIndependent ℂ (fun a i => eval y (pderiv i (G (μ a)))) ∧
        ∃ h, eval y h ≠ 0 ∧ ∀ j, h * G j ∈ Ideal.span (Set.range fun a => G (μ a))

def WedgeRepresentationAndExtensionality : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (p : ℕ),
  (∀ ω : ⋀[K]^p Ω[K⁄L], ∃ (t : ℕ) (c : Fin t → K) (y : _), ω = wedgeSum L c y) ∧ ∀ (t t' : ℕ) (c : Fin t → K)
    (y : Fin t → Fin p → K) (c' : Fin t' → K) (y' : Fin t' → Fin p → K),
    (wedgeSum L c y = wedgeSum L c' y' → ∀ D : Fin p → Derivation L K K, ∑ a, c a * jacobianDet7 D (y a) = ∑ a, c' a * jacobianDet7 D (y' a)) ∧
    ∀ (n : ℕ) (D : Fin n → Derivation L K K) (z : Fin n → K), IsDualDifferentialBasis D z → (∀ J : Fin p → Fin n, Function.Injective J →
      ∑ a, c a * jacobianDet7 (D ∘ J) (y a) = ∑ a, c' a * jacobianDet7 (D ∘ J) (y' a)) → wedgeSum L c y = wedgeSum L c' y'

def Dual : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (n : ℕ) (z : Fin n → K),
  (IsTranscendenceBasis L z → ∃ D : Fin n → Derivation L K K, IsDualDifferentialBasis D z) ∧ ∀ (X : ImportedModel L K) b
    (q : PrimeSpectrum (X.chart2 b)), HasTrdeg2 L K n → (∀ w ∈ X.localRing2 b q, ∃ c : Fin n → K,
      (∀ i, c i ∈ X.localRing2 b q) ∧ KaehlerDifferential.D L K w = ∑ i, c i • KaehlerDifferential.D L K (z i)) →
      ∃ D : Fin n → Derivation L K K, IsDualDifferentialBasis D z ∧ ∀ p ≤ q, ∀ i, ∀ w ∈ X.localRing2 b p, D i w ∈ X.localRing2 b p

def wedgeEvaluationChangeOfBasis : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (p t : ℕ)
  (D : Fin (p + 1) → Derivation L K K) (c : Fin t → K) (y : Fin t → Fin p → K) (r : K),
  (∀ (t' : ℕ) (c' : Fin t' → K) (y' : _), wedgeSum L c y = wedgeSum L c' y' → wedgeEvaluation D c y r = wedgeEvaluation D c' y' r) ∧
  ∀ (D' : Fin (p + 1) → Derivation L K K) (z : Fin (p + 1) → K), IsDualDifferentialBasis D' z →
    wedgeEvaluation D' c y r = ∑ l, D' l r * wedgeEvaluation D' c y (z l) ∧ wedgeEvaluation D c y r = jacobianDet7 D z * wedgeEvaluation D' c y r ∧
      wedgeDerivativeEvaluation D c y = jacobianDet7 D z * wedgeDerivativeEvaluation D' c y

def wedgeDivergenceIdentity : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] (p t : ℕ) (D : Fin (p + 1) → Derivation L K K)
  (z : Fin (p + 1) → K) (c : Fin t → K) (y : Fin t → Fin p → K), IsDualDifferentialBasis D z →
    ∑ l, D l (wedgeEvaluation D c y (z l)) = wedgeDerivativeEvaluation D c y

def WedgeEqualityUnderFieldMap : Prop := ∀ (L K L' K' : Type) [Field L] [Field K] [Algebra L K] [Field L'] [Field K'] [Algebra L' K']
  (φ : K →+* K') (p t t' : ℕ) (c : Fin t → K) (y : Fin t → Fin p → K) (c' : Fin t' → K) (y' : Fin t' → Fin p → K),
  (∀ a : L, φ (algebraMap L K a) ∈ Set.range (algebraMap L' K')) → wedgeSum L c y = wedgeSum L c' y' →
    wedgeSum L' (φ ∘ c) (fun a => φ ∘ y a) = wedgeSum L' (φ ∘ c') fun a => φ ∘ y' a

def DualDerivationChainRule : Prop := ∀ (L K L' K' : Type) [Field L] [Field K] [Algebra L K] [Field L'] [Field K'] [Algebra L' K']
  (φ : K →+* K') (n : ℕ) (D : Fin n → Derivation L K K) (z : Fin n → K) (D' : Derivation L' K' K') (w : K),
  (∀ a : L, φ (algebraMap L K a) ∈ Set.range (algebraMap L' K')) → IsDualDifferentialBasis D z → D' (φ w) = ∑ i, φ (D i w) * D' (φ (z i))

def IntermediateFieldComplexEmbedding : Prop := ∀ (L K : Type) [Field L] [Algebra L ℂ] [Field K] [Algebra L K] (E : IntermediateField L K),
  Nonempty (ImportedModel L K) → Nonempty (E →+* ℂ)

def ComplexBaseChangeWithTranscendenceBasis : Prop := ∀ (L K : Type) [Field L] [Algebra L ℂ] [Field K] [Algebra L K] (n : ℕ) (τ : Fin n → K),
  Nonempty (ImportedModel L K) → IsTranscendenceBasis L τ → ∃ (K' : Type) (_ : Field K') (_ : Algebra ℂ K') (φ : K →+* K'),
    (∀ a : L, φ (algebraMap L K a) = algebraMap ℂ K' (algebraMap L ℂ a)) ∧ Nonempty (ImportedModel ℂ K') ∧
      IsTranscendenceBasis ℂ (φ ∘ τ)

def logFormEvaluationIntegrality : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (p t : ℕ) (O : ValuationSubring K)
  (D : Fin (p + 1) → Derivation L K K) (z : Fin (p + 1) → K) (c : Fin t → K) (y : Fin t → Fin p → K) (i : Fin (p + 1)),
  IsDualDifferentialBasis D z → (∀ a, ∀ w ∈ O, D a w ∈ O) → IsDiscreteUniformizer O (z i) → IsLogForm2 O (wedgeSum L c y) →
    wedgeEvaluation D c y (z i) ∈ O ∧ ∀ l, z i * wedgeEvaluation D c y (z l) ∈ O

def LogFormUniformizerDecomposition : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] (p : ℕ) (O O' : ValuationSubring K) (π : K)
  (ω : ⋀[K]^(p + 1) Ω[K⁄L]), IsDiscreteUniformizer O π → IsLogForm2 O' ω → ∃ (t t' : ℕ) (g : Fin t → K) (u : Fin t → Fin p → K)
    (g' : Fin t' → K) (u' : Fin t' → Fin (p + 1) → K), (∀ a, g a ∈ O' ∧ ∀ i, O.valuation (u a i) = 1) ∧
      (∀ a, g' a ∈ O' ∧ ∀ i, O.valuation (u' a i) = 1) ∧ ω = wedgeSum L (fun a => g a / (π * ∏ i, u a i))
        (fun a => Fin.cons π (u a)) + wedgeSum L (fun a => g' a / ∏ i, u' a i) u'

def residueFieldDualDerivations : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : ImportedModel L K) (n : ℕ)
  (O : ValuationSubring K) (D : Fin (n + 1) → Derivation L K K) (z : Fin (n + 1) → O) (i : Fin (n + 1))
  (hD : ∀ a, ∀ w ∈ O, D a w ∈ O), HasTrdeg2 L K (n + 1) → IsModelCenter X O → IsDualDifferentialBasis D (fun l => (z l : K)) →
  IsUniformizer3 O (z i) → ∃ (κ : Type) (_ : Field κ) (_ : Algebra L κ) (φ : O →+* κ) (D' : Fin n → Derivation L κ κ),
    Function.Surjective φ ∧ (∀ w, φ w = 0 ↔ O.valuation (w : K) < 1) ∧
    (∀ (a : L) h, φ ⟨algebraMap L K a, h⟩ = algebraMap L κ a) ∧ Nonempty (ImportedModel L κ) ∧ HasTrdeg2 L κ n ∧
    IsDualDifferentialBasis D' (fun a => φ (z (i.succAbove a))) ∧ ∀ a (w : O), D' a (φ w) = φ ⟨D (i.succAbove a) w, hD _ _ w.2⟩

def logFormClosedInDegree (p : ℕ) : Prop := ∀ (K : Type) [Field K] [Algebra ℂ K] (t : ℕ) (c : Fin t → K) (y : Fin t → Fin p → K)
  (D : Fin (p + 1) → Derivation ℂ K K) (z : Fin (p + 1) → K), Nonempty (ImportedModel ℂ K) → HasTrdeg2 ℂ K (p + 1) →
    IsGlobalLogForm (wedgeSum ℂ c y) → IsDualDifferentialBasis D z → wedgeDerivativeEvaluation D c y = 0

def WedgeDerivativeIntegralityOfClosedness : Prop := ∀ (K : Type) [Field K] [Algebra ℂ K] (X : ImportedModel ℂ K) (p t : ℕ) (O : ValuationSubring K)
  (D : Fin (p + 2) → Derivation ℂ K K) (z : Fin (p + 2) → K) (c : Fin t → K) (y : Fin t → Fin (p + 1) → K)
  (i : Fin (p + 2)), logFormClosedInDegree p → HasTrdeg2 ℂ K (p + 2) → IsModelCenter X O → IsDualDifferentialBasis D z → (∀ l, z l ∈ O) →
    (∀ a, ∀ w ∈ O, D a w ∈ O) → IsUniformizer3 O (z i) → IsGlobalLogForm (wedgeSum ℂ c y) → wedgeDerivativeEvaluation D c y ∈ O

def HasLocalIntegralWedgeEvaluations (X : ImportedModel L K) (c : Fin t → K) (y : Fin t → Fin p → K) : Prop :=
  ∀ b (q : PrimeSpectrum (X.chart2 b)), q.asIdeal.IsMaximal → ∃ (z : Fin (p + 1) → K) (D : _), IsDualDifferentialBasis (L := L) D z ∧
    (∀ l, z l ∈ X.localRing2 b q ∧ ∀ w ∈ X.localRing2 b q, D l w ∈ X.localRing2 b q) ∧ wedgeDerivativeEvaluation D c y ∈ X.localRing2 b q ∧
      ∀ l, wedgeEvaluation D c y (z l) * ∏ i ∈ Finset.univ.erase l, z i ∈ X.localRing2 b q

def Bounded2 : Prop := ∀ (K : Type) [Field K] [Algebra ℂ K] (p t : ℕ) (c : Fin t → K) (y : Fin t → Fin p → K),
  (∀ p', p = p' + 1 → logFormClosedInDegree p') → Nonempty (ImportedModel ℂ K) → HasTrdeg2 ℂ K (p + 1) → IsGlobalLogForm (wedgeSum ℂ c y) →
    ∃ X : ImportedModel ℂ K, IsSmoothModel X ∧ HasLocalIntegralWedgeEvaluations X c y

def PointEvaluationViaLocalRing : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] (X : ImportedModel L K) (y : Fin (X.M + 1) → L) b,
  IsProjectivePoint X y → y b ≠ 0 → ∃ (q : PrimeSpectrum (X.chart2 b)) (ev : compare_of_coordinate_dependence q →ₐ[L] L), q.asIdeal.IsMaximal ∧
    ∀ r v, HasValueAt2 X r y v ↔ ∃ h : r ∈ compare_of_coordinate_dependence q, ev ⟨r, h⟩ = v

def InfiniteDepthScaling : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] (X : ImportedModel L K) (y : Fin (X.M + 1) → L) (c : L),
  c ≠ 0 → (IsProjectivePoint X y → IsProjectivePoint X (c • y)) ∧ ∀ r v, HasValueAt2 X r y v → HasValueAt2 X r (c • y) v

def complexPointDensityAndEvaluation : Prop := ∀ (K : Type) [Field K] [Algebra ℂ K] (X : ImportedModel ℂ K),
  (∀ (G : MvPolynomial (Fin (X.M + 1)) ℂ) (e : ℕ), G.IsHomogeneous e → (∀ y, IsProjectivePoint X y → aeval y G = 0) →
    aeval X.x G = 0) ∧ ∀ T : Finset K, ∃ y, IsProjectivePoint X y ∧ ∀ r ∈ T, ∃ v, HasValueAt2 X r y v

structure IsComplexCoordinateChart [Algebra ℂ K] (X : ImportedModel ℂ K) (b : Fin (X.M + 1)) (D : Fin n → Derivation ℂ K K) (z : Fin n → K)
    (U : Set (Fin n → ℂ)) (W : Set (Fin (X.M + 1) → ℂ)) (ψ : (Fin n → ℂ) → Fin (X.M + 1) → ℂ) : Prop where
  dual : IsDualDifferentialBasis D z
  isOpen : IsOpen U ∧ IsOpen W
  smooth : ContDiffOn ℂ 1 ψ U
  point : ∀ w ∈ U, IsProjectivePoint X (ψ w) ∧ ψ w b = 1 ∧ ψ w ∈ W
  surjective3 : ∀ y ∈ W, IsProjectivePoint X y → y b = 1 → ∃ w ∈ U, ψ w = y
  compact : ∀ C ⊆ W, IsCompact C → IsCompact {w ∈ U | ψ w ∈ C}
  value : ∀ w ∈ U, ∀ i, HasValueAt2 X (z i) (ψ w) (w i)
  deriv : ∀ w ∈ U, ∀ i l, HasValueAt2 X (D i (X.x l / X.x b)) (ψ w) (fderiv ℂ ψ w (Pi.single i 1) l)

def ComplexCoordinateChartExistence : Prop := ∀ (K : Type) [Field K] [Algebra ℂ K] (X : ImportedModel ℂ K) (n : ℕ) b (y : Fin (X.M + 1) → ℂ)
  (D : Fin n → Derivation ℂ K K) (z : Fin n → K) (T : Finset K), HasTrdeg2 ℂ K n → IsSmoothModel X → IsProjectivePoint X y →
  y b = 1 → IsDualDifferentialBasis D z → (∀ i, ∃ v, HasValueAt2 X (z i) y v) → (∀ i l, ∃ v, HasValueAt2 X (D i (X.x l / X.x b)) y v) →
  (∀ r ∈ T, ∃ v, HasValueAt2 X r y v) →
    ∃ U W ψ, IsComplexCoordinateChart X b D z U W ψ ∧ y ∈ W ∧ ∀ r ∈ T, ∀ w ∈ U, ∃ v, HasValueAt2 X r (ψ w) v

def chartEvaluationDerivative : Prop := ∀ (K : Type) [Field K] [Algebra ℂ K] (X : ImportedModel ℂ K) (n : ℕ) b (D : Fin n → Derivation ℂ K K)
  (z : Fin n → K) U W ψ (S : Set (Fin n → ℂ)) (r : K) (g : (Fin n → ℂ) → ℂ), IsComplexCoordinateChart X b D z U W ψ → IsOpen S → S ⊆ U →
  (∀ w ∈ S, HasValueAt2 X r (ψ w) (g w)) →
    ContDiffOn ℂ 1 g S ∧ ∀ w ∈ S, ∀ i, HasValueAt2 X (D i r) (ψ w) (fderiv ℂ g w (Pi.single i 1))

def ChartTransitionDifferentiability : Prop := ∀ (K : Type) [Field K] [Algebra ℂ K] (X : ImportedModel ℂ K) (n : ℕ) b b'
  (D D' : Fin n → Derivation ℂ K K) (z z' : Fin n → K) U U' W W' ψ ψ', IsComplexCoordinateChart X b D z U W ψ →
  IsComplexCoordinateChart X b' D' z' U' W' ψ' → IsOpen {w ∈ U | ψ w b' ≠ 0 ∧ (ψ w b')⁻¹ • ψ w ∈ W'} ∧
    ∃ T : (Fin n → ℂ) → Fin n → ℂ, ∀ w ∈ U, ψ w b' ≠ 0 → (ψ w b')⁻¹ • ψ w ∈ W' → T w ∈ U' ∧
      ψ' (T w) = (ψ w b')⁻¹ • ψ w ∧ DifferentiableAt ℂ T w ∧ HasValueAt2 X (jacobianDet7 D z') (ψ w) (fderiv ℂ T w).det ∧
        ∀ i l, HasValueAt2 X (D i (z' l)) (ψ w) (fderiv ℂ T w (Pi.single i 1) l)

def chartDivergenceIdentity : Prop := ∀ (K : Type) [Field K] [Algebra ℂ K] (X : ImportedModel ℂ K) (p t : ℕ) b
  (D : Fin (p + 1) → Derivation ℂ K K) (z : Fin (p + 1) → K) U W ψ (c : Fin t → K) (y : Fin t → Fin p → K)
  (h : ℂ) (g : Fin (p + 1) → (Fin (p + 1) → ℂ) → ℂ), IsComplexCoordinateChart X b D z U W ψ →
  (∀ l, ∀ w ∈ U, HasValueAt2 X (wedgeEvaluation D c y (z l) * ∏ i ∈ Finset.univ.erase l, z i) (ψ w) (g l w)) → ∀ w ∈ U,
    HasValueAt2 X (wedgeDerivativeEvaluation D c y) (ψ w) h → (∀ l, w l ≠ 0) → ∑ l, fderiv ℂ (g l) w (Pi.single l 1) / prodExcept l w = h

def evaluatedChangeOfCoordinates : Prop := ∀ (K : Type) [Field K] [Algebra ℂ K] (X : ImportedModel ℂ K) (p t : ℕ) (P : Fin (X.M + 1) → ℂ)
  (D D' : Fin (p + 1) → Derivation ℂ K K) (z z' : Fin (p + 1) → K) (c : Fin t → K) (y : Fin t → Fin p → K)
  (w w' g g' : Fin (p + 1) → ℂ) (h h' δ : ℂ) (A : Fin (p + 1) → Fin (p + 1) → ℂ), IsProjectivePoint X P → IsDualDifferentialBasis D z →
  IsDualDifferentialBasis D' z' → (∀ l, HasValueAt2 X (z l) P (w l) ∧ HasValueAt2 X (z' l) P (w' l) ∧
    HasValueAt2 X (wedgeEvaluation D c y (z l) * ∏ i ∈ Finset.univ.erase l, z i) P (g l) ∧
    HasValueAt2 X (wedgeEvaluation D' c y (z' l) * ∏ i ∈ Finset.univ.erase l, z' i) P (g' l) ∧ ∀ i, HasValueAt2 X (D i (z' l)) P (A i l)) →
  HasValueAt2 X (wedgeDerivativeEvaluation D c y) P h → HasValueAt2 X (wedgeDerivativeEvaluation D' c y) P h' → HasValueAt2 X (jacobianDet7 D z') P δ → h = δ * h' ∧
    ((∀ l, w l ≠ 0 ∧ w' l ≠ 0) → ∀ l, ∑ i, g i / prodExcept i w * A i l = δ * (g' l / prodExcept l w'))

def vanishingOfLocalChartBounds : Prop := ∀ (K : Type) [Field K] [Algebra ℂ K] (X : ImportedModel ℂ K) (p t : ℕ) (c : Fin t → K)
  (y : Fin t → Fin p → K) (D : Fin (p + 1) → Derivation ℂ K K), HasTrdeg2 ℂ K (p + 1) → IsSmoothModel X → HasLocalIntegralWedgeEvaluations X c y →
    wedgeDerivativeEvaluation D c y = 0

def LogFormClosedInAllDegrees : Prop := ∀ p, logFormClosedInDegree p

def LogPluriFormRootDecomposition : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] (p m : ℕ) (O : ValuationSubring K)
  (ω : ⋀[K]^p Ω[K⁄L]) (f : K), f ≠ 0 → isLogPluriForm O (scaledTensorPower (m + 1) ω f) → ∃ (t : ℕ) (c : Fin t → K)
    (y : Fin t → Fin p → K), (∀ a, f * c a ^ (m + 1) ∈ O) ∧ ω = wedgeSum L (fun a => c a / ∏ i, y a i) y

def LogPluriFormWedgeVanishing : Prop := ∀ (L K : Type) [Field L] [Algebra L ℂ] [Field K] [Algebra L K] (p m t : ℕ) (c : Fin t → K)
  (y : Fin t → Fin p → K) (f s : K), Nonempty (ImportedModel L K) → f ≠ 0 → (∀ O : ValuationSubring K,
    (∀ a : L, algebraMap L K a ∈ O) → isLogPluriForm O (scaledTensorPower m (wedgeSum L c y) f) ∧ isLogPluriForm O (scaledTensorPower m (wedgeSum L c y) (s * f))) →
    wedgeSum L c (fun a => (Fin.cons s (y a) : Fin (p + 1) → K)) = 0

def independentWedgeVanishingCriterion : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (p t : ℕ) (c : Fin t → K)
  (y : Fin t → Fin p → K), Nonempty (ImportedModel L K) → (∀ s : Fin p → K, AlgebraicIndependent L s →
    (∀ i, wedgeSum L c (fun a => (Fin.cons (s i) (y a) : Fin (p + 1) → K)) = 0) → ∃ a : K, wedgeSum L c y = a • wedgeD2 L p s) ∧
  ∀ s : Fin (p + 1) → K, AlgebraicIndependent L s →
    (∀ i, wedgeSum L c (fun a => (Fin.cons (s i) (y a) : Fin (p + 1) → K)) = 0) → wedgeSum L c y = 0

def AlgebraicityOfLogPluriFormDegreeZero : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] (p : ℕ) (ω : ⋀[K]^p Ω[K⁄L]) (f : K),
  (∀ O : ValuationSubring K, (∀ a : L, algebraMap L K a ∈ O) → isLogPluriForm O (scaledTensorPower 0 ω f)) → IsAlgebraic L f

def logPluriFormOfRegularity : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] (p m : ℕ) (O : ValuationSubring K)
  (η : PluriForm2 L K p m), (IsRegularOn2 L p m (O : Set K) η → isLogPluriForm O η) ∧ ∀ (X : ImportedModel L K) (Δ : WeightedEquationSystem X),
    (∀ a : L, algebraMap L K a ∈ O) → Δ.IsAdaptedPluriForm O η → isLogPluriForm O η

end ArithmeticCore.imports
