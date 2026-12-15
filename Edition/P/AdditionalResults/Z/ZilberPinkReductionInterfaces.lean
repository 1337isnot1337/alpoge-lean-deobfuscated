/- Reading edition
Defines height inequalities, Dirichlet approximation, modular polynomial existence, torus
relation and curve projection statements as propositions, and shows how they combine into
the modular finiteness reduction.
-/

import Mathlib
import P.AdditionalResults.H.HeightRadicalsAndCyclicIsogenyBounds
import P.AdditionalResults.M.ModularCurveUnlikelyIntersections
import P.AdditionalResults.M.ModularUnlikelyIntersectionsSetup
import P.AdditionalResults.B.BivariateDescentToAlgebraicNumbers
import P.AdditionalResults.M.ModularDefectAndFinitenessStatements
import P.AdditionalResults.M.ModularMultiplicativeUnlikelyIntersections

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularFiniteness.ZilberPinkReductionInterfaces

open ModularFiniteness

noncomputable section

def nonconstantCoordinates {n k : ℕ} (p : Ideal (AlgPolyRing n k)) : Set (Fin n ⊕ Fin k) :=
  {w | ∀ a : ModularUnlikelyIntersections.AlgNumbers, (MvPolynomial.X w - MvPolynomial.C a : AlgPolyRing n k) ∉ p}

def comapInl {n k : ℕ} (p : Ideal (AlgPolyRing n k)) : Ideal (MvPolynomial (Fin n) ModularUnlikelyIntersections.AlgNumbers) :=
  p.comap (MvPolynomial.rename (R := ModularUnlikelyIntersections.AlgNumbers) (Sum.inl : Fin n → Fin n ⊕ Fin k))

def maxAbsEntry {k : ℕ} (a : Fin k → ℤ) : ℕ :=
  Finset.univ.sup fun j => (a j).natAbs

def wedgeMinor {k : ℕ} (a a' : Fin k → ℤ) (j j' : Fin k) : ℤ :=
  a j * a' j' - a j' * a' j

def MinimalLieDomainGaloisTransport : Prop :=
  ∀ (n k : ℕ) (p : Ideal (AlgPolyRing n k)), isTorusCurveIdeal p → ∀ v ∈ nonconstantCoordinates p, ∀ F : AlgPolyRing n k, F ∉ p →
    ∃ (w : Polynomial ModularUnlikelyIntersections.AlgNumbers) (G : Polynomial (Polynomial ModularUnlikelyIntersections.AlgNumbers)), w ≠ 0 ∧
      Polynomial.aeval (MvPolynomial.X v : AlgPolyRing n k) w -
          F * Polynomial.evalEval (MvPolynomial.X v) F
            (G.map (Polynomial.mapRingHom (algebraMap ModularUnlikelyIntersections.AlgNumbers (AlgPolyRing n k)))) ∈ p

def partitionValue : Prop :=
  ∀ (n k : ℕ) (p : Ideal (AlgPolyRing n k)), isTorusCurveIdeal p → ∀ F : AlgPolyRing n k, F ∉ p →
    {P | P ∈ complexZeroLocus2 p ∧ MvPolynomial.aeval P F = 0}.Finite ∧
      ∀ P ∈ complexZeroLocus2 p, MvPolynomial.aeval P F = 0 → ∀ v, IsAlgebraic ℚ (P v)

def simultaneousDirichlet2 : Prop :=
  ∀ (k : ℕ) (θ : Fin k → ℝ) (Q : ℕ), 1 ≤ Q →
    ∃ (u : ℕ) (b : Fin k → ℤ), 1 ≤ u ∧ u ≤ Q ^ k ∧
      ∀ j : Fin k, |(u : ℝ) * θ j - (b j : ℝ)| < 1 / (Q : ℝ)

def heightMulSubadditive : Prop :=
  ∀ u v : ℂ, IsAlgebraic ℚ u → IsAlgebraic ℚ v → CyclicIsogenyBounds.affineHeight2 (u * v) ≤ CyclicIsogenyBounds.affineHeight2 u + CyclicIsogenyBounds.affineHeight2 v

def heightAddSubadditive : Prop :=
  ∀ u v : ℂ, IsAlgebraic ℚ u → IsAlgebraic ℚ v →
    CyclicIsogenyBounds.affineHeight2 (u + v) - Real.log 2 ≤ CyclicIsogenyBounds.affineHeight2 u + CyclicIsogenyBounds.affineHeight2 v

def heightPowEq : Prop :=
  ∀ (u : ℂ) (m : ℤ), IsAlgebraic ℚ u → CyclicIsogenyBounds.affineHeight2 (u ^ m) = |(m : ℝ)| * CyclicIsogenyBounds.affineHeight2 u

def conjugateLogBound : Prop :=
  ∀ u : ℂ, IsAlgebraic ℚ u → ∀ u' : ℂ, Polynomial.aeval u' (minpoly ℚ u) = 0 →
    Real.log ‖u'‖ ≤ ((minpoly ℚ u).natDegree : ℝ) * CyclicIsogenyBounds.affineHeight2 u

def rootHeightBound2 : Prop :=
  ∀ f : Polynomial ℂ, f ≠ 0 → (∀ i : ℕ, IsAlgebraic ℚ (f.coeff i)) →
    ∀ α : ℂ, f.eval α = 0 →
      CyclicIsogenyBounds.affineHeight2 α ≤ (∑ i ∈ Finset.range (f.natDegree + 1), CyclicIsogenyBounds.affineHeight2 (f.coeff i)) +
        Real.log (f.natDegree : ℝ)

def interpolationHeightBound3 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (e : ℕ) (R : Polynomial ℂ) (B : ℝ), R.natDegree ≤ e →
    (∀ a : ℕ, a ≤ e → IsAlgebraic ℚ (R.eval (a : ℂ)) ∧ CyclicIsogenyBounds.affineHeight2 (R.eval (a : ℂ)) ≤ B) →
      ∀ i : ℕ, IsAlgebraic ℚ (R.coeff i) ∧
        CyclicIsogenyBounds.affineHeight2 (R.coeff i) ≤ C * ((e : ℝ) + 1) ^ 2 * (B + Real.log ((e : ℝ) + 2))

def GlobalSections2 : Prop := heightMulSubadditive ∧ heightAddSubadditive ∧ heightPowEq ∧ conjugateLogBound ∧ rootHeightBound2 ∧ interpolationHeightBound3

def modularPolyExists : Prop :=
  ∀ N : ℕ, 1 ≤ N → ∃ (m : ℕ) (Φ : Polynomial (Polynomial ℂ)), m ≤ N ^ 4 ∧ Φ.Monic ∧
    Φ.natDegree ≤ m ∧ (∀ i : ℕ, (Φ.coeff i).natDegree ≤ m) ∧
      ∀ x y : ℂ, Polynomial.evalEval x y Φ = 0 ↔ ModularUnlikelyIntersections.IsModularRelated N x y

def HeightBoundStatement6 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (x y : ℂ), ModularUnlikelyIntersections.IsModularRelated N x y → IsAlgebraic ℚ x →
    CyclicIsogenyBounds.affineHeight2 y ≤ C * (CyclicIsogenyBounds.affineHeight2 x + Real.log (N : ℝ) + 1)

def MinpolyLiftBound : Prop :=
  ∀ (n k : ℕ) (p : Ideal (AlgPolyRing n k)), isTorusCurveIdeal p → isNonSpecialCurve p →
    ∃ C : ℝ, 0 < C ∧ ∀ P ∈ algebraicPoints p, ∀ (i i' : Fin n) (N : ℕ), ModularUnlikelyIntersections.IsTranslationBound N (modularCoords P) i i' →
      ∃ v : Fin n, (v = i ∨ v = i') ∧ Sum.inl v ∈ nonconstantCoordinates p ∧
        CyclicIsogenyBounds.affineHeight2 (P (Sum.inl v)) ≤ C * (N : ℝ) ^ 40

def HeightBoundStatement4 : Prop :=
  ∀ (n k : ℕ) (p : Ideal (AlgPolyRing n k)), isTorusCurveIdeal p → ∀ v ∈ nonconstantCoordinates p,
    ∃ (C : ℝ) (E : Set (Fin n ⊕ Fin k → ℂ)), 0 < C ∧ E.Finite ∧
      ∀ P ∈ algebraicPoints p, P ∉ E → ∀ w : Fin n ⊕ Fin k, CyclicIsogenyBounds.affineHeight2 (P w) ≤ C * (CyclicIsogenyBounds.affineHeight2 (P v) + 1)

def UniformPolynomialEstimates : Prop :=
  ∀ (G : Polynomial (Polynomial ℂ)) (δ : ℕ),
    (∀ i j : ℕ, IsAlgebraic ℚ ((G.coeff i).coeff j)) → (∀ i : ℕ, (G.coeff i).natDegree ≤ δ) →
      ∃ C : ℝ, ∀ φ y : ℂ, IsAlgebraic ℚ φ → Polynomial.evalEval φ y G = 0 →
        G.map (Polynomial.evalRingHom φ) ≠ 0 → CyclicIsogenyBounds.affineHeight2 y ≤ (δ : ℝ) * CyclicIsogenyBounds.affineHeight2 φ + C

def heightToolkitImplies : Prop := GlobalSections2 → modularPolyExists → HeightBoundStatement6 → MinpolyLiftBound ∧ HeightBoundStatement4 ∧ UniformPolynomialEstimates

def coefficientNorm2 : Prop :=
  ∀ α : ℂ, α ≠ 0 → IsAlgebraic ℚ α → (∀ m : ℕ, 0 < m → α ^ m ≠ 1) →
    1 / (50 * ((minpoly ℚ α).natDegree : ℝ) ^ 3) ≤ CyclicIsogenyBounds.affineHeight2 α

def GramDeterminantBounds : Prop :=
  ∀ (ζ : ℂ) (m d : ℕ), 0 < m → ζ ^ m = 1 → (minpoly ℚ ζ).natDegree ≤ d →
    orderOf ζ ≤ 2 * d ^ 2

def SmallHeightMonomialApproximation : Prop :=
  ∀ (n k : ℕ) (P : Fin n ⊕ Fin k → ℂ) (a : Fin k → ℤ) (H : ℝ) (Q : ℕ),
    (∀ j : Fin k, P (Sum.inr j) ≠ 0) → (∀ j : Fin k, IsAlgebraic ℚ (P (Sum.inr j))) →
      (∀ j : Fin k, CyclicIsogenyBounds.affineHeight2 (P (Sum.inr j)) ≤ H) → a ≠ 0 → torusCharacter a P = 1 → 1 ≤ Q →
        ∃ b : Fin k → ℤ, b ≠ 0 ∧ (∀ j, |b j| ≤ (Q : ℤ) ^ k) ∧ (∀ j, a j = 0 → b j = 0) ∧
          (∀ j, (a j).natAbs = maxAbsEntry a → b j ≠ 0) ∧
            CyclicIsogenyBounds.affineHeight2 (torusCharacter b P) ≤ (k : ℝ) * H / (Q : ℝ)

def BoundedMultiplicativeRelation : Prop :=
  ∀ (n k : ℕ) (P : Fin n ⊕ Fin k → ℂ) (a : Fin k → ℤ) (H : ℝ) (Q d : ℕ)
    (F : IntermediateField ℚ ℂ), FiniteDimensional ℚ F → Module.finrank ℚ F ≤ d →
      (∀ j : Fin k, P (Sum.inr j) ∈ F) → (∀ j : Fin k, P (Sum.inr j) ≠ 0) →
        (∀ j : Fin k, CyclicIsogenyBounds.affineHeight2 (P (Sum.inr j)) ≤ H) → a ≠ 0 → torusCharacter a P = 1 → 1 ≤ Q →
          50 * (k : ℝ) * H * (d : ℝ) ^ 3 < (Q : ℝ) →
            ∃ c : Fin k → ℤ, c ≠ 0 ∧ torusCharacter c P = 1 ∧
              (∀ j, |c j| ≤ 2 * (d : ℤ) ^ 2 * (Q : ℤ) ^ k) ∧ (∀ j, a j = 0 → c j = 0) ∧
                (∀ j, (a j).natAbs = maxAbsEntry a → c j ≠ 0)

def rankTwoRelationMinors : Prop :=
  ∀ (n k : ℕ) (P : Fin n ⊕ Fin k → ℂ) (a a' : Fin k → ℤ), (∀ j : Fin k, P (Sum.inr j) ≠ 0) →
    LinearIndependent ℤ ![a, a'] → torusCharacter a P = 1 → torusCharacter a' P = 1 →
      ∃ (j j' : Fin k) (c c' : Fin k → ℤ), j ≠ j' ∧ wedgeMinor a a' j j' ≠ 0 ∧
        (∀ l l' : Fin k, |wedgeMinor a a' l l'| ≤ |wedgeMinor a a' j j'|) ∧
          c j = wedgeMinor a a' j j' ∧ c j' = 0 ∧ c' j = 0 ∧ c' j' = wedgeMinor a a' j j' ∧
            (∀ l, |c l| ≤ |wedgeMinor a a' j j'|) ∧ (∀ l, |c' l| ≤ |wedgeMinor a a' j j'|) ∧
              torusCharacter c P = 1 ∧ torusCharacter c' P = 1

def rankTwoRelationsSmall : Prop :=
  ∀ (n k : ℕ) (P : Fin n ⊕ Fin k → ℂ) (a a' : Fin k → ℤ) (H : ℝ) (Q d : ℕ)
    (F : IntermediateField ℚ ℂ), FiniteDimensional ℚ F → Module.finrank ℚ F ≤ d →
      (∀ j : Fin k, P (Sum.inr j) ∈ F) → (∀ j : Fin k, P (Sum.inr j) ≠ 0) →
        (∀ j : Fin k, CyclicIsogenyBounds.affineHeight2 (P (Sum.inr j)) ≤ H) → LinearIndependent ℤ ![a, a'] →
          torusCharacter a P = 1 → torusCharacter a' P = 1 → 1 ≤ Q → 50 * (k : ℝ) * H * (d : ℝ) ^ 3 < (Q : ℝ) →
            ∃ (j j' : Fin k) (c c' : Fin k → ℤ), j ≠ j' ∧ c j ≠ 0 ∧ c j' = 0 ∧ c' j = 0 ∧
              c' j' ≠ 0 ∧ (∀ l, |c l| ≤ 2 * (d : ℤ) ^ 2 * (Q : ℤ) ^ k) ∧
                (∀ l, |c' l| ≤ 2 * (d : ℤ) ^ 2 * (Q : ℤ) ^ k) ∧ torusCharacter c P = 1 ∧ torusCharacter c' P = 1

def torusRelationImplications : Prop := coefficientNorm2 → GramDeterminantBounds → SmallHeightMonomialApproximation → rankTwoRelationMinors → BoundedMultiplicativeRelation ∧ rankTwoRelationsSmall

def projectionCurveDim : Prop :=
  ∀ (n k : ℕ) (p : Ideal (AlgPolyRing n k)), isTorusCurveIdeal p → (∃ i : Fin n, Sum.inl i ∈ nonconstantCoordinates p) →
    (comapInl p).IsPrime ∧ ringKrullDim (MvPolynomial (Fin n) ModularUnlikelyIntersections.AlgNumbers ⧸ comapInl p) = 1

def projectionNonSpecial : Prop :=
  ∀ (n k : ℕ) (p : Ideal (AlgPolyRing n k)), isNonSpecialCurve p → ModularUnlikelyIntersections.IsNonSpecialIdeal (comapInl p)

def projectionContainsPoints : Prop :=
  ∀ (n k : ℕ) (p : Ideal (AlgPolyRing n k)), ∀ P ∈ complexZeroLocus2 p, modularCoords P ∈ ModularUnlikelyIntersections.complexZeroLocus (comapInl p)

def finiteFibers : Prop :=
  ∀ (n k : ℕ) (p : Ideal (AlgPolyRing n k)), isTorusCurveIdeal p → (∃ i : Fin n, Sum.inl i ∈ nonconstantCoordinates p) →
    ∀ x : Fin n → ℂ, {P | P ∈ complexZeroLocus2 p ∧ modularCoords P = x}.Finite

def constantCoordsNoDoublePoints : Prop :=
  ∀ (n k : ℕ) (p : Ideal (AlgPolyRing n k)), isNonSpecialCurve p → (∀ i : Fin n, Sum.inl i ∉ nonconstantCoordinates p) → doubleModularPoints p = ∅

def zilberPinkReduction : Prop :=
  ModularUnlikelyIntersections.ZilberPinkHolds2 → projectionCurveDim → projectionNonSpecial → projectionContainsPoints → finiteFibers → constantCoordsNoDoublePoints → ModularFiniteness.ConditionalExceptionalSetFiniteness

def transportGivesProjection : Prop := MinimalLieDomainGaloisTransport → projectionCurveDim

def SmallHeightApproximationImplication : Prop := simultaneousDirichlet2 → SmallHeightMonomialApproximation

def torusRelationBundle : Prop := coefficientNorm2 → GramDeterminantBounds → simultaneousDirichlet2 → rankTwoRelationMinors → SmallHeightMonomialApproximation ∧ BoundedMultiplicativeRelation ∧ rankTwoRelationsSmall

def zilberPinkFromTransport : Prop := ModularUnlikelyIntersections.ZilberPinkHolds2 → MinimalLieDomainGaloisTransport → projectionNonSpecial → finiteFibers → constantCoordsNoDoublePoints → ModularFiniteness.ConditionalExceptionalSetFiniteness

theorem projection_contains_points_holds : projectionContainsPoints := by
  intro n k p P hP
  have hP' : ∀ F ∈ p, MvPolynomial.aeval P F = 0 := hP
  show ∀ F ∈ comapInl p, MvPolynomial.aeval (modularCoords P) F = 0
  intro F hF
  have h := hP' _ (Ideal.mem_comap.mp hF)
  rw [MvPolynomial.aeval_rename] at h
  exact h

example : IsAlgClosed ModularUnlikelyIntersections.AlgNumbers := inferInstance

theorem wedge_minor_antisymm {k : ℕ} (a a' : Fin k → ℤ) (j j' : Fin k) :
    wedgeMinor a a' j' j = - wedgeMinor a a' j j' := by
  unfold wedgeMinor; ring

theorem nat_abs_le_max_abs_entry {k : ℕ} (a : Fin k → ℤ) (j : Fin k) : (a j).natAbs ≤ maxAbsEntry a :=
  Finset.le_sup (f := fun j => (a j).natAbs) (Finset.mem_univ j)

theorem projection_ideal_prime {n k : ℕ} (p : Ideal (AlgPolyRing n k)) (hp : isTorusCurveIdeal p) : (comapInl p).IsPrime := by
  have : p.IsPrime := hp.1
  unfold comapInl
  exact Ideal.comap_isPrime _ _

theorem dirichlet_zero_dim (θ : Fin 0 → ℝ) (Q : ℕ) :
    ∃ (u : ℕ) (b : Fin 0 → ℤ), 1 ≤ u ∧ u ≤ Q ^ 0 ∧
      ∀ j : Fin 0, |(u : ℝ) * θ j - (b j : ℝ)| < 1 / (Q : ℝ) :=
  ⟨1, fun j => j.elim0, le_rfl, by rw [pow_zero], fun j => j.elim0⟩

theorem zilber_pink_from_transport_of_reduction (h : zilberPinkReduction) (hc : transportGivesProjection) : zilberPinkFromTransport :=
  fun hZNonneg hCAux hNLe hF hC => h hZNonneg (hc hCAux) hNLe projection_contains_points_holds hF hC

theorem torus_relation_bundle_of_implications (h : torusRelationImplications) (h3 : SmallHeightApproximationImplication) : torusRelationBundle :=
  fun h1 h2 hD h4 => ⟨h3 hD, (h h1 h2 (h3 hD) h4).1, (h h1 h2 (h3 hD) h4).2⟩

end

end ModularFiniteness.ZilberPinkReductionInterfaces
