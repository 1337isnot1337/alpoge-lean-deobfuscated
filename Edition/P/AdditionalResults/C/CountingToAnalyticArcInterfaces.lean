/- Reading edition
Defines hypersurface sections of curves, bounded-level pair sets and their subpolynomial
count bound, with interface statements assembling curve geometry and independence into the
counting-implies-analytic-arc result.
-/

import Mathlib
import P.AdditionalResults.M.ModularCurveUnlikelyIntersections
import P.AdditionalResults.M.ModularUnlikelyIntersectionsSetup
import P.AdditionalResults.A.AnalyticGermRingAndPuiseuxSpecs
import P.AdditionalResults.J.JFunctionModularRelationSpecs
import P.AdditionalResults.M.MonomialSpansAndCountingStatements
import P.AdditionalResults.M.ModularLieAlgebraUniformizationSteps

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularUnlikelyIntersections.E

noncomputable section

def hypersurfaceSection {K : Type} [Field K] [Algebra K ℂ] {n : ℕ} (p : Ideal (MvPolynomial (Fin n) K))
    (F : MvPolynomial (Fin n) K) : Set (Fin n → ℂ) :=
  {x | x ∈ complexZeroLocus p ∧ MvPolynomial.aeval x F = 0}

def toC {K : Type} [Field K] [Algebra K ℂ] {n : ℕ} (y : Fin n → K) : Fin n → ℂ :=
  fun k => algebraMap K ℂ (y k)

def boundedPairSet {n : ℕ} (C : AlgebraicCurveData n) (i k i' k' : Fin n) (X : ℝ) : Set (Fin n → ℂ) :=
  {x | x ∈ C.V ∧ ∃ N N' : ℕ, (N : ℝ) ≤ X ∧ (N' : ℝ) ≤ X ∧ IsTranslationBound N x i k ∧ IsTranslationBound N' x i' k'}

def ShearLeading : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] [Algebra K ℂ] (n : ℕ)
    (p : Ideal (MvPolynomial (Fin n) K)), p.IsPrime →
      ringKrullDim (MvPolynomial (Fin n) K ⧸ p) ≤ 1 →
        ∀ F : MvPolynomial (Fin n) K, F ∉ p →
          (hypersurfaceSection p F).Finite ∧ ∀ x ∈ hypersurfaceSection p F, ∃ y ∈ zeroLocus2 p, x = toC y

def ShearProperties : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] [Algebra K ℂ] (n : ℕ)
    (p : Ideal (MvPolynomial (Fin n) K)), p.IsPrime →
      ringKrullDim (MvPolynomial (Fin n) K ⧸ p) ≤ 1 →
        ∃ C : AlgebraicCurveData n, C.V = complexZeroLocus p ∧
          (∀ k : Fin n, k ∈ C.S ↔ ∀ a : K, MvPolynomial.X k - MvPolynomial.C a ∉ p) ∧
            ∀ k : Fin n, k ∉ C.S → ∃ a : K, C.c k = algebraMap K ℂ a

def hKPow : Prop := ShearLeading ∧ ShearProperties

def EuclideanPlane : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] [Algebra K ℂ] (n : ℕ)
    (p : Ideal (MvPolynomial (Fin n) K)), p.IsPrime →
      ringKrullDim (MvPolynomial (Fin n) K ⧸ p) ≤ 1 →
        ∀ T : Finset (Fin n), IsModularlyGeneric T p →
          ∀ C : AlgebraicCurveData n, C.V = complexZeroLocus p → ∀ P : UpperHalfPlaneParametrization n, Over P C → Indep P (C.S ∩ T)

def BoundedPairCountBound : Prop :=
  ∀ (n : ℕ) (C : AlgebraicCurveData n) (i k i' k' : Fin n), s(i, k) ≠ s(i', k') →
    (∀ P : UpperHalfPlaneParametrization n, Over P C → Indep P (ModularUnlikelyIntersections.H.LogarithmicSupports C.S i k i' k')) →
    (∀ a ∈ ({i, k, i', k'} : Finset (Fin n)), a ∉ C.S → ¬ IsCM2 (C.c a)) →
    (∀ a ∈ ({i, k, i', k'} : Finset (Fin n)), ∀ b ∈ ({i, k, i', k'} : Finset (Fin n)),
      a ∉ C.S → b ∉ C.S → a ≠ b → ∀ N : ℕ, ¬ IsModularRelated N (C.c a) (C.c b)) →
    ∀ ε : ℝ, 0 < ε → ∃ C0 : ℝ, ∀ X : ℝ, 1 ≤ X →
      (boundedPairSet C i k i' k' X).Finite ∧ ((boundedPairSet C i k i' k' X).ncard : ℝ) ≤ C0 * X ^ ε

def GeometricPointStabilizers : Prop := BoundedPairCountBound

def CountingStep : Prop := hKPow → EuclideanPlane → BoundedPairCountBound → ModularUnlikelyIntersections.CountingImpliesAnalyticArc

def CountingInputs : Prop := hKPow ∧ EuclideanPlane ∧ GeometricPointStabilizers

def IndependenceStep : Prop :=
  ModularUnlikelyIntersections.I.AnalyticUniformization → ModularUnlikelyIntersections.J.ModularPolynomialExists → ModularUnlikelyIntersections.J.IsogenyMobiusCorrespondence → ModularUnlikelyIntersections.J.IsogenyRelationProperties → ModularUnlikelyIntersections.P.JInvariantProperties → ModularUnlikelyIntersections.P.JSurjective → ShearLeading → EuclideanPlane

def PairCountStep : Prop :=
  ModularUnlikelyIntersections.P.FiniteCurveCover → ModularUnlikelyIntersections.J.IsogenyMobiusCorrespondence → ModularUnlikelyIntersections.J.IsogenyRelationProperties → ModularUnlikelyIntersections.J.CMCharacterizations → ModularUnlikelyIntersections.H.SubpolynomialPairCount → BoundedPairCountBound

theorem boundedPairs_eq_cell_bounded {K : Type} [Field K] [Algebra K ℂ] {n : ℕ}
    (p : Ideal (MvPolynomial (Fin n) K)) (C : AlgebraicCurveData n) (hC : C.V = complexZeroLocus p)
    (i k i' k' : Fin n) (X : ℝ) : doublyModularPoints p i k i' k' X = boundedPairSet C i k i' k' X := by
  unfold doublyModularPoints boundedPairSet
  rw [hC]

theorem boundedPairSet_mono2 {n : ℕ} (C : AlgebraicCurveData n) (i k i' k' : Fin n) {X X' : ℝ} (h : X ≤ X') :
    boundedPairSet C i k i' k' X ⊆ boundedPairSet C i k i' k' X' := by
  rintro x ⟨hx, N, N', hN, hN', hr, hr'⟩
  exact ⟨hx, N, N', hN.trans h, hN'.trans h, hr, hr'⟩

theorem boundedPairSet_eq_empty_of_lt_one {n : ℕ} (C : AlgebraicCurveData n) (i k i' k' : Fin n) {X : ℝ} (h : X < 1) :
    boundedPairSet C i k i' k' X = ∅ := by
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨-, N, N', hN, -, hr, -⟩
  have h1 : (1 : ℝ) ≤ N := by exact_mod_cast hr.one_le_one_add_norm3
  linarith

theorem toC_mem_cell_variety {K : Type} [Field K] [Algebra K ℂ] {n : ℕ}
    (p : Ideal (MvPolynomial (Fin n) K)) (C : AlgebraicCurveData n) (hC : C.V = complexZeroLocus p)
    (y : Fin n → K) (hy : y ∈ zeroLocus2 p) : toC y ∈ C.V := by
  rw [hC]
  exact map_mem_complexZeroLocus p y hy

theorem constant_coord_eq {K : Type} [Field K] [Algebra K ℂ] {n : ℕ}
    (p : Ideal (MvPolynomial (Fin n) K)) (C : AlgebraicCurveData n) (hC : C.V = complexZeroLocus p)
    (y : Fin n → K) (hy : y ∈ zeroLocus2 p) (a : Fin n) (ha : a ∉ C.S) :
    algebraMap K ℂ (y a) = C.c a :=
  C.const a ha (toC y) (toC_mem_cell_variety p C hC y hy)

theorem counting_step_holds : CountingStep := by
  intro hEBound hTwoLeE hCReal K hInt hValAC iA n p hp hdim i k i' k' hPowNeZero hNLe ε hε
  obtain ⟨C, hCProp, -, -⟩ := hEBound.2 K n p hp hdim
  have hIndep : ∀ P : UpperHalfPlaneParametrization n, Over P C → Indep P (ModularUnlikelyIntersections.H.LogarithmicSupports C.S i k i' k') :=
    fun P hP => hTwoLeE K n p hp hdim {i, k, i', k'} hNLe C hCProp P hP
  have hNotSpecial : ∀ a ∈ ({i, k, i', k'} : Finset (Fin n)), a ∉ C.S → ¬ IsCM2 (C.c a) := by
    intro a ha haS hNotC
    obtain ⟨y, hy, hy'⟩ := hNLe.1 a ha (C.c a) hNotC
    exact hy' (constant_coord_eq p C hCProp y hy a haS)
  have hPairCond : ∀ a ∈ ({i, k, i', k'} : Finset (Fin n)), ∀ b ∈ ({i, k, i', k'} : Finset (Fin n)),
      a ∉ C.S → b ∉ C.S → a ≠ b → ∀ N : ℕ, ¬ IsModularRelated N (C.c a) (C.c b) := by
    intro a ha b hb haS hNotPair hab N hN
    obtain ⟨y, hy, hy'⟩ := hNLe.2 a ha b hb N hab
    rw [constant_coord_eq p C hCProp y hy a haS, constant_coord_eq p C hCProp y hy b hNotPair] at hy'
    exact hy' hN
  obtain ⟨C0, hCBound⟩ := hCReal n C i k i' k' hPowNeZero hIndep hNotSpecial hPairCond ε hε
  refine ⟨C0, fun X hX => ?_⟩
  rw [boundedPairs_eq_cell_bounded p C hCProp]
  exact hCBound X hX

theorem exists_cell_with_piece_dim_one : ∃ (C : AlgebraicCurveData 1) (P : UpperHalfPlaneParametrization 1), Over P C :=
  ⟨ModularUnlikelyIntersections.I.trivialFiltration2, ModularUnlikelyIntersections.I.trivialSectorPiece, ModularUnlikelyIntersections.I.trivial_over⟩

end

end ModularUnlikelyIntersections.E
