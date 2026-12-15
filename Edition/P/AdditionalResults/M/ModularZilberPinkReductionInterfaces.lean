/- Reading edition
Defines the CM points of bounded degree, strict coordinate constraints and Hecke
fixed-point statements, then packages chains of implications that reduce Zilber–Pink for
modular curves to named analytic and algebraic inputs.
-/

import Mathlib
import P.AdditionalResults.M.ModularUnlikelyIntersectionsSetup
import P.AdditionalResults.A.AnalyticGermRingAndPuiseuxSpecs
import P.AdditionalResults.J.JFunctionModularRelationSpecs
import P.AdditionalResults.B.BivariateDescentToAlgebraicNumbers
import P.AdditionalResults.L.LegendreIsogenyGaloisInterfaces

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularUnlikelyIntersections.C

noncomputable section

def lowDegree (m : ℕ) : Set ℂ :=
  {x | IsCM2 x ∧ x ∈ algebraicClosure ℚ ℂ ∧ (minpoly ℚ x).natDegree ≤ m}

def strictConstraint {n : ℕ} (x : Fin n → ℂ) (i k : Fin n) : Prop :=
  if i = k then IsCM2 (x i) else ¬ IsCM2 (x i) ∧ ∃ N : ℕ, IsModularRelated N (x i) (x k)

def toComplexPoint2 {K : Type} [Field K] [Algebra K ℂ] {n : ℕ} (y : Fin n → K) : Fin n → ℂ :=
  fun a => algebraMap K ℂ (y a)

def HeckeFixedPointsFinite : Prop := ∀ N : ℕ, 2 ≤ N → {x : ℂ | IsModularRelated N x x}.Finite

def HeckeFixedPointsGaloisStable : Prop :=
  ∀ (N : ℕ) (σ : ℂ →+* ℂ) (x : ℂ), IsModularRelated N x x → IsModularRelated N (σ x) (σ x)

def DuplicationIdentity : Prop := ∀ N : ℕ, 2 ≤ N → ∀ x : ℂ, IsModularRelated N x x → x ∈ algebraicClosure ℚ ℂ

def mulSpec : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A → CyclicIsogenyBounds.UniformHeightInequality A B → ∀ m : ℕ, (lowDegree m).Finite

def DegreePolynomialLevelBound : Prop :=
  ∀ B : ℕ, ∃ κ : ℝ, 1 ≤ κ ∧ ∀ A : ℝ, 1 ≤ A → CyclicIsogenyBounds.UniformHeightInequality A B → ∃ c : ℝ, 1 ≤ c ∧
    ∀ (r : ℕ) (t : Fin r → ℂ), AlgebraicIndependent ℚ t → ∀ m : ℕ,
      (∀ (x y : ℂ) (N : ℕ), IsAlgebraic (DescentData t) x → IsAlgebraic (DescentData t) y →
          (minpoly (DescentData t) x).natDegree ≤ m → (minpoly (DescentData t) y).natDegree ≤ m →
            ¬ IsCM2 x → IsModularRelated N x y → (N : ℝ) ≤ c * (m : ℝ) ^ (2 * κ)) ∧
        ∀ x : ℂ, IsAlgebraic (DescentData t) x → (minpoly (DescentData t) x).natDegree ≤ m → IsCM2 x →
          ∃ N : ℕ, 2 ≤ N ∧ (N : ℝ) ≤ c * (m : ℝ) ^ (2 * κ) ∧ IsModularRelated N x x

def FinitelyGeneratedDefinitionField : Prop :=
  ∀ (K : Type) [Field K] [Algebra K ℂ] (n : ℕ) (p : Ideal (MvPolynomial (Fin n) K)),
    ∃ (r : ℕ) (t : Fin r → ℂ), AlgebraicIndependent ℚ t ∧
      ∃ K0 : IntermediateField (DescentData t) ℂ, FiniteDimensional (DescentData t) K0 ∧
        ∀ σ : ℂ →ₐ[K0] ℂ, ∀ x ∈ complexZeroLocus p, (fun a => σ (x a)) ∈ complexZeroLocus p

def uniformLevelBound : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A → CyclicIsogenyBounds.UniformHeightInequality A B →
    ∀ (K : Type) [Field K] [IsAlgClosed K] [Algebra K ℂ] (n : ℕ)
      (p : Ideal (MvPolynomial (Fin n) K)), p.IsPrime →
      ringKrullDim (MvPolynomial (Fin n) K ⧸ p) ≤ 1 →
        ∀ i k i' k' : Fin n, s(i, k) ≠ s(i', k') → IsModularlyGeneric {i, k, i', k'} p →
          {x | x ∈ complexZeroLocus p ∧ strictConstraint x i k ∧ strictConstraint x i' k'}.Finite

def ZilberPinkStatement : Prop := ModularUnlikelyIntersections.ZilberPinkHolds2

def MvPolynomialLinearDecomposition : Prop :=
  ∀ (k : Type) [Field k] [Algebra k ℂ] (ι : Type) (G : MvPolynomial ι ℂ),
    ∃ (q : ℕ) (b : Fin q → ℂ) (Ψ : Fin q → MvPolynomial ι k),
      LinearIndependent k b ∧
        G = ∑ j, MvPolynomial.C (b j) * MvPolynomial.map (algebraMap k ℂ) (Ψ j)

def ZeroLocusDeterminedByKPoints : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] [Algebra K ℂ] (n : ℕ)
    (p : Ideal (MvPolynomial (Fin n) K)), p.IsPrime →
      ∀ G : MvPolynomial (Fin n) ℂ, (∀ y ∈ zeroLocus2 p, MvPolynomial.eval (toComplexPoint2 y) G = 0) →
        ∀ x ∈ complexZeroLocus p, MvPolynomial.eval x G = 0

def FixedPointStep : Prop :=
  ModularUnlikelyIntersections.J.ModularPolynomialExists → ModularUnlikelyIntersections.J.CMIffSelfIsogeny → ModularUnlikelyIntersections.G.HeckeRelationGaloisEquivariant → PointMorphisms → HeckeFixedPointsFinite ∧ DuplicationIdentity

def CMFinitenessStep : Prop := HeckeFixedPointsFinite → unitCombination → mulSpec

def LevelBoundStep : Prop :=
  mulSpec → FieldEmbeddingTransfer → DiagonalAbsoluteValueEstimates → hG7 → ModularUnlikelyIntersections.G.HeckeRelationGaloisEquivariant → ModularUnlikelyIntersections.J.CMIffSelfIsogeny → unitCombination → DuplicationIdentity → DegreePolynomialLevelBound

def CurveFinitenessStep : Prop :=
  PointMorphisms → hG7 → ModularUnlikelyIntersections.G.HeckeRelationGaloisEquivariant → ModularUnlikelyIntersections.J.CMIffSelfIsogeny → CountingImpliesAnalyticArc → DegreePolynomialLevelBound → FinitelyGeneratedDefinitionField → uniformLevelBound

def ZilberPinkStep : Prop := uniformLevelBound → ModularUnlikelyIntersections.J.IsogenyPreservesCM → ZilberPinkStatement

def DecompositionStep : Prop := MvPolynomialLinearDecomposition → ZeroLocusDeterminedByKPoints

def ModularRelationStep : Prop :=
  uniformLevelBound → ZeroLocusDeterminedByKPoints → ModularUnlikelyIntersections.P.hLambdaBounds → ModularUnlikelyIntersections.J.ModularPolynomialExists → ModularUnlikelyIntersections.J.IsogenyRelationSymmetric → ModularUnlikelyIntersections.InfiniteCMImpliesModularRelation

def AllIntermediateStatements : Prop :=
  HeckeFixedPointsFinite ∧ HeckeFixedPointsGaloisStable ∧ DuplicationIdentity ∧ mulSpec ∧ DegreePolynomialLevelBound ∧ FinitelyGeneratedDefinitionField ∧ uniformLevelBound ∧ MvPolynomialLinearDecomposition ∧ ZeroLocusDeterminedByKPoints

def ZilberPinkFromInputs : Prop :=
  CountingImpliesAnalyticArc → unitCombination → ModularUnlikelyIntersections.G.HeckeRelationGaloisEquivariant → ModularUnlikelyIntersections.J.ModularPolynomialExists → ModularUnlikelyIntersections.J.IsogenyPreservesCM → ModularUnlikelyIntersections.J.CMIffSelfIsogeny →
    PointMorphisms → PolynomialBoundOfLogDescent → ComponentwiseRelationVanishing → DiagonalAbsoluteValueEstimates → hG7 → FinitelyGeneratedDefinitionField → ModularUnlikelyIntersections.ZilberPinkHolds2

def ModularRelationFromInputs : Prop :=
  CountingImpliesAnalyticArc → unitCombination → ModularUnlikelyIntersections.G.HeckeRelationGaloisEquivariant → ModularUnlikelyIntersections.J.ModularPolynomialExists → ModularUnlikelyIntersections.J.IsogenyRelationSymmetric → ModularUnlikelyIntersections.J.CMIffSelfIsogeny → ModularUnlikelyIntersections.P.hLambdaBounds →
    PointMorphisms → PolynomialBoundOfLogDescent → ComponentwiseRelationVanishing → DiagonalAbsoluteValueEstimates → hG7 → FinitelyGeneratedDefinitionField → MvPolynomialLinearDecomposition → ModularUnlikelyIntersections.InfiniteCMImpliesModularRelation

theorem zilber_pink_statement_eq : ZilberPinkStatement = ModularUnlikelyIntersections.ZilberPinkHolds2 := rfl

theorem fixed_points_stable_of_equivariant (h : ModularUnlikelyIntersections.G.HeckeRelationGaloisEquivariant) : HeckeFixedPointsGaloisStable := fun N σ x hx => h σ N x x hx

theorem constraint_of_strict_constraint {n : ℕ} {x : Fin n → ℂ} {i k : Fin n} (h : strictConstraint x i k) : IsSpecialCoordinatePair x i k := by
  unfold strictConstraint at h
  unfold IsSpecialCoordinatePair
  split_ifs at h ⊢ with hik
  · exact h
  · exact h.2

theorem strict_pair_set_subset_constraint_set {K : Type} [Field K] [Algebra K ℂ] {n : ℕ}
    (p : Ideal (MvPolynomial (Fin n) K)) (i k i' k' : Fin n) (hNonzero : s(i, k) ≠ s(i', k')) :
    {x | x ∈ complexZeroLocus p ∧ strictConstraint x i k ∧ strictConstraint x i' k'} ⊆
      {x | x ∈ complexZeroLocus p ∧ ∃ i k i' k' : Fin n, s(i, k) ≠ s(i', k') ∧ IsSpecialCoordinatePair x i k ∧ IsSpecialCoordinatePair x i' k'} :=
  fun _ ⟨hx, h1, h2⟩ => ⟨hx, i, k, i', k', hNonzero, constraint_of_strict_constraint h1, constraint_of_strict_constraint h2⟩

theorem to_complex_mem_zero_locus {K : Type} [Field K] [Algebra K ℂ] {n : ℕ}
    (p : Ideal (MvPolynomial (Fin n) K)) (y : Fin n → K) (hy : y ∈ zeroLocus2 p) : toComplexPoint2 y ∈ complexZeroLocus p :=
  map_mem_complexZeroLocus p y hy

theorem zilber_pink_of_step_chain (h2 : FixedPointStep) (hB : CMFinitenessStep) (hL : LevelBoundStep) (hC : CurveFinitenessStep)
    (hDataZ : ZilberPinkStep) : ZilberPinkFromInputs := by
  intro hBase11 hCoreInput6 hGRes hParam15 hInitialData4 hJInput hOneLe2 hJointLeft hJointRight hStepInput7 hGNeZero2 hT
  have c2 := h2 hParam15 hJInput hGRes hOneLe2
  have bounded_growth := hB c2.1 hCoreInput6
  have hLocalEstimate9 := hL bounded_growth (relation_defined_over_qbar hParam15 hJointLeft hJointRight) hStepInput7 hGNeZero2 hGRes hJInput hCoreInput6 c2.2
  exact hDataZ (hC hOneLe2 hGNeZero2 hGRes hJInput hBase11 hLocalEstimate9 hT) hInitialData4

theorem modular_relation_of_step_chain (h2 : FixedPointStep) (hB : CMFinitenessStep) (hL : LevelBoundStep) (hC : CurveFinitenessStep)
    (hSpec58 : DecompositionStep) (hA : ModularRelationStep) : ModularRelationFromInputs := by
  intro hBase11 hCoreInput6 hGRes hParam15 hRelation9 hJInput hJ2 hOneLe2 hJointLeft hJointRight hStepInput7 hGNeZero2 hT hT2
  have c2 := h2 hParam15 hJInput hGRes hOneLe2
  have bounded_growth := hB c2.1 hCoreInput6
  have hLocalEstimate9 := hL bounded_growth (relation_defined_over_qbar hParam15 hJointLeft hJointRight) hStepInput7 hGNeZero2 hGRes hJInput hCoreInput6 c2.2
  exact hA (hC hOneLe2 hGNeZero2 hGRes hJInput hBase11 hLocalEstimate9 hT) (hSpec58 hT2) hJ2 hParam15 hRelation9

end

end ModularUnlikelyIntersections.C
