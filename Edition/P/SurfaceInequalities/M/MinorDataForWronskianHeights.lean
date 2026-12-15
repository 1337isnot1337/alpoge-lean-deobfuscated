/- Reading edition
Defines matrix minor data, adjugate coordinate vectors and weighted inverse sizes for
curve frames, together with logarithmic defects of weighted maximal minors used to measure
Wronskian height contributions.
-/

import P.SurfaceInequalities.W.WronskianHeightEstimateInterfaces
import P.SurfaceInequalities.P.ProofPlanStatementsForCurveBounds

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.ActiveKeysBounded.FrameGramIdentities

open Module ValuedFunctionFields HasDefinableGraph HasBoundedFibers CyclicGraphData

variable {k k' K K' : Type} [Field k] [Field K] [Algebra k K] [Field k'] [Field K'] [Algebra k' K'] {g s M r : ℕ}

abbrev MinorRowIndex (r M : ℕ) : Type := (Fin r → Fin M) × Fin r

def columnReplacementDet (A A' : Matrix (Fin r) (Fin M) k) (x : MinorRowIndex r M) (j : Fin M) : k :=
  ((A.submatrix id x.1).updateCol x.2 fun l => A' l j).det

def adjugateRow (A : Matrix (Fin r) (Fin M) k) (x : MinorRowIndex r M) : Fin r → k := (A.submatrix id x.1).adjugate x.2

def inverseWeightedMinorNorm (v : k → ℝ) (A : Matrix (Fin r) (Fin M) k) (ω : Fin M → ℝ) (x : MinorRowIndex r M) : ℝ := (⨆ j, v (columnReplacementDet A A x j) * ω j)⁻¹

abbrev TripleMinorIndex (g M : ℕ) : Type := MinorRowIndex (dim g 7) M × MinorRowIndex (dim g 7) M × MinorRowIndex (dim g 17) M

variable (k g s M) in
structure FrameEvaluationMatrices where
  b : Fin s → k
  ξ : Fin M → k
  V₁ : Matrix (Fin g) (Fin M) k
  V₂ : Matrix (Fin (dim g 2)) (Fin M) k
  (B B' : Matrix (Fin (dim g 7)) (Fin M) k)
  C : Matrix (Fin (dim g 17)) (Fin M) k

namespace FrameEvaluationMatrices

variable (z : FrameEvaluationMatrices k g s M) (v : k → ℝ)

def map (φ : k → k') : FrameEvaluationMatrices k' g s M :=
  ⟨fun i => φ (z.b i), fun j => φ (z.ξ j), z.V₁.map φ, z.V₂.map φ, z.B.map φ, z.B'.map φ, z.C.map φ⟩

def row : Matrix (TripleMinorIndex g M) (Fin M) k := .of fun t j =>
  (columnReplacementDet z.B z.B t.1 j * columnReplacementDet z.B z.B' t.2.1 j - columnReplacementDet z.B z.B t.2.1 j * columnReplacementDet z.B z.B' t.1 j) * columnReplacementDet z.C z.C t.2.2 j

def tripleWeight (t : TripleMinorIndex g M) : ℝ :=
  inverseWeightedMinorNorm v z.B (wt v z.b z.ξ 7) t.1 * inverseWeightedMinorNorm v z.B (wt v z.b z.ξ 7) t.2.1 * inverseWeightedMinorNorm v z.C (wt v z.b z.ξ 17) t.2.2

def weightedGeneratorSup : ℝ := ⨆ a : Fin (dim g 32) → TripleMinorIndex g M, weightedMaxMinor v (z.row.submatrix a id) (wt v z.b z.ξ 32) * ∏ i, z.tripleWeight v (a i)

def parameterExtension : ℝ := max 0 (-Real.log (z.weightedGeneratorSup v))

def hSecondRow : ℝ := -Real.log (weightedMaxMinor v z.V₁ (wt v z.b z.ξ 1))

def logGap : ℝ := -Real.log (weightedMaxMinor v z.V₂ (wt v z.b z.ξ 2))

end FrameEvaluationMatrices

variable (k K g s M) in
structure FrameEvaluationData where
  X : Frame k K
  b : Fin s → k
  Q : Fin M → Place5 k K
  f₁ : Fin g → K
  f₂ : Fin (dim g 2) → K
  p : Fin (dim g 7) → K
  q : Fin (dim g 17) → K

namespace FrameEvaluationData

variable (D : FrameEvaluationData k K g s M)

def evaluationMatrices : FrameEvaluationMatrices k g s M := ⟨D.b, fun j => (D.Q j).val D.X.x, evaluationMatrix3 D.Q D.f₁, evaluationMatrix3 D.Q D.f₂, evaluationMatrix3 D.Q D.p,
  evaluationMatrix3 D.Q fun i => D.X.D (D.p i), evaluationMatrix3 D.Q D.q⟩

def push (X : Frame k' K') (φ : k → k') (Φ : K → K') (sp : Place5 k K → Place5 k' K') : FrameEvaluationData k' K' g s M :=
  ⟨X, fun i => φ (D.b i), fun j => sp (D.Q j), fun i => Φ (D.f₁ i), fun i => Φ (D.f₂ i), fun i => Φ (D.p i),
    fun i => Φ (D.q i)⟩

structure IsWellFormed (N : ℕ) : Prop where
  two : 2 ≤ g
  genus2 : genus2 k K = g
  branch : GoodReductionData D.X D.b
  progressionPlaces : Set.range D.Q = progressionPlaces D.X D.b N
  vanishing_weights : IsEvaluationBound D.X s 32 N
  one : IsSectionBasis D.X 1 D.f₁
  secondForm : IsSectionBasis D.X 2 D.f₂
  p : IsSectionBasis D.X 7 D.p
  q : IsSectionBasis D.X 17 D.q

def wronskian7 (a a' : Fin (dim g 7) → k) (c : Fin (dim g 17) → k) : K :=
  ((∑ i, a i • D.p i) * D.X.D (∑ i, a' i • D.p i) - (∑ i, a' i • D.p i) * D.X.D (∑ i, a i • D.p i)) * ∑ i, c i • D.q i

def gen (t : TripleMinorIndex g M) : K := D.wronskian7 (adjugateRow D.evaluationMatrices.B t.1) (adjugateRow D.evaluationMatrices.B t.2.1) (adjugateRow D.evaluationMatrices.C t.2.2)

end FrameEvaluationData

end ArithmeticCore.BogomolovMiyaokaYauTheory.ActiveKeysBounded.FrameGramIdentities
