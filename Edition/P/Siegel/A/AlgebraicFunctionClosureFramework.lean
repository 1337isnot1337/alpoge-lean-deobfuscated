/- Reading edition
Formulates closure properties of functions algebraic over coordinates, identity
principles, transcendence bases, separable defining systems, and the implicit and section
data attached to an analytic arc in a uniformized domain.
-/

import Mathlib
import P.Siegel.A.AtypicalAnalyticFrameworkAssembly
set_option autoImplicit false
noncomputable section
namespace Siegel2.AnalyticUniformization
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def isZariskiDenseOn {E d : Type} (D : Set E) (a : E → d → ℂ) : Prop :=
  ∀ P : MvPolynomial d ℂ, (∀ w ∈ D, MvPolynomial.eval (a w) P = 0) → P = 0
structure GenericArcInDomain {d : Type} [Fintype d] (a : ℂ → d → ℂ) (Δ : Set ℂ) (D : Set (d → ℂ)) : Prop where
  isOpenDomain : IsOpen D
  conv : Convex ℝ D
  isOpen : IsOpen Δ
  ne : Δ.Nonempty
  hAnalytic2 : AnalyticOnNhd ℂ a Δ
  maps : Set.MapsTo a Δ D
  ind : ∀ u ∈ Δ, isAlgIndependentGerm u a
def isLieSubalgebra {n : Type} [Fintype n] (𝔥 : Submodule ℂ (Matrix n n ℂ)) : Prop := ∀ a ∈ 𝔥, ∀ b ∈ 𝔥, a * b - b * a ∈ 𝔥
section
variable {g : ℕ} {m d1 d2 : Type} [Fintype m] [Fintype d1] [Fintype d2] {U : Uniform2 g m} {v1 : Point3 g}
def LocalChartModel.G (C : LocalChartModel U v1) (v : Point3 g) : MatrixFamily g ℂ := (C.μ v)⁻¹ • C.baseForm v
structure FrameReduction (C : LocalChartModel U v1) (α : ℂ → Point3 g) (ρ : ℝ) (a : ℂ → d1 ⊕ d2 → ℂ) : Prop where
  pos : 0 < ρ
  analytic : AnalyticOnNhd ℂ α (ball 0 ρ)
  mem : Set.MapsTo α (ball 0 ρ) C.W
  analyticOnNhd_of_differentiableOn : AnalyticOnNhd ℂ a (ball 0 ρ)
  ind : isZariskiDenseOn (ball 0 ρ) a
  ne : Nonempty d1
  coordAnalytic : ∀ p, isAlgebraicOver (ball 0 ρ) (fun u i => a u (.inl i)) (fun u => α u p)
  exists_poly_eval_ne_zero : ∀ j, isAlgebraicOver (ball 0 ρ) (fun u i => a u (.inl i)) (fun u => U.x (α u) j)
  analytic_entries : ∀ i j, isAlgebraicOver (ball 0 ρ) a (fun u => C.G (α u) i j)
structure LocalChartData3 (C : LocalChartModel U v1) (α : ℂ → Point3 g) (ρ : ℝ) (a : ℂ → d1 ⊕ d2 → ℂ) where
  Δ : Set ℂ
  D : Set (d1 ⊕ d2 → ℂ)
  Q : DefiningMatrices (d1 ⊕ d2) (m ⊕ hNLeMul3 g × hNLeMul3 g)
  σ : (d1 ⊕ d2 → ℂ) → Point3 g
  ξ : (d1 ⊕ d2 → ℂ) → m → ℂ
  hgZero2 : (d1 ⊕ d2 → ℂ) → MatrixFamily g ℂ
  arithmetic_action_preserves_curve : GenericArcInDomain a Δ D
  sub : Δ ⊆ ball 0 ρ
  sigma_equivariant : ∀ u ∈ Δ, ∃ i, deriv (fun t => a t (.inl i)) u ≠ 0
  hAnalyticLeft : AnalyticOnNhd ℂ σ D
  hAnalyticMiddle : AnalyticOnNhd ℂ ξ D
  coeff_mem6 : matrixAnalyticOn ℂ hgZero2 D
  hPolynomialLeft : ∀ p, isAlgebraicFunction D fun w => σ w p
  frameEquations : ∀ w ∈ D, MvPolynomial.eval w Q.h ≠ 0 ∧
    ∀ j, polyEvalAt (Q.P j) w (Sum.elim (ξ w) (fun e : hNLeMul3 g × hNLeMul3 g => hgZero2 w e.1 e.2) j) = 0
  val : ∀ u ∈ Δ, σ (a u) = α u ∧ ξ (a u) = U.x (α u) ∧ hgZero2 (a u) = C.G (α u)
structure GaussianRayAgreement (C : LocalChartModel U v1) (α : ℂ → Point3 g) (ρ : ℝ) (a : ℂ → d1 ⊕ d2 → ℂ) extends LocalChartData3 C α ρ a where
  s : (d1 ⊕ d2 → ℂ) → Point3 g
  analytic3 : AnalyticOnNhd ℂ s D
  mem_props : ∀ w ∈ D, s w ∈ C.W ∧ (hgZero2 w).det ≠ 0 ∧ ∀ p, U.x (s w) (C.f p) = ξ w (C.f p)
  extensionCandidates : ∀ u ∈ Δ, s (a u) = α u
def GaussianRayAgreement.c {C : LocalChartModel U v1} {α : ℂ → Point3 g} {ρ : ℝ} {a : ℂ → d1 ⊕ d2 → ℂ} (X : GaussianRayAgreement C α ρ a)
    (w : d1 ⊕ d2 → ℂ) : MatrixFamily g ℂ := X.hgZero2 w * (C.G (X.s w))⁻¹
end

def hPos13 : Prop := ∀ (E d : Type) (D : Set E) (a : E → d → ℂ),
  (∀ (κ : Type) (φ : E → κ → ℂ) (R : MvPolynomial κ ℂ), (∀ k, isAlgebraicOver D a fun w => φ w k) →
    isAlgebraicOver D a fun w => MvPolynomial.eval (φ w) R) ∧
  (∀ R : MvPolynomial d ℂ, isAlgebraicOver D a fun w => MvPolynomial.eval (a w) R) ∧
  (∀ φ ψ, isAlgebraicOver D a φ → isAlgebraicOver D a ψ → isAlgebraicOver D a (fun w => φ w + ψ w) ∧ isAlgebraicOver D a (fun w => φ w * ψ w)) ∧
  (∀ φ, isAlgebraicOver D a φ → (∀ w ∈ D, φ w ≠ 0) → isAlgebraicOver D a fun w => (φ w)⁻¹) ∧
  (∀ φ (h : MvPolynomial d ℂ), h ≠ 0 → isAlgebraicOver D a (fun w => MvPolynomial.eval (a w) h * φ w) → isAlgebraicOver D a φ) ∧
  ∀ (κ : Type) (ξ : E → κ → ℂ) (φ : E → ℂ) (R : Polynomial (MvPolynomial κ ℂ)), (∀ k, isAlgebraicOver D a fun w => ξ w k) →
    isAlgebraicOver D a φ → isAlgebraicOver D a fun w => polyEvalAt R (ξ w) (φ w)
def hNPos4 : Prop := ∀ (d : Type) [Fintype d],
  (∀ (D : Set (d → ℂ)) (δ : (d → ℂ) → ℂ) (a : ℂ → d → ℂ) (u0 : ℂ), IsOpen D → IsPreconnected D →
    AnalyticOnNhd ℂ δ D → isAlgebraicFunction D δ → isAlgIndependentGerm u0 a → (∀ᶠ u in 𝓝 u0, a u ∈ D ∧ δ (a u) = 0) → ∀ w ∈ D, δ w = 0) ∧
  ∀ (Δ : Set ℂ) (a : ℂ → d → ℂ), IsPreconnected Δ → AnalyticOnNhd ℂ a Δ → isZariskiDenseOn Δ a → ∀ u ∈ Δ, isAlgIndependentGerm u a
def algebraicRelationRestricts : Prop := ∀ (κ : Type) [Fintype κ] (W T : Set (κ → ℂ)) (x : (κ → ℂ) → κ → ℂ) (φ : (κ → ℂ) → ℂ),
  IsOpen W → AnalyticOnNhd ℂ x W → (∀ v ∈ W, Function.Injective (fderiv ℂ x v)) → ContinuousOn φ W →
    isAlgebraicOver W x φ → T ⊆ W → T.Nonempty → ∃ R : Polynomial (MvPolynomial κ ℂ),
      (∃ v ∈ T, R.map (MvPolynomial.eval (x v)) ≠ 0) ∧ ∀ v ∈ T, polyEvalAt R (x v) (φ v) = 0
def relationFromInverseFunction : Prop := InverseFunctionTheorem2 → algebraicRelationRestricts
def algebraicityFromRelation : Prop := ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (d κ : Type) (D : Set E)
  (a : E → d → ℂ) (ξ : E → κ → ℂ) (φ : E → ℂ) (R : Polynomial (MvPolynomial κ ℂ)), IsOpen D → IsPreconnected D →
    (∀ i, AnalyticOnNhd ℂ (fun w => a w i) D) → (∀ k, AnalyticOnNhd ℂ (fun w => ξ w k) D ∧ isAlgebraicOver D a fun w => ξ w k) →
    (∃ w ∈ D, R.map (MvPolynomial.eval (ξ w)) ≠ 0) → (∀ w ∈ D, polyEvalAt R (ξ w) (φ w) = 0) → isAlgebraicOver D a φ
def algebraicityFromClosure : Prop := hPos13 → algebraicityFromRelation
def existsTranscendenceBasis : Prop := ∀ (E ι : Type) [Fintype ι] (D : Set E) (f : E → ι → ℂ),
  (D.Nonempty → ∃ s : Finset ι, isZariskiDenseOn D (fun w (i : s) => f w i.1) ∧
    ∀ j, isAlgebraicOver D (fun w (i : s) => f w i.1) fun w => f w j) ∧
  ∀ (d : Type) (a : E → d → ℂ), isZariskiDenseOn D a → ∃ s : Finset ι,
    isZariskiDenseOn D (fun w => Sum.elim (a w) fun i : s => f w i.1) ∧
      ∀ j, isAlgebraicOver D (fun w => Sum.elim (a w) fun i : s => f w i.1) fun w => f w j
def existsSeparableSystem : Prop := ∀ (d ι : Type) [Fintype ι] (P : ι → Polynomial (MvPolynomial d ℂ)), (∀ j, P j ≠ 0) →
  ∃ Q : DefiningMatrices d ι, ∀ j, ∃ n, 0 < n ∧ P j ∣ Q.P j ^ n
def hSmulUnit : Prop := (∀ (d : Type) [Fintype d] (D : Set (d → ℂ)) (φ : (d → ℂ) → ℂ) (z : d → ℂ), IsOpen D →
    AnalyticOnNhd ℂ φ D → isAlgebraicFunction D φ → isAlgebraicFunction D fun w => fderiv ℂ φ w z) ∧
  ∀ (d1 d2 : Type) [Fintype d1] [Fintype d2] (D : Set (d1 ⊕ d2 → ℂ)) (φ : (d1 ⊕ d2 → ℂ) → ℂ), IsOpen D →
    AnalyticOnNhd ℂ φ D → isAlgebraicOver D (fun w i => w (.inl i)) φ →
      ∀ w ∈ D, ∀ z : d1 ⊕ d2 → ℂ, (∀ i, z (.inl i) = 0) → fderiv ℂ φ w z = 0
def derivativeAlgebraicityFromInputs : Prop := hPos13 → existsSeparableSystem → hSmulUnit
def NormalizedEvaluationBound : Prop := ∀ (g : ℕ) (m : Type) [Fintype m] (U : Uniform2 g m) (α : ℂ → Point3 g) (C : LocalChartModel U (α 0)),
  AnalyticAt ℂ α 0 → ¬ (∀ᶠ u in 𝓝 (0 : ℂ), α u = α 0) →
    ∃ (s : Finset (archimedeanSum g ⊕ archimedeanSum g)) (t : Finset (hNLeMul3 g × hNLeMul3 g)) (ρ : ℝ) (a : ℂ → s ⊕ t → ℂ), FrameReduction C α ρ a ∧
      isAlgIndependentGerm 0 fun u (i : s) => Sum.elim (α u) (fun p => U.x (α u) (C.f p)) i.1
def EvaluationBoundFromTransfer : Prop := hNPos4 → algebraicRelationRestricts → algebraicityFromRelation → existsTranscendenceBasis → NormalizedEvaluationBound
def ImplicitDataFromFrame : Prop := ∀ (g : ℕ) (m d1 d2 : Type) [Fintype m] [Fintype d1] [Fintype d2] (U : Uniform2 g m) (v1 : Point3 g)
  (C : LocalChartModel U v1) (α : ℂ → Point3 g) (ρ : ℝ) (a : ℂ → d1 ⊕ d2 → ℂ), FrameReduction C α ρ a → Nonempty (LocalChartData3 C α ρ a)
def ImplicitDataFromInputs : Prop := ArithmeticComputability → hNPos4 → existsSeparableSystem → ImplicitDataFromFrame
def SectionDataFromImplicit : Prop := ∀ (g : ℕ) (m d1 d2 : Type) [Fintype m] [Fintype d1] [Fintype d2] (U : Uniform2 g m) (v1 : Point3 g)
  (C : LocalChartModel U v1) (α : ℂ → Point3 g) (ρ : ℝ) (a : ℂ → d1 ⊕ d2 → ℂ), FrameReduction C α ρ a → LocalChartData3 C α ρ a → Nonempty (GaussianRayAgreement C α ρ a)
def SectionDataFromInputs : Prop := hNeg → InverseFunctionTheorem2 → SectionDataFromImplicit
def SectionDataProperties : Prop := ∀ (g : ℕ) (m d1 d2 : Type) [Fintype m] [Fintype d1] [Fintype d2] (U : Uniform2 g m) (v1 : Point3 g)
  (C : LocalChartModel U v1) (α : ℂ → Point3 g) (ρ : ℝ) (a : ℂ → d1 ⊕ d2 → ℂ), FrameReduction C α ρ a → ∀ X : GaussianRayAgreement C α ρ a, ∀ w ∈ X.D,
    U.x (X.s w) = X.ξ w ∧ (X.hgZero2 w).toBlocks₁₂ = sym (X.σ w) * (X.hgZero2 w).toBlocks₂₂ ∧
    ∀ z : d1 ⊕ d2 → ℂ, (∀ i, z (.inl i) = 0) → fderiv ℂ X.σ w z = 0 ∧ fderiv ℂ X.s w z = 0
def SectionDataPropertiesFromInputs : Prop := hPos13 → hNPos4 → algebraicRelationRestricts → algebraicityFromRelation → hSmulUnit → SectionDataProperties
def BlockDerivativeFormula : Prop := ∀ (g : ℕ) (m d1 d2 : Type) [Fintype m] [Fintype d1] [Fintype d2] [DecidableEq d1] [DecidableEq d2]
  (U : Uniform2 g m) (v1 : Point3 g) (C : LocalChartModel U v1) (α : ℂ → Point3 g) (ρ : ℝ) (a : ℂ → d1 ⊕ d2 → ℂ) (X : GaussianRayAgreement C α ρ a),
    matrixAnalyticOn ℂ X.c X.D ∧ (∀ w ∈ X.D, (X.c w).det ≠ 0) ∧ (∀ u ∈ X.Δ, X.c (a u) = 1) ∧
    (∀ i p q, isAlgebraicFunction X.D fun w => logDeriv2 X.c i w p q) ∧ ∀ w ∈ X.D, ∀ i, fderiv ℂ X.s w (Pi.single i 1) = 0 →
      logDeriv2 X.c i w = hNoPrimeFactor ℂ X.hgZero2 w (Pi.single i 1) * (X.hgZero2 w)⁻¹
def TransitionMatrixFromInputs : Prop := hNeg → MatrixInvDetDerivative → hPos13 → algebraicRelationRestricts → algebraicityFromRelation → hSmulUnit → BlockDerivativeFormula
end Siegel2.AnalyticUniformization
