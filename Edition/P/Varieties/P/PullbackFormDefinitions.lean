/- Reading edition
Defines chart compositions, local derivatives, compatible endomorphism pairs and pullback
operators, then states pullback form, section representation and operator word bounds with
their reductions.
-/

import P.Varieties.A.AnalyticOperatorModelAxiomBundle

noncomputable section

open Filter Topology Metric Complex MeasureTheory UniformSpace
open Matrix hiding vec
open scoped ContDiff ComplexOrder InnerProductSpace
open SmoothHypersurfaces2 SmoothHypersurfaces2.OperatorModel

namespace ProjectiveVarieties2.OperatorModel

variable {n : ℕ} {Z X : KahlerManifold n}

def chartLocalRep (ψ : Z.M → X.M) (c : ComplexChart n Z.M) (c' : ComplexChart n X.M) : E n → E n := c' ∘ ψ ∘ c.symm
def chartDerivAt (ψ : Z.M → X.M) (z : Z.M) : E n →L[ℝ] E n :=
  fderiv ℝ (chartLocalRep ψ (chartAt (E n) z) (chartAt (E n) (ψ z))) (chartAt (E n) z z)

def Pair (ψ : Z.M → X.M) (c : ComplexChart n Z.M) (c' : ComplexChart n X.M) (z : Z.M) : Prop :=
  IsHolomorphicChart c ∧ IsHolomorphicChart c' ∧ z ∈ c.source ∧ ψ z ∈ c'.source

def IsHolomorphicWithJacobianDensity (ψ : Z.M → X.M) (F : Z.M → ℂ) : Prop := Continuous ψ ∧ ∀ z, ∃ c c', Pair ψ c c' z ∧ IsHolomorphicNear (chartLocalRep ψ c c') (c z) ∧
  IsHolomorphicNear (fun y => (toMatrix5 (toP c' (chartLocalRep ψ c c' y))).det * F (c.symm y)) (c z)

def IsPullbackCompatiblePotential (ψ : Z.M → X.M) (μ : Z.M → E n →L[ℝ] E n) (ν : X.M → E n →L[ℝ] E n) : Prop := IsLocallyDbarExact ν ∧ ∃ w : Z.M → E n, ∀ z,
  ∃ c c' W W', IsLocalRepresentative μ c W z ∧ IsLocalRepresentative ν c' W' (ψ z) ∧
    IsHolomorphicNear (fun y => fromChartDeriv c' (chartLocalRep ψ c c' y) (w (c.symm y)) - fderiv ℝ (chartLocalRep ψ c c') y (W y) + W' (chartLocalRep ψ c c' y)) (c z)

def FormFiberModel.over {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (G : FormFiberModel n V) (ψ : Z.M → X.M) (F : Z.M → ℂ)
    (a : Z.M → V →L[ℂ] V) (z : Z.M) : V := F z • G.Γ (chartDerivAt ψ z) (a z G.top)

def FormFiberModel.operatorWordProduct {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (G : FormFiberModel n V) (l : List (X.M → E n →L[ℝ] E n))
    (x : X.M) : V →L[ℂ] V := (l.map fun ν => G.endoAction (ν x)).prod

def PointwiseTransportFacts : Prop := forallFormModels fun n V _ _ _ G =>
  (∃ C, ∀ (g g' : SquareMatrix n) (A : E n →L[ℝ] E n) (u : V), g.PosDef → g'.PosDef → isComplexLinear A → (∀ w, hermQuadForm g' (A w) ≤ hermQuadForm g w) →
    (G.q (G.Γ A u) (G.σ g (G.Γ A u)) / g.det).re ≤ C * (G.q u (G.σ g' u) / g'.det).re) ∧
  ∀ (τ W w W' : E n → E n) (φ : E n → ℂ) (u : E n → V) (y : E n), IsHolomorphicNear τ y → IsHolomorphicNear φ y → ContDiffAt ℝ ∞ u (τ y) →
    G.zerothOrderOp u (τ y) = 0 → G.zerothOrderOp (fun z => φ z • G.Γ (fderiv ℝ τ z) (u (τ z))) y = 0 ∧
      (ContDiffAt ℝ ∞ W y → ContDiffAt ℝ ∞ W' (τ y) → IsHolomorphicNear (fun z => w z - fderiv ℝ τ z (W z) + W' (τ z)) y →
        ContDiffAt ℝ ∞ (fun z => φ z • G.Γ (fderiv ℝ τ z) (G.conjLinearPart (w z) (u (τ z)))) y ∧
        G.zerothOrderOp (fun z => φ z • G.Γ (fderiv ℝ τ z) (G.conjLinearPart (w z) (u (τ z)))) y =
          G.endoAction (fderiv ℝ W y) (φ y • G.Γ (fderiv ℝ τ y) (u (τ y))) -
            φ y • G.Γ (fderiv ℝ τ y) (G.endoAction (fderiv ℝ W' (τ y)) (u (τ y))))

def PullbackFormProperties : Prop := forAllBundleSetups fun n V _ _ _ G Z => ∀ (X : KahlerManifold n) (ψ : Z.M → X.M) (F : Z.M → ℂ), IsHolomorphicWithJacobianDensity ψ F →
  IsLocallyHolomorphic (n := n) (fun z => F z * (toMatrix5 (chartDerivAt ψ z)).det) ∧ (∀ z, isComplexLinear (chartDerivAt ψ z)) ∧
  Continuous (fun z => ‖F z‖ ^ 2 / (X.g (ψ z)).det.re) ∧ ∀ c c' z, Pair ψ c c' z → IsHolomorphicNear (chartLocalRep ψ c c') (c z) ∧
    IsHolomorphicNear (fun y => (toMatrix5 (toP c' (chartLocalRep ψ c c' y))).det * F (c.symm y)) (c z) ∧
    (∀ a : Z.M → V →L[ℂ] V, G.rep (G.over ψ F a) c (c z) = ((toMatrix5 (toP c' (c' (ψ z)))).det * F z) •
      G.Γ (fderiv ℝ (chartLocalRep ψ c c') (c z)) ((G.Γ (toP c' (c' (ψ z))) * a z * G.Γ (fromChartDeriv c' (c' (ψ z)))) G.top)) ∧
    ∀ l : List (X.M → E n →L[ℝ] E n), (∀ ν ∈ l, IsLocallyDbarExact ν) → ∀ᶠ y in 𝓝 (c' (ψ z)),
      ContDiffAt ℝ ∞ (fun y => G.chartOperator (G.operatorWordProduct l) c' y G.top) y ∧ G.zerothOrderOp (fun y => G.chartOperator (G.operatorWordProduct l) c' y G.top) y = 0

def PullbackSectionRepresentation : Prop := forAllModels fun n _ _ _ _ G Z K => ∀ (X : KahlerManifold n) (ψ : Z.M → X.M) (F : Z.M → ℂ), IsHolomorphicWithJacobianDensity ψ F →
  ∀ (r : ℕ) (b : Fin r → Completion K.S), K.P.IsAdaptedBasis2 b →
    ∀ l : List ((Z.M → E n →L[ℝ] E n) × (X.M → E n →L[ℝ] E n)), (∀ q ∈ l, IsPullbackCompatiblePotential ψ q.1 q.2) →
      ∃ s : K.S, K.ι s = G.over ψ F (fun z => G.operatorWordProduct (l.map Prod.snd) (ψ z)) ∧ K.P.halfDifferentialMinusCommutator s = 0 ∧
        co b s = (l.map fun q => selfOpMatrix b (K.endoAction q.1)).prod *ᵥ co b (K.top fun z => F z * (toMatrix5 (chartDerivAt ψ z)).det)

def PullbackOperatorWordBound : Prop := forallFormModels fun n _ _ _ _ G => ∃ C : ℝ, ∀ (Z X : KahlerManifold n) (K : SectionHilbertModel G Z) (ψ : Z.M → X.M) (F : Z.M → ℂ),
  IsHolomorphicWithJacobianDensity ψ F → (∀ z w, hermQuadForm (X.g (ψ z)) (chartDerivAt ψ z w) ≤ hermQuadForm (Z.g z) w) →
  ∀ (r : ℕ) (b : Fin r → Completion K.S), K.P.IsAdaptedBasis2 b →
    ∀ (l : List ((Z.M → E n →L[ℝ] E n) × (X.M → E n →L[ℝ] E n))) (c : ℝ), (∀ q ∈ l, IsPullbackCompatiblePotential ψ q.1 q.2 ∧
      ∀ x w, hermQuadForm (X.g x) (complexLinearPart3 (q.2 x) w) ≤ c ^ 2 * hermQuadForm (X.g x) w) →
      normSq2 ((l.map fun q => selfOpMatrix b (K.endoAction q.1)).prod *ᵥ co b (K.top fun z => F z * (toMatrix5 (chartDerivAt ψ z)).det)) ≤
        C * ((n * c) ^ 2) ^ l.length * ∫ z, ‖F z‖ ^ 2 / (X.g (ψ z)).det.re ∂K.μ

def HomeomorphicVolumeEqual : Prop := forAllModelPullbacks fun _ _ _ _ _ _ _ _ K₀ K Φ => PreservesKahlerClass Φ → K₀.μ.real Set.univ = K.μ.real Set.univ

structure PullbackBoundReductions : Prop where
  L1 : BaseLaws2 → PointwiseTransportFacts
  L2 : ChartAnalysisLaws → PullbackFormProperties
  SectionRepresentation : ExtendedLaws → PointwiseTransportFacts → PullbackFormProperties → PullbackSectionRepresentation
  ProofInputs3 : ExtendedLaws → PointwiseTransportFacts → PullbackFormProperties → PullbackSectionRepresentation → PullbackOperatorWordBound
  VolumeEquality : ExtendedLaws → HomeomorphicVolumeEqual

theorem PullbackBoundReductions.outputMatrix (R : PullbackBoundReductions) (h : ExtendedLaws) : PullbackOperatorWordBound ∧ HomeomorphicVolumeEqual :=
  have l1 := R.L1 h.toChartAnalysisLaws.toBaseLaws2
  have hLOne := R.L2 h.toChartAnalysisLaws
  ⟨R.ProofInputs3 h l1 hLOne (R.SectionRepresentation h l1 hLOne), R.VolumeEquality h⟩

end ProjectiveVarieties2.OperatorModel
