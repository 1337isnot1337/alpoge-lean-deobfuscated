/- Reading edition
Defines product charts, Kähler potential conditions, pulled-back Fubini–Study metrics and
many analytic and operator-bound hypotheses, packaging them with reduction implications
into a combined input structure.
-/

import P.Varieties.C.CyclicCoverAndDeformationFramework
import P.Varieties.P.PullbackFormDefinitions
import P.Varieties.P.ProjectiveIdealSaturationAndSmoothness

noncomputable section

open MvPolynomial Topology SmoothHypersurfaces2 MeasureTheory UniformSpace
open Filter hiding map
open Matrix hiding vec
open scoped InnerProductSpace ContDiff ComplexOrder

namespace ProjectiveVarieties2.OperatorModel
open SmoothHypersurfaces2.OperatorModel

variable {n m r N : ℕ}

def flattenTuple (y : Fin r → E n) : E (r * n) := fun a => y (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm a).2
def blockComponent2 (y : E (r * n)) (i : Fin r) : E n := fun j => y (finProdFinEquiv (i, j))

def IsProductChart {X : KahlerManifold n} {Y : KahlerManifold (r * n)} (π : Y.M ≃ₜ (Fin r → X.M)) (c : Fin r → ComplexChart n X.M) (c' : ComplexChart (r * n) Y.M) : Prop :=
  c'.source = {y | ∀ i, π y i ∈ (c i).source} ∧ ∀ y ∈ c'.source, c' y = flattenTuple fun i => c i (π y i)

structure IsProductManifold (X : KahlerManifold n) (Y : KahlerManifold (r * n)) (π : Y.M ≃ₜ (Fin r → X.M)) : Prop where
  chartAt_pair : ∀ y, IsProductChart π (fun i => chartAt (E n) (π y i)) (chartAt (E (r * n)) y)
  g : ∀ y w, hermQuadForm (Y.g y) w = ∑ i, hermQuadForm (X.g (π y i)) (blockComponent2 w i)

def chartTransitionMap {Z : KahlerManifold m} {X : KahlerManifold n} (ψ : Z.M → X.M) (c : ComplexChart m Z.M) (c' : ComplexChart n X.M) : E m → E n := c' ∘ ψ ∘ c.symm

def IsMultiPullbackForm {Z : KahlerManifold (r * n)} {X : KahlerManifold n} (ψ : Fin r → Z.M → X.M) (Ω : Z.M → ℂ) : Prop := (∀ i, Continuous (ψ i)) ∧ ∀ z,
  ∃ (c : ComplexChart (r * n) Z.M) (c' : Fin r → ComplexChart n X.M) (f : E (r * n) → ℂ), IsHolomorphicChart c ∧ z ∈ c.source ∧ IsHolomorphicNear f (c z) ∧
    (∀ i, IsHolomorphicChart (c' i) ∧ ψ i z ∈ (c' i).source ∧ IsHolomorphicNear (chartTransitionMap (ψ i) c (c' i)) (c z)) ∧
    ∀ᶠ y in 𝓝 (c z), chartDensity Ω c y = f y * (toMatrix5 (fderiv ℝ (fun y => flattenTuple fun i => chartTransitionMap (ψ i) c (c' i) y) y)).det

def IsMultiCompatiblePair {Z : KahlerManifold m} {X : KahlerManifold n} (ψ : Fin r → Z.M → X.M) (μ : Z.M → E m →L[ℝ] E m) (ν : X.M → E n →L[ℝ] E n) : Prop :=
  IsLocallyDbarExact ν ∧ ∃ w : Fin r → Z.M → E n, ∀ z, ∃ c W, IsLocalRepresentative μ c W z ∧ ∀ i, ∃ c' W', IsLocalRepresentative ν c' W' (ψ i z) ∧
    IsHolomorphicNear (fun y => fromChartDeriv c' (chartTransitionMap (ψ i) c c' y) (w i (c.symm y)) - fderiv ℝ (chartTransitionMap (ψ i) c c') y (W y) +
      W' (chartTransitionMap (ψ i) c c' y)) (c z)

def IsKaehlerMetric (Z : KahlerManifold n) (g : Z.M → SquareMatrix n) : Prop :=
  (∀ x, (g x).PosDef) ∧ ∀ x : Z.M, ∃ c θ, IsHolomorphicChart c ∧ x ∈ c.source ∧ IsLocalKahlerPrimitive (chartMetric g c) θ (c x)
abbrev KahlerManifold.withMetric (Z : KahlerManifold n) (g : Z.M → SquareMatrix n) (h : IsKaehlerMetric Z g) : KahlerManifold n := { Z with g := g, pos := h.1, distancePotential := h.2 }

def MetricsCohomologous {Z₀ Z : KahlerManifold n} (g₀ : Z₀.M → SquareMatrix n) (g : Z.M → SquareMatrix n) (Φ : Z₀.M ≃ₜ Z.M) : Prop := ∃ η : Z₀.M → E n →L[ℝ] ℂ,
  ∀ x (c₀ : ComplexChart n Z₀.M) (c : ComplexChart n Z.M), IsHolomorphicChart c₀ → IsHolomorphicChart c → x ∈ c₀.source → Φ x ∈ c.source →
    ∃ (hBase64 θ : E n → Fin n → ℂ) (ψ : E n → ℂ), IsLocalKahlerPrimitive (chartMetric g₀ c₀) hBase64 (c₀ x) ∧ IsLocalKahlerPrimitive (chartMetric g c) θ (c (Φ x)) ∧
      ∀ᶠ y in 𝓝 (c₀ x), ContDiffAt ℝ ∞ ψ y ∧ chartCovector η c₀ y =
        ∑ j, θ (c (Φ (c₀.symm y))) j • (coordProj2 j ∘L translateWitt c₀ (pullbackChart Φ c) y) - ∑ j, hBase64 y j • coordProj2 j + fderiv ℝ ψ y

def IsLocalAnalyticLift {Z : KahlerManifold n} (e : Z.M → SquareMatrix N) (c : ComplexChart n Z.M) (q : E n → E N) (x : Z.M) : Prop := IsHolomorphicChart c ∧ x ∈ c.source ∧
  ∀ᶠ y in 𝓝 (c x), AnalyticAt ℂ q y ∧ q y ≠ 0 ∧ projectorMatrix (q y) = e (c.symm y)
def IsPulledBackFubiniStudy {Z : KahlerManifold n} (e : Z.M → SquareMatrix N) (γ : Z.M → SquareMatrix n) : Prop := (∀ x, (γ x).PosSemidef ∧
    ∀ c : ComplexChart n Z.M, IsHolomorphicChart c → x ∈ c.source → ∃ q, IsLocalAnalyticLift e c q x) ∧
  ∀ c q x, IsLocalAnalyticLift e c q x → chartMetric γ c =ᶠ[𝓝 (c x)] pullbackMetricMatrix q ∧ IsLocalKahlerPrimitive (chartMetric γ c) (distancePotential q) (c x)

def SectionHilbertModel.wordCoords {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {G : FormFiberModel n V} {Z : KahlerManifold n} (K : SectionHilbertModel G Z)
    (b : Fin r → Completion K.S) (l : List (Z.M → E n →L[ℝ] E n)) (Ω : Z.M → ℂ) : Fin r → ℂ :=
  (l.map fun μ => selfOpMatrix b (K.endoAction μ)).prod *ᵥ co b (K.top Ω)

def ProductManifoldExists : Prop := ∀ (n r : ℕ) (X : KahlerManifold n), ∃ (Y : KahlerManifold (r * n)) (π : Y.M ≃ₜ (Fin r → X.M)), IsProductManifold X Y π
def ProductChartProperties : Prop := ∀ (n r : ℕ) (X : KahlerManifold n) (Y : KahlerManifold (r * n)) (π : Y.M ≃ₜ (Fin r → X.M)), IsProductManifold X Y π →
  (∀ c : Fin r → ComplexChart n X.M, (∃ c', IsProductChart π c c') ∧ ∀ c', IsProductChart π c c' → (∀ i, IsHolomorphicChart (c i)) → IsHolomorphicChart c' ∧
    ∀ y ∈ c'.source, ∀ w, toP c' (c' y) w = flattenTuple (fun i => toP (c i) (c i (π y i)) (blockComponent2 w i)) ∧
      fromChartDeriv c' (c' y) w = flattenTuple fun i => fromChartDeriv (c i) (c i (π y i)) (blockComponent2 w i)) ∧
  ∀ ν : X.M → E n →L[ℝ] E n, ∃ ν' : Y.M → E (r * n) →L[ℝ] E (r * n),
    (∀ (c : Fin r → ComplexChart n X.M) c' (W : Fin r → E n → E n) y, IsProductChart π c c' → (∀ i, IsLocalRepresentative ν (c i) (W i) (π y i)) →
      IsLocalRepresentative ν' c' (fun z => flattenTuple fun i => W i (blockComponent2 z i)) y) ∧
    ∀ a : ℝ, (∀ x w, hermQuadForm (X.g x) (complexLinearPart3 (ν x) w) ≤ a ^ 2 * hermQuadForm (X.g x) w) →
      ∀ y w, hermQuadForm (Y.g y) (complexLinearPart3 (ν' y) w) ≤ a ^ 2 * hermQuadForm (Y.g y) w

def FormFactorsThroughPullback : Prop := ∀ (n : ℕ) (Z X : KahlerManifold n) (ψ : Z.M → X.M) (Ω : Z.M → ℂ), Continuous ψ →
  (∀ z, ∃ c c', ∃ f : E n → ℂ, Pair ψ c c' z ∧ IsHolomorphicNear (chartLocalRep ψ c c') (c z) ∧ IsHolomorphicNear f (c z) ∧
    ∀ᶠ y in 𝓝 (c z), chartDensity Ω c y = f y * (toMatrix5 (fderiv ℝ (chartLocalRep ψ c c') y)).det) →
    ∃ F, IsHolomorphicWithJacobianDensity ψ F ∧ Ω = fun z => F z * (toMatrix5 (chartDerivAt ψ z)).det

def PotentialPullbackCompatible : Prop := ∀ (n : ℕ) (g : E n → SquareMatrix n) (θ : E n → Fin n → ℂ) (τ : E n → E n) (y₀ : E n), IsHolomorphicNear τ y₀ →
  IsLocalKahlerPrimitive g θ (τ y₀) → IsLocalKahlerPrimitive (fun y => pull (fderiv ℝ τ y) (g (τ y))) (fun y => θ (τ y) ᵥ* toMatrix5 (fderiv ℝ τ y)) y₀
def PerturbedPullbackMetricFacts : Prop := ∀ (n : ℕ) (Z X : KahlerManifold n) (ψ : Z.M → X.M) (F : Z.M → ℂ), IsHolomorphicWithJacobianDensity ψ F →
  (∀ ε > (0 : ℝ), IsKaehlerMetric Z fun z => pull (chartDerivAt ψ z) (X.g (ψ z)) + (ε : ℂ) • Z.g z) ∧
  Continuous fun q : ℝ × Z.M => (pull (chartDerivAt ψ q.2) (X.g (ψ q.2)) + (q.1 : ℂ) • Z.g q.2).det.re / (Z.g q.2).det.re

def MetricChangeVolumeComparison : Prop := forAllModels fun n _ _ _ _ G Z K => ∀ (g : Z.M → SquareMatrix n) (h : IsKaehlerMetric Z g) (K' : SectionHilbertModel G (Z.withMetric g h)),
  (∀ F : Z.M → ℝ, Continuous F → ∫ x : (Z.withMetric g h).M, F x ∂K'.μ = ∫ x, F x * ((g x).det.re / (Z.g x).det.re) ∂K.μ) ∧
  ∀ (r r' : ℕ) (b : Fin r → Completion K.S) (b' : Fin r' → Completion K'.S) (l : List (Z.M → E n →L[ℝ] E n)) (Ω : Z.M → ℂ),
    K.P.IsAdaptedBasis2 b → K'.P.IsAdaptedBasis2 b' → IsLocallyHolomorphic (n := n) Ω → (∀ μ ∈ l, IsLocallyDbarExact μ ∧ IsAdEigenvector (selfOpMatrix b K.P.T) (selfOpMatrix b (K.endoAction μ)) (-2)) →
      normSq2 (K.wordCoords b l Ω) ≤ normSq2 (K'.wordCoords b' l Ω)

def PullbackOperatorPowerBound : Prop := forallFormModels fun n _ _ _ _ G => ∃ C ≥ (1 : ℝ), ∀ (Z X : KahlerManifold n) (K : SectionHilbertModel G Z) (ψ : Z.M → X.M)
  (F : Z.M → ℂ) (r : ℕ) (b : Fin r → Completion K.S) (l : List ((Z.M → E n →L[ℝ] E n) × (X.M → E n →L[ℝ] E n))) (a : ℝ),
    IsHolomorphicWithJacobianDensity ψ F → K.P.IsAdaptedBasis2 b → (∀ q ∈ l, IsPullbackCompatiblePotential ψ q.1 q.2 ∧ IsAdEigenvector (selfOpMatrix b K.P.T) (selfOpMatrix b (K.endoAction q.1)) (-2) ∧
      ∀ x w, hermQuadForm (X.g x) (complexLinearPart3 (q.2 x) w) ≤ a ^ 2 * hermQuadForm (X.g x) w) →
      normSq2 (K.wordCoords b (l.map Prod.fst) fun z => F z * (toMatrix5 (chartDerivAt ψ z)).det) ≤
        C * ((n * a) ^ 2) ^ l.length * normSq2 (K.wordCoords b [] fun z => F z * (toMatrix5 (chartDerivAt ψ z)).det)
def MultiPullbackOperatorPowerBound : Prop := ∀ (n r m : ℕ) (G : FormFiberModel (r * n) (Fin m → ℂ)), ∃ C ≥ (0 : ℝ), ∀ (Z : KahlerManifold (r * n)) (X : KahlerManifold n)
  (K : SectionHilbertModel G Z) (ψ : Fin r → Z.M → X.M) (Ω : Z.M → ℂ) (k : ℕ) (b : Fin k → Completion K.S) (j : ℕ)
  (μ : Fin j → Z.M → E (r * n) →L[ℝ] E (r * n)) (ν : Fin j → X.M → E n →L[ℝ] E n) (a : ℝ), IsMultiPullbackForm ψ Ω → K.P.IsAdaptedBasis2 b →
    (∀ i, IsMultiCompatiblePair ψ (μ i) (ν i) ∧ IsAdEigenvector (selfOpMatrix b K.P.T) (selfOpMatrix b (K.endoAction (μ i))) (-2) ∧
      ∀ x w, hermQuadForm (X.g x) (complexLinearPart3 (ν i x) w) ≤ a ^ 2 * hermQuadForm (X.g x) w) →
      normSq2 (K.wordCoords b (List.ofFn μ) Ω) ≤ ((C * a) ^ j) ^ 2 * normSq2 (K.wordCoords b [] Ω)

def CohomologousVolumeInvariance : Prop := forAllModelPullbacks fun n _ _ _ _ _ Z₀ Z K₀ K Φ => PreservesKahlerClass Φ →
  ∀ (r : ℕ) (γ₀ : Fin r → Z₀.M → SquareMatrix n) (γ : Fin r → Z.M → SquareMatrix n),
  (∀ i, MetricsCohomologous (γ₀ i) (γ i) Φ ∧ (∀ x, (γ₀ i x).PosSemidef) ∧ ∀ x, (γ i x).PosSemidef) →
    ∫ x, (∑ i, γ₀ i x).det.re / (Z₀.g x).det.re ∂K₀.μ = ∫ x, (∑ i, γ i x).det.re / (Z.g x).det.re ∂K.μ

def PullbackMetricExists : Prop := ∀ (n N : ℕ) (Z : KahlerManifold n) (e : Z.M → SquareMatrix N), (∀ x, ∃ c q, IsLocalAnalyticLift e c q x) → ∃ γ, IsPulledBackFubiniStudy e γ
def PullbackMetricsCohomologous : Prop := ∀ (n N : ℕ) (Z₀ Z : KahlerManifold n) (e₀ : Z₀.M → SquareMatrix N) (e : Z.M → SquareMatrix N) γ₀ γ (Φ : Z₀.M ≃ₜ Z.M),
  IsPulledBackFubiniStudy e₀ γ₀ → IsPulledBackFubiniStudy e γ → PullbackChartsSmooth Φ → (∀ x, trace (e₀ x * e (Φ x)) ≠ 0) → MetricsCohomologous γ₀ γ Φ

def FamilyOperatorWeightProperty : Prop := forallFormModels fun n _ _ _ _ G => ∀ Z₀ : KahlerManifold n, forallBases fun B _ _ _ => ∀ (O : Set B) (Z : B → KahlerManifold n) Φ μ 𝓢,
  IsHolomorphicFamily2 O Z Z₀ Φ μ 𝓢 → ∀ t ∈ O, ∀ (K : SectionHilbertModel G (Z t)) (r : ℕ) (b : Fin r → Completion K.S), K.P.IsAdaptedBasis2 b → ∀ v,
    IsAdEigenvector (selfOpMatrix b K.P.T) (selfOpMatrix b (K.endoAction (μ t v))) (-2)
def LogNormCurvatureBound : Prop := forallVariationData fun _ _ _ _ _ _ O θ 𝓗 => ∀ s ∈ O, ∀ x ∈ 𝓗 s, x s ≠ 0 → ∀ w,
  HasLogSupport (fun t => normSq2 (x (s + t • w))) 0 (-(normSq2 (θ s w *ᵥ x s) / normSq2 (x s)))

def PerturbedDeterminantContinuous : Prop := ∀ (n : ℕ) (Z : KahlerManifold n) (γ : Z.M → SquareMatrix n),
  (∀ x, ∃ c : ComplexChart n Z.M, IsHolomorphicChart c ∧ x ∈ c.source ∧ ContinuousAt (chartMetric γ c) (c x)) →
    Continuous fun q : ℝ × Z.M => (γ q.2 + (q.1 : ℂ) • Z.g q.2).det.re / (Z.g q.2).det.re

def AnalyticLiftFactorization : Prop := ∀ (m n N : ℕ) (p : E n → E N) (τ : E m → E n) (q : E m → E N) (y : E m), IsConeImmersionAt p (τ y) →
  AnalyticAt ℂ q y → (ContinuousAt τ y → q y ≠ 0 → (∀ᶠ z in 𝓝 y, projectorMatrix (q z) = projectorMatrix (p (τ z))) → AnalyticAt ℂ τ y ∧
      ∃ s : E m → ℂ, AnalyticAt ℂ s y ∧ ∀ᶠ z in 𝓝 y, s z ≠ 0 ∧ q z = s z • p (τ z)) ∧
    (AnalyticAt ℂ τ y → (∀ᶠ z in 𝓝 y, ∃ (a : ℂ) (u : E n), q z = a • p (τ z) + fderiv ℂ p (τ z) u) →
      AnalyticAt ℂ (fun z => tangentProjection2 p (fun _ => q z) (τ z)) y)

def SquareNormIntegralCoverBound : Prop := forAllModels fun n _ _ _ _ _ Z K => ∀ Ω : Z.M → ℂ, IsLocallyHolomorphic (n := n) Ω →
  Continuous (fun x => ‖Ω x‖ ^ 2 / (Z.g x).det.re) ∧ ∀ (A : ℕ → Set Z.M) (B : ℕ → Set (E n)) (f : ℕ → E n → ℂ),
    (∀ x, ∃ i, x ∈ A i) → (∀ i, MeasurableSet (B i) ∧ ((A i).Nonempty → ∃ c : ComplexChart n Z.M, IsHolomorphicChart c ∧
      A i = c.source ∩ c ⁻¹' B i ∧ ∀ x ∈ A i, chartDensity Ω c (c x) = f i (c x))) →
    ENNReal.ofReal (∫ x, ‖Ω x‖ ^ 2 / (Z.g x).det.re ∂K.μ) ≤ ∑' i, ∫⁻ y in B i, ‖f i y‖ₑ ^ 2

def TangentConeCurveCriterion : Prop := ∀ (n N k d a b : ℕ) (J : Type) [Fintype J] (U : Set (E k)) (G : E k → J → ComplexPolynomial N),
  ProjectiveVarieties2.HolomorphicSmoothFamily n d a b U G → ∀ y ∈ U, ∀ x ∈ vanishingLocus2 (G y), ∀ v ν, (∀ j, dirDerivAt (G y) x ν j + eval x (isVector_sum_elim d G y v j) = 0) ↔
    ∃ γ : ℂ → E N, HasDerivAt γ ν 0 ∧ γ 0 = x ∧ ∀ᶠ t in 𝓝 (0 : ℂ), γ t ∈ vanishingLocus2 (G (y + t • v))

def ProjectiveConeFacts : Prop := ∀ (N : ℕ) (J : Type) (G : J → ComplexPolynomial N) (x : E N), (On2 (gen G) (RingHom.id ℂ) x ↔ x ∈ vanishingLocus2 G) ∧
  (x ∈ vanishingLocus2 G → ∀ w, w ∈ ProjectiveVarieties2.tangent2 (gen G) (RingHom.id ℂ) x ↔ dirDerivAt G x w = 0) ∧ (∀ a : ℂ, a ≠ 0 → projectorMatrix (a • x) = projectorMatrix x) ∧
  (x ≠ 0 → ContinuousAt projectorMatrix x ∧ pairing2 x x ≠ 0 ∧ ∀ z, z ≠ 0 → (projectorMatrix x = projectorMatrix z → ∃ a : ℂ, a ≠ 0 ∧ z = a • x) ∧
    (trace (projectorMatrix x * projectorMatrix z) ≠ 0 ↔ pairing2 x z ≠ 0)) ∧
  ∀ d, (∀ j, (G j).IsHomogeneous d) → x ∈ vanishingLocus2 G → dirDerivAt G x x = 0 ∧
    ∀ a : ℂ, a ≠ 0 → a • x ∈ vanishingLocus2 G ∧ ∀ w, dirDerivAt G (a • x) w = 0 ↔ dirDerivAt G x w = 0

def GramDeterminantProductBound : Prop := ∀ (N n r : ℕ) (x : Fin r → E N) (T : Fin r → Submodule ℂ (E N)) (A : Fin r → Fin (r * n) → E N)
  (l : Fin r → Fin N) (S : Fin r → Fin n → Fin N) (u : ℂ) (s : ℝ),
  (∀ i, Module.finrank ℂ (T i) = n + 1 ∧ x i ∈ T i ∧ x i (l i) = 1 ∧ ∀ a, A i a ∈ T i ∧ A i a (l i) = 0) →
  (∀ w : Fin r → Fin (n + 1) → E N, (∀ i, (∀ a, w i a ∈ T i) ∧
      ∀ S' : Fin (n + 1) → Fin N, ‖(Matrix.of fun a b => w i a (S' b)).det‖ ≤ ‖x i‖ ^ (n + 1)) →
    ‖u * ∏ i, (Matrix.of fun a b => w i a ((Fin.cons (l i) (S i) : Fin (n + 1) → _) b)).det‖ ≤ s) →
  ‖u * (Matrix.of fun a b : Fin r × Fin n => A b.1 (finProdFinEquiv a) (S b.1 b.2)).det‖ ^ 2 ≤
    (N : ℝ) ^ ((n + 1) * r) * s ^ 2 * (∑ i, Matrix.of fun a b => fubiniStudyForm (x i) (A i a) (A i b)).det.re

def FamilyEndomorphismFieldExists : Prop := forAllEmbeddedFamilies fun n _ k d _ _ _ _ U G Z ε => ∀ (s : E k) (O : Set (E k)) Φ, IsOpen O → s ∈ O → O ⊆ U →
  (∀ x, ∀ t ∈ O, ∃ D c₀ c φ P, FamilyTrivialization G O Z ε s Φ D c₀ c φ P ∧ x ∈ c₀.source ∧ (c₀ x, t) ∈ D) →
    ∃ μ', (∀ D c₀ c φ P, FamilyTrivialization G O Z ε s Φ D c₀ c φ P → IsFamilyTrivialization O Z (Z s) Φ μ' ∅ D c₀ c φ) ∧ (∀ t, PreservesKahlerClass (Φ t)) ∧
      ∀ t ∈ O, ∀ v μ, IsDeformationClass (n := n) d (G t) (isVector_sum_elim d G t v) (ε t) μ → IsGloballyDbarExact (μ' t v - μ)

structure ProjectiveGeometryInputs : Prop extends CoreAnalyticInputs where
  (etaPoly : MultiPullbackOperatorPowerBound) (MetricLinearCombinations : CohomologousVolumeInvariance) (PullbackMetricConstruction : PullbackMetricExists) (PullbackMetricCohomology : PullbackMetricsCohomologous) (boundedGensData : FamilyOperatorWeightProperty) (Scale2 : LogNormCurvatureBound) (PerturbedDeterminantContinuity : PerturbedDeterminantContinuous)
  (AnalyticLiftCriterion : AnalyticLiftFactorization) (CanonicalVolumeDensity : SquareNormIntegralCoverBound) (LowGenusReduction : TangentConeCurveCriterion) (ConeTangentCriterion : ProjectiveConeFacts) (FrameDeterminantBounds2 : GramDeterminantProductBound) (instMap : FamilyEndomorphismFieldExists) (upperPart : localFamilyTrivializationExists)

structure ProjectiveGeometryReductions : Prop where
  primeSelection2 : ChartAnalysisLaws → ProductManifoldExists
  productCharts : ChartAnalysisLaws → ProductChartProperties
  diagonalRestriction2 : ChartAnalysisLaws → holomorphicImpliesAnalytic → FormFactorsThroughPullback
  AuxiliaryResults14 : BaseLaws2 → PotentialPullbackCompatible
  PulledBackMetricPerturbation : ChartAnalysisLaws → PullbackFormProperties → PotentialPullbackCompatible → PerturbedDeterminantContinuous → PerturbedPullbackMetricFacts
  Specialization9 : ExtendedLaws → PerturbedDeterminantContinuous → MetricChangeVolumeComparison
  measureBound2 : ExtendedLaws → PullbackFormProperties → PullbackOperatorWordBound → PerturbedPullbackMetricFacts → MetricChangeVolumeComparison → PullbackOperatorPowerBound
  etaPoly : ChartAnalysisLaws → PullbackFormProperties → ProductManifoldExists → ProductChartProperties → FormFactorsThroughPullback → PullbackOperatorPowerBound → MultiPullbackOperatorPowerBound
  MetricLinearCombinations : ExtendedLaws → HomeomorphicVolumeEqual → MetricChangeVolumeComparison → PerturbedDeterminantContinuous → CohomologousVolumeInvariance
  PullbackMetricConstruction : CoreAnalyticInputs → ProjectiveConeFacts → PullbackMetricExists
  PullbackMetricCohomology : CoreAnalyticInputs → ProjectiveConeFacts → PullbackMetricsCohomologous
  boundedGensData : ExtendedLaws → transportedSigmaContinuous → transportedNumberOperatorExpansion → FamilyVariesHolomorphically → FamilyOperatorWeightProperty
  Scale2 : GramDeterminantProperties → AnalyticDeterminantSupport → LogNormCurvatureBound
  PerturbedDeterminantContinuity : ChartAnalysisLaws → PerturbedDeterminantContinuous
  AnalyticLiftCriterion : pullbackMetricFacts → ProjectiveConeFacts → AnalyticLiftFactorization
  CanonicalVolumeDensity : ChartAnalysisLaws → SquareNormIntegralCoverBound
  LowGenusReduction : localGraphParamExists → ProjectiveConeFacts → TangentConeCurveCriterion
  ConeTangentCriterion : ProjectiveConeFacts
  FrameDeterminantBounds2 : GramDeterminantProperties → GramDeterminantProductBound
  instMap : CoreAnalyticInputs → FamilyEndomorphismFieldExists

theorem ProjectiveGeometryReductions.outputMatrix (R : ProjectiveGeometryReductions) (o : CoreAnalyticInputs) (hPullbackForm : PullbackFormProperties) (ol : PullbackOperatorWordBound) (hVolumeEq7 : HomeomorphicVolumeEqual) (hSigmaCont : transportedSigmaContinuous)
    (hNumberOp : transportedNumberOperatorExpansion) (hDetSupport : AnalyticDeterminantSupport) (hProjInput : localFamilyTrivializationExists) : ProjectiveGeometryInputs :=
  have h : ExtendedLaws := o.toCurvatureLaws.toExtendedLaws
  have c : ChartAnalysisLaws := h.toChartAnalysisLaws
  have hRC := R.PerturbedDeterminantContinuity c
  have hR := R.Specialization9 h hRC
  ⟨o, R.etaPoly c hPullbackForm (R.primeSelection2 c) (R.productCharts c) (R.diagonalRestriction2 c o.operatorModel2) (R.measureBound2 h hPullbackForm ol (R.PulledBackMetricPerturbation c hPullbackForm (R.AuxiliaryResults14 c.toBaseLaws2) hRC) hR), R.MetricLinearCombinations h hVolumeEq7 hR hRC,
    R.PullbackMetricConstruction o R.ConeTangentCriterion, R.PullbackMetricCohomology o R.ConeTangentCriterion, R.boundedGensData h hSigmaCont hNumberOp o.HolomorphicFrameData, R.Scale2 o.firstModel hDetSupport, hRC, R.AnalyticLiftCriterion o.twistOp R.ConeTangentCriterion, R.CanonicalVolumeDensity c, R.LowGenusReduction o.modelExists2 R.ConeTangentCriterion,
    R.ConeTangentCriterion, R.FrameDeterminantBounds2 o.firstModel, R.instMap o, hProjInput⟩

end ProjectiveVarieties2.OperatorModel
