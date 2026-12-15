/- Reading edition
Packages the analytic hypotheses for operator models on compact charted manifolds,
including chart calculus, smoothing sequences, transport under homeomorphisms and family
deformations, and assembles them into combined structures implying model existence.
-/

import P.Varieties.K.KahlerChartModelDefinitions

noncomputable section

open Filter Topology Metric Complex MeasureTheory UniformSpace Asymptotics
open Matrix hiding vec
open scoped ContDiff ComplexOrder InnerProductSpace
open SmoothHypersurfaces2 SmoothHypersurfaces2.OperatorModel

namespace ProjectiveVarieties2.OperatorModel

def chartOperatorIdentities : Prop := forallFormModels fun n V _ _ _ G => (∀ (g : E n → SquareMatrix n) θ y₀, IsLocalKahlerPrimitive g θ y₀ → ∀ᶠ y in 𝓝 y₀,
    (∀ j k, ContDiffAt ℝ ∞ (fun z => g z j k) y) ∧ ∀ f : E n → V, ContDiffAt ℝ ∞ f y →
      G.fullOperator (fun z => G.e (∑ j, θ z j • coordProj2 j) (f z)) y + G.e (∑ j, θ y j • coordProj2 j) (G.fullOperator f y) = I • G.L (g y) (f y) ∧
      G.fullOperator (fun z => G.L (g z) (f z)) y = G.L (g y) (G.fullOperator f y)) ∧
  (∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F] (f : E n → F) (y : E n), DifferentiableAt ℝ f y →
    (DifferentiableAt ℂ f y ↔ ∀ k, antiholomorphicPartial k f y = 0)) ∧
  ∀ (W : E n → E n) (y : E n), DifferentiableAt ℝ W y → (DifferentiableAt ℂ W y ↔ complexLinearPart3 (fderiv ℝ W y) = 0) ∧
    (DifferentiableAt ℂ W y ↔ isComplexLinear (fderiv ℝ W y)) ∧
      ∀ w, complexLinearPart3 (fderiv ℝ W y) w = ∑ k, starRingEnd ℂ (w k) • antiholomorphicPartial k W y

def HolomorphicChartLaws : Prop := ∀ (n : ℕ) (Z : KahlerManifold n),
  (∀ c : ComplexChart n Z.M, IsHolomorphicChart c → IsOrientedSmoothChart c ∧ ∀ y ∈ c.target, isComplexLinear (toP c y) ∧ isComplexLinear (fromChartDeriv c y)) ∧
  (∀ x : Z.M, toP (chartAt (E n) x) (chartAt (E n) x x) = .id ℝ _ ∧ fromChartDeriv (chartAt (E n) x) (chartAt (E n) x x) = .id ℝ _) ∧
  (∀ c : ComplexChart n Z.M, IsOrientedSmoothChart c → ∀ y ∈ c.target, toP c y ∘L fromChartDeriv c y = .id ℝ _ ∧ fromChartDeriv c y ∘L toP c y = .id ℝ _ ∧
    0 < (toP c y).det) ∧
  (∀ c c' : ComplexChart n Z.M, IsOrientedSmoothChart c → IsOrientedSmoothChart c' → ∀ x ∈ c.source ∩ c'.source, ContDiffAt ℝ ∞ (c' ∘ c.symm) (c x) ∧
    0 < (translateWitt c c' (c x)).det ∧ toP c (c x) = toP c' (c' x) ∘L translateWitt c c' (c x) ∧ fromChartDeriv c' (c' x) = translateWitt c c' (c x) ∘L fromChartDeriv c (c x) ∧
    translateWitt c' c (c' x) ∘L translateWitt c c' (c x) = .id ℝ _ ∧
    (IsHolomorphicChart c → IsHolomorphicChart c' → DifferentiableAt ℂ (c' ∘ c.symm) (c x) ∧ isComplexLinear (translateWitt c c' (c x)))) ∧
  (∀ c : ComplexChart n Z.M, (∀ x ∈ c.source, ∃ c', IsOrientedSmoothChart c' ∧ x ∈ c'.source ∧ ContDiffAt ℝ ∞ (c ∘ c'.symm) (c' x) ∧
    0 < (translateWitt c' c (c' x)).det) → IsOrientedSmoothChart c) ∧
  ∀ c : ComplexChart n Z.M, (∀ x ∈ c.source, ∃ c' : ComplexChart n Z.M, IsHolomorphicChart c' ∧ x ∈ c'.source ∧
    DifferentiableAt ℂ (c ∘ c'.symm) (c' x) ∧
    DifferentiableAt ℂ (c' ∘ c.symm) (c x)) → IsHolomorphicChart c

def forAllBundleSetups (p : ∀ (n : ℕ) (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    (_G : FormFiberModel n V) (_Z : KahlerManifold n), Prop) : Prop := forallFormModels fun n V _ _ _ G => ∀ Z : KahlerManifold n, p n V G Z

def BundleChartLaws : Prop := forAllBundleSetups fun n V _ _ _ G Z =>
  (∀ (u : Z.M → V) x, G.rep u (chartAt (E n) x) (chartAt (E n) x x) = u x ∧ ∀ c, IsOrientedSmoothChart c → x ∈ c.source →
    u x = G.Γ (fromChartDeriv c (c x)) (G.rep u c (c x)) ∧
      ∀ c', IsOrientedSmoothChart c' → x ∈ c'.source → G.rep u c (c x) = G.Γ (translateWitt c c' (c x)) (G.rep u c' (c' x))) ∧
  (∀ u : Z.M → V, (∀ x, ∃ c, IsOrientedSmoothChart c ∧ x ∈ c.source ∧ ContDiffAt ℝ ∞ (G.rep u c) (c x)) → IsLocallySmoothRep (G.rep u)) ∧
  (∀ u : Z.M → V, IsLocallySmoothRep (G.rep u) → IsLocallySmoothRep (G.rep (G.standardPencilAt u)) ∧ ∀ c, IsOrientedSmoothChart c → ∀ y ∈ c.target,
    ContDiffAt ℝ ∞ (G.rep u c) y ∧ G.rep (G.standardPencilAt u) c y = G.fullOperator (G.rep u c) y) ∧
  ∀ (c : ComplexChart n Z.M) (K : Set (E n)) (f : E n → V), IsOrientedSmoothChart c → K ⊆ c.target → IsTestFunction K f → IsLocallySmoothRep (G.rep (G.ext c f)) ∧
    (∀ y ∈ c.target, G.rep (G.ext c f) c y = f y) ∧ G.standardPencilAt (G.ext c f) = G.ext c (G.fullOperator f)

def endomorphismFieldRepresentation : Prop := forAllBundleSetups fun n V _ _ _ G Z =>
  (∀ a : Z.M → V →L[ℂ] V, (∀ x, ∃ c, IsOrientedSmoothChart c ∧ x ∈ c.source ∧ ContDiffAt ℝ ∞ (G.chartOperator a c) (c x)) → IsLocallySmoothRep (G.chartOperator a)) ∧
  (∀ c : ComplexChart n Z.M, IsOrientedSmoothChart c → ∀ y ∈ c.target, (∀ a, (IsLocallySmoothRep (G.chartOperator a) → ContDiffAt ℝ ∞ (G.chartOperator a c) y) ∧
      (∀ u, G.rep (fun x => a x (u x)) c y = G.chartOperator a c y (G.rep u c y)) ∧
      ∀ a', G.chartOperator (a * a') c y = G.chartOperator a c y * G.chartOperator a' c y) ∧
    G.chartOperator 1 c y = 1 ∧ G.chartOperator (fun _ => G.h) c y = G.h ∧ ∀ η, G.chartOperator (fun x => G.e (η x)) c y = G.e (chartCovector η c y)) ∧
  (∀ c : ComplexChart n Z.M, IsHolomorphicChart c → ∀ y ∈ c.target, (chartMetric Z.g c y).PosDef ∧
    (∀ j k, ContDiffAt ℝ ∞ (fun z => chartMetric Z.g c z j k) y) ∧ G.chartOperator (fun _ => G.N) c y = G.N ∧
    G.chartOperator (fun x => G.L (Z.g x)) c y = G.L (chartMetric Z.g c y) ∧ G.chartOperator (fun x => G.Λ (Z.g x)) c y = G.Λ (chartMetric Z.g c y) ∧
    G.chartOperator (fun x => G.σ (Z.g x)) c y = G.σ (chartMetric Z.g c y) ∧
    (∀ μ, G.chartOperator (fun x => G.endoAction (μ x)) c y = G.endoAction (chartEndo μ c y) ∧ G.chartOperator (fun x => G.beltramiBarAction (μ x)) c y = G.beltramiBarAction (chartEndo μ c y)) ∧
    (∀ w, G.chartOperator (fun x => G.conjLinearPart (w x)) c y = G.conjLinearPart (chartVector w c y)) ∧
    ∀ Ω : Z.M → ℂ, G.rep (fun x => Ω x • G.top) c y = chartDensity Ω c y • G.top) ∧
  (∀ a ∈ [fun _ => G.N, fun _ => G.h, fun x => G.L (Z.g x), fun x => G.Λ (Z.g x), fun x : Z.M => G.σ (Z.g x)],
    IsLocallySmoothRep (G.chartOperator a)) ∧ ContinuousOn G.σ {g | g.PosDef}

def ChartTransitionCompatibility : Prop := ∀ (n : ℕ) (Z : KahlerManifold n) (c c' : ComplexChart n Z.M) (x : Z.M), IsHolomorphicChart c → IsHolomorphicChart c' → x ∈ c.source →
  x ∈ c'.source → (∀ μ W, IsLocalRepresentative μ c W x → IsLocalRepresentative μ c' (fun y => translateWitt c c' (c (c'.symm y)) (W (c (c'.symm y)))) x) ∧
    (∀ μ w, IsLocalRepresentative μ c (chartVector w c) x → IsLocalRepresentative μ c' (chartVector w c') x) ∧ (∀ Ω : Z.M → ℂ, IsLocallyHolomorphic (n := n) Ω → IsHolomorphicNear (chartDensity Ω c) (c x)) ∧
    chartMetric Z.g c (c x) = pull (translateWitt c c' (c x)) (chartMetric Z.g c' (c' x))

def volumeMeasureExists : Prop := ∀ (n : ℕ) (Z : KahlerManifold n), ∃ μ, Z.IsVolumeMeasure μ

structure IsSquarePartitionOfUnity {n m : ℕ} (Z : KahlerManifold n) (c : Fin m → ComplexChart n Z.M) (K : Fin m → Set (E n)) (χ : Fin m → E n → ℝ) : Prop where
  holomorphic : ∀ l, IsHolomorphicChart (c l)
  sub : ∀ l, K l ⊆ (c l).target
  test : ∀ l, IsTestFunction (K l) (χ l)
  sum : ∀ x, ∑ l, (c l).source.indicator (fun x => χ l (c l x) ^ 2) x = 1

def partitionOfUnityExists : Prop := (∀ (n : ℕ) (Z : KahlerManifold n) (c : Z.M → ComplexChart n Z.M) (U : Z.M → Set (E n)),
    (∀ x, IsHolomorphicChart (c x) ∧ x ∈ (c x).source ∧ U x ∈ 𝓝 (c x x)) →
      ∃ (m : ℕ) (x : Fin m → Z.M) (K : _) (χ : _), IsSquarePartitionOfUnity Z (fun l => c (x l)) K χ ∧ ∀ l, K l ⊆ U (x l)) ∧
  ∀ (n : ℕ) (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] (K U : Set (E n)) (f : E n → F), IsCompact K → IsOpen U →
    K ⊆ U → ContDiffOn ℝ ∞ f U → (∃ K' f', IsTestFunction K' f' ∧ ∀ y ∈ K, f' y = f y) ∧
      ∀ (F' F'' : Type) [NormedAddCommGroup F'] [NormedSpace ℝ F'] [NormedAddCommGroup F''] [NormedSpace ℝ F'']
        (β : F' →L[ℝ] F →L[ℝ] F'') (χ : E n → F'), IsTestFunction K χ → IsTestFunction K fun y => β (χ y) (f y)

def norm2 {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (G : FormFiberModel n V) (Z : KahlerManifold n) (u : Z.M → V) (x : Z.M) : ℝ :=
  Real.sqrt (G.q (u x) (G.σ (Z.g x) (u x)) / (Z.g x).det).re

def PointwiseNormLaws : Prop := forAllBundleSetups fun n V _ _ _ G Z =>
  (∀ u v : Z.M → V, IsLocallySmoothRep (G.rep u) → IsLocallySmoothRep (G.rep v) → Continuous (fun x => G.q (u x) (v x) / (Z.g x).det) ∧
    ∀ μ, Z.IsVolumeMeasure μ → ∀ c : ComplexChart n Z.M, IsOrientedSmoothChart c → ∀ A ⊆ c.source, MeasurableSet A →
      ∫ x in A, G.q (u x) (v x) / (Z.g x).det ∂μ = ∫ y in c '' A, G.q (G.rep u c y) (G.rep v c y)) ∧
  ∀ (c : ComplexChart n Z.M) (K : Set (E n)), IsOrientedSmoothChart c → IsCompact K → K ⊆ c.target → ∃ C > (0 : ℝ), ∀ y ∈ K,
    (∀ u : Z.M → V, ‖G.rep u c y‖ ≤ C * norm2 G Z u (c.symm y) ∧ norm2 G Z u (c.symm y) ≤ C * ‖G.rep u c y‖) ∧
      C⁻¹ ≤ (toP c y).det * (Z.g (c.symm y)).det.re ∧ (toP c y).det * (Z.g (c.symm y)).det.re ≤ C

def ModelsExist2 : Prop := forAllBundleSetups fun _ _ _ _ _ G Z => Nonempty (SectionHilbertModel G Z)

def SectionNormLaws : Prop := forAllModels fun n V _ _ _ G Z K =>
  (∀ s, Continuous (norm2 G Z (K.ι s)) ∧ ‖s‖ ^ 2 = ∫ x, norm2 G Z (K.ι s) x ^ 2 ∂K.μ) ∧
  (∀ s s', ∀ ε ≥ (0 : ℝ), (∀ x, norm2 G Z (K.ι s') x ≤ ε * norm2 G Z (K.ι s) x) → ‖s'‖ ≤ ε * ‖s‖) ∧
  (∀ (c : ComplexChart n Z.M) (A : Set (E n)), IsOrientedSmoothChart c → IsCompact A → A ⊆ c.target → ∃ C ≥ (0 : ℝ), ∀ s,
    ∫ y in A, ‖G.rep (K.ι s) c y‖ ^ 2 ≤ C * ‖s‖ ^ 2 ∧ ∀ f : E n → V, IsTestFunction A f → K.ι s = G.ext c f → ‖s‖ ≤ C * l2Norm f) ∧
  (∀ (m : ℕ) (c : Fin m → ComplexChart n Z.M) (A : Fin m → Set (E n)), (∀ l, IsOrientedSmoothChart (c l) ∧ IsCompact (A l) ∧ A l ⊆ (c l).target) →
    (∀ x, ∃ l, x ∈ (c l).source ∧ c l x ∈ A l) → ∃ C, ∀ s, ‖s‖ ^ 2 ≤ C * ∑ l, ∫ y in A l, ‖G.rep (K.ι s) (c l) y‖ ^ 2) ∧
  ∀ (B : Type) (l : Filter B) (ρ : B → ℝ), (∀ t, 0 ≤ ρ t) →
    (∀ X : B → K.S →L[ℂ] K.S, (∀ x, ∃ c, IsOrientedSmoothChart c ∧ x ∈ c.source ∧ ∀ ε > (0 : ℝ), ∀ᶠ q in 𝓝 (c x) ×ˢ l, ∀ s,
      ‖G.rep (K.ι (X q.2 s)) c q.1‖ ≤ ε * ρ q.2 * ‖G.rep (K.ι s) c q.1‖) → X =o[l] ρ) ∧
    ∀ s : B → K.S, (∀ x, ∃ c, IsOrientedSmoothChart c ∧ x ∈ c.source ∧ ∀ ε > (0 : ℝ), ∀ᶠ q in 𝓝 (c x) ×ˢ l,
      ‖G.rep (K.ι (s q.2)) c q.1‖ ≤ ε * ρ q.2) → s =o[l] ρ

def operatorModelCompatibility : Prop := forAllModels fun n V _ _ _ G Z K => (∀ a, IsLocallySmoothRep (G.chartOperator a) → K.IntertwinesPointwise (K.liftOperator a) a) ∧
  (∀ X a, K.IntertwinesPointwise X a → K.liftOperator a = X) ∧ (∀ u, IsLocallySmoothRep (G.rep u) → K.ι (K.liftValue u) = u) ∧
  (∀ y ∈ K.P.lefschetzSubalgebra, ∃ a, IsLocallySmoothRep (G.chartOperator a) ∧ K.IntertwinesPointwise y a) ∧ K.IntertwinesPointwise K.P.σ (fun x => G.σ (Z.g x)) ∧
  K.IntertwinesPointwise K.P.T (fun x => G.T (Z.g x)) ∧
  (∀ (X : K.S →L[ℂ] K.S) (a : Z.M → V →L[ℂ] V) (f : Polynomial ℂ), K.IntertwinesPointwise X a →
    K.IntertwinesPointwise (Polynomial.aeval X f) fun x => Polynomial.aeval (a x) f) ∧
  (∀ s s', K.P.Q s s' = ∫ x, G.q (K.ι s x) (K.ι s' x) / (Z.g x).det ∂K.μ) ∧
  ∀ (c : ComplexChart n Z.M) s, IsHolomorphicChart c → ∀ y ∈ c.target, G.rep (K.ι (K.P.halfDifferentialMinusCommutator s)) c y = G.zerothOrderOp (G.rep (K.ι s) c) y ∧
    G.rep (K.ι (K.P.delPart s)) c y = G.delOp (G.rep (K.ι s) c) y

def differentialSkewAdjoint : Prop := forAllModels fun _ _ _ _ _ _ _ K => ∀ u v, K.P.Q (K.d u) v = -K.P.Q u (K.d v)

def modelSatisfiesAxioms : Prop := forAllModels fun _ _ _ _ _ _ _ K => K.P.HodgePackageAxioms

section ModelComparison
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {G : FormFiberModel n V} {Z : KahlerManifold n}

def chartConjugate (G : FormFiberModel n V) (c : ComplexChart n Z.M) (α : E n → V →L[ℂ] V) (F : (E n → V) → E n → V) (β : E n → V →L[ℂ] V)
    (u : Z.M → V) : Z.M → V := G.ext c fun y => α y (F (fun z => β z (G.rep u c z)) y)

def boundedLocalOperator (F : (E n → V) → E n → V) (M : ℝ) : Prop := ∀ A f, IsTestFunction A f → (∃ A', IsTestFunction A' (F f)) ∧ l2Norm (F f) ≤ M * l2Norm f ∧
  ∀ A' f' (a : ℂ), IsTestFunction A' f' → F (a • f + f') = a • F f + F f'

def isSmoothingSequence (K : SectionHilbertModel G Z) {m : ℕ} (c : Fin m → ComplexChart n Z.M) (χ : Fin m → E n → ℝ) (κ : E n → ℝ) (J : ℕ → K.S →L[ℂ] K.S) :
    Prop := ∀ k s, K.ι (J k s) =
      ∑ l, chartConjugate G (c l) (fun y => χ l y • 1) (mollify2 κ (1 / ((k : ℝ) + 1))) (fun y => χ l y • 1) (K.ι s)

end ModelComparison

def localOperatorsLift : Prop := forAllModels fun n V _ _ _ G Z K => ∀ (c : ComplexChart n Z.M) (A : Set (E n)) (α β : E n → V →L[ℂ] V), IsOrientedSmoothChart c →
  A ⊆ c.target → IsTestFunction A α → IsTestFunction A β → ∃ C ≥ (0 : ℝ), ∀ F, ∀ M ≥ (0 : ℝ), boundedLocalOperator F M →
    ∃ X : K.S →L[ℂ] K.S, ‖X‖ ≤ C * M ∧ ∀ s, K.ι (X s) = chartConjugate G c α F β (K.ι s)

def forAllMollifiedSetups (p : ∀ (S : Type) [NormedAddCommGroup S] [InnerProductSpace ℂ S] (_P : HodgePackage S) (_J : ℕ → S →L[ℂ] S), Prop) : Prop :=
  forAllModels fun n _ _ _ _ _ Z K => ∀ (m : ℕ) (c : Fin m → ComplexChart n Z.M) A χ κ J, IsSquarePartitionOfUnity Z c A χ → isRadialMollifier κ → isSmoothingSequence K c χ κ J →
    p K.S K.P J

def smoothingSequenceExists : Prop := forAllModels fun n _ _ _ _ _ Z K => ∀ (m : ℕ) (c : Fin m → ComplexChart n Z.M) A χ κ, IsSquarePartitionOfUnity Z c A χ →
  isRadialMollifier κ → ∃ J, isSmoothingSequence K c χ κ J ∧ (∃ C, ∀ k, ‖J k‖ ≤ C) ∧ ∀ k u v, K.P.Q (J k u) v = K.P.Q u (J k v)
def smoothingCommutesWithD : Prop := forAllMollifiedSetups fun _ _ _ P J => (∃ C, ∀ k u, ‖P.d (J k u) - J k (P.d u)‖ ≤ C * ‖u‖) ∧
  ∀ k, ∃ C, ∀ u, ‖P.d (J k u)‖ ≤ C * ‖u‖
def smoothingCommutesWithAlgebra : Prop := forAllMollifiedSetups fun _ _ _ P J => ∀ b ∈ P.lefschetzSubalgebra, ∃ C, ∀ k u, ‖P.d (b (J k u) - J k (b u))‖ ≤ C * ‖u‖
def smoothingHomotopyToIdentity : Prop := forAllMollifiedSetups fun S _ _ P J => ∀ ε > (0 : ℝ), ∀ᶠ k in atTop, ∃ A R : S →L[ℂ] S, ‖A‖ ≤ ε ∧ ‖R‖ ≤ ε ∧
  ∀ u, J k u - u = P.d (A u) + A (P.d u) + R u
def smoothingNearlyCompact : Prop := forAllMollifiedSetups fun S _ _ _ J => ∀ k, ∀ δ > (0 : ℝ), ∃ (m : ℕ) (F : S →L[ℂ] (Fin m → ℂ)), ∀ u,
  ‖J k u‖ ≤ δ * ‖u‖ + ‖F u‖

def pullbackPreservesCharts : Prop := ∀ (n : ℕ) (Z₀ Z : KahlerManifold n) (Φ : Z₀.M ≃ₜ Z.M),
  (PullbackChartsSmooth Φ → PullbackChartsSmooth Φ.symm ∧ ∀ c, IsOrientedSmoothChart c → IsOrientedSmoothChart (pullbackChart Φ c)) ∧
  (PullbackChartsHolomorphic Φ → PullbackChartsSmooth Φ ∧ ∀ c, IsHolomorphicChart c → IsHolomorphicChart (pullbackChart Φ c))

def forAllModelPullbacks (p : ∀ (n : ℕ) (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    (G : FormFiberModel n V) (Z₀ Z : KahlerManifold n) (hModel3 : SectionHilbertModel G Z₀) (_K : SectionHilbertModel G Z) (homeoM : Z₀.M ≃ₜ Z.M), Prop) : Prop :=
  forAllModels fun n V _ _ _ G Z K => ∀ (Z₀ : KahlerManifold n) (K₀ : SectionHilbertModel G Z₀) (Φ : Z₀.M ≃ₜ Z.M), PullbackChartsSmooth Φ → p n V G Z₀ Z K₀ K Φ

def TransportIsometryExists : Prop := forAllModelPullbacks fun _ _ _ _ _ _ _ _ K₀ K Φ => ∃ e, SectionsTransport K₀ K Φ e ∧ ∀ u v, K₀.P.Q (e u) (e v) = K.P.Q u v
def transportMultiplicationOperators : Prop := forAllModelPullbacks fun _ _ _ _ _ G _ _ K₀ K Φ => ∀ e e', SectionsTransport K₀ K Φ e → SectionsTransport K K₀ Φ.symm e' →
  K.P.IsPackageIso K₀.P e e' ∧ ∀ X a, K.IntertwinesPointwise X a → ∀ c c₀, IsOrientedSmoothChart c → IsOrientedSmoothChart c₀ → ∀ x ∈ c₀.source, Φ x ∈ c.source → ∀ s,
    G.rep (K₀.ι (conjugateOp e e' X s)) c₀ (c₀ x) = (G.Γ (translateWitt c₀ (pullbackChart Φ c) (c₀ x)) * G.chartOperator a c (c (Φ x)) *
      G.Γ (translateWitt (pullbackChart Φ c) c₀ (c (Φ x)))) (G.rep (K₀.ι s) c₀ (c₀ x))
def transportedLaplacianDefect : Prop := forAllModelPullbacks fun _ _ _ _ _ _ _ _ K₀ K Φ => ∀ e e', SectionsTransport K₀ K Φ e → SectionsTransport K K₀ Φ.symm e' →
  PreservesKahlerClass Φ → HodgePackage.IsAnticommutatorBoundary K₀.d (conjugateOp e e' K.P.L - K₀.P.L)

def deformationOperatorProperties : Prop := forAllModels fun n _ _ _ _ G Z K => ∀ μ : Z.M → E n →L[ℝ] E n, IsLocallyDbarExact μ →
  K.IntertwinesPointwise (K.endoAction μ) (fun x => G.endoAction (μ x)) ∧ K.IntertwinesPointwise (K.beltramiBarAction μ) (fun x => G.beltramiBarAction (μ x)) ∧ Commute (toEnd3 (K.endoAction μ)) K.P.halfDifferentialMinusCommutator ∧
  IsAdEigenvector K.P.N (K.endoAction μ) (-2) ∧ (∀ u v, K.P.Q (K.endoAction μ u) v = K.P.Q u (K.beltramiBarAction μ v)) ∧ (IsGloballyDbarExact μ → HodgePackage.IsAnticommutatorBoundary K.P.halfDifferentialMinusCommutator (K.endoAction μ))

def holomorphicParameterDerivative : Prop := ∀ n : ℕ, forallBases fun B _ _ _ => ∀ (D : Set (E n × B)) (φ : E n × B → E n), IsOpen D →
  ContDiffOn ℝ ∞ φ D → (∀ q ∈ D, DifferentiableAt ℂ (fun t => φ (q.1, t)) q.2) →
    ContDiffOn ℝ ∞ (fun q : E n × B => fderiv ℝ (fun y => φ (y, q.2)) q.1) D ∧ ∀ q ∈ D,
      DifferentiableAt ℂ (fun t => fderiv ℝ (fun y => φ (y, t)) q.1) q.2 ∧ ∀ v,
        fderiv ℂ (fun t => fderiv ℝ (fun y => φ (y, t)) q.1) q.2 v = fderiv ℝ (fun y => fderiv ℝ φ (y, q.2) (0, v)) q.1 ∧
        fderiv ℝ (fun q : E n × B => fderiv ℝ (fun y => φ (y, q.2)) q.1) q (0, v) =
          fderiv ℝ (fun y => fderiv ℝ φ (y, q.2) (0, v)) q.1

def familyDeformationProperties : Prop := ∀ (n : ℕ) (Z₀ : KahlerManifold n), forallBases fun B _ _ _ => ∀ (O : Set B) (Z : B → KahlerManifold n) Φ μ 𝓢,
  IsHolomorphicFamily2 O Z Z₀ Φ μ 𝓢 → ∀ t : O, PullbackChartsSmooth (Φ t) ∧ (∀ v, IsLocallyDbarExact (μ t v)) ∧
    ∀ (a : ℂ) v w x, complexLinearPart3 (μ t (a • v + w) x) = a • complexLinearPart3 (μ t v x) + complexLinearPart3 (μ t w x)

def forAllModelFamilies (p : ∀ (n : ℕ) (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    (G : FormFiberModel n V) (Z₀ : KahlerManifold n) (K₀ : SectionHilbertModel G Z₀) (B : Type) [NormedAddCommGroup B] [NormedSpace ℂ B]
    [FiniteDimensional ℂ B] (domain3 : Set B) (Z : B → KahlerManifold n) (K : ∀ t, SectionHilbertModel G (Z t))
    (_μ : ∀ t, B → (Z t).M → E n →L[ℝ] E n) (admissibleFns : Set (∀ t, (Z t).M → ℂ)) (_e : ∀ t, (K t).S →L[ℂ] K₀.S)
    (inclusionMap : ∀ t, K₀.S →L[ℂ] (K t).S), Prop) : Prop :=
  forAllModels fun n V _ _ _ G Z₀ K₀ => forallBases fun B _ _ _ => ∀ (O : Set B) (Z : B → KahlerManifold n) (K : ∀ t, SectionHilbertModel G (Z t)) Φ μ 𝓢
    (e : ∀ t, (K t).S →L[ℂ] K₀.S) (e' : ∀ t, K₀.S →L[ℂ] (K t).S), IsHolomorphicFamily2 O Z Z₀ Φ μ 𝓢 →
    (∀ t : O, SectionsTransport K₀ (K t) (Φ t) (e t) ∧ SectionsTransport (K t) K₀ (Φ t).symm (e' t)) → p n V G Z₀ K₀ B O Z K μ 𝓢 e e'

def transportedSigmaContinuous : Prop := forAllModelFamilies fun _ _ _ _ _ _ _ _ _ _ _ _ O _ K _ _ e e' =>
  ContinuousOn (fun t => conjugateOp (e t) (e' t) (K t).P.σ) O
def transportedNumberOperatorExpansion : Prop := forAllModelFamilies fun _ _ _ _ _ _ _ _ _ _ _ _ O _ K μ _ e e' => ∀ s ∈ O,
  VanishesToFirstOrder (fun t => conjugateOp (e t) (e' t) (K t).P.N - conjugateOp (e s) (e' s) (K s).P.N -
    (2 : ℂ) • conjugateOp (e s) (e' s) ((K s).endoAction (μ s (t - s)) + (K s).beltramiBarAction (μ s (t - s)))) s
def transportedTopFormsHolomorphic : Prop := forAllModelFamilies fun _ _ _ _ _ _ _ _ _ _ _ _ O _ K _ 𝓢 e _ => ∀ Ω ∈ 𝓢,
  DifferentiableOn ℂ (fun t => e t ((K t).top (Ω t))) O

def Regular2 : Prop := forAllModels fun n V _ _ _ G Z K => ∀ (u : Completion K.S) (a : K.S), HodgePackage.InClosedGraph K.P.halfDifferentialMinusCommutator u a →
  (prob n 0 (K.P.N - K.P.h)).completion u = u → prob n 1 (K.P.N - K.P.h) a = a →
  (∀ x, ∃ (c : ComplexChart n Z.M) (f : E n → V), IsHolomorphicChart c ∧ x ∈ c.source ∧
    ∀ᶠ y in 𝓝 (c x), ContDiffAt ℝ ∞ f y ∧ (∀ j, G.b' j (f y) = 0) ∧ G.zerothOrderOp f y = G.rep (K.ι a) c y) →
    ∃ s : K.S, (s : Completion K.S) = u ∧ K.P.halfDifferentialMinusCommutator s = a

def harmonicRegularityLift : Prop := forAllModels fun n V _ _ _ G Z K => ∀ (k : ℕ) (a : K.S), (a : Completion K.S) ∈ K.P.harmonicSubspaceᗮ →
  (∀ x, prob n 1 (G.N - G.h) (K.ι a x) = K.ι a x ∧ prob n k (G.N + G.h) (K.ι a x) = K.ι a x) →
  (∀ x, ∃ (c : ComplexChart n Z.M) (f : E n → V), IsHolomorphicChart c ∧ x ∈ c.source ∧
    ∀ᶠ y in 𝓝 (c x), ContDiffAt ℝ ∞ f y ∧ (∀ j, G.b' j (f y) = 0) ∧ G.zerothOrderOp f y = G.rep (K.ι a) c y) →
    ∃ s : K.S, (s : Completion K.S) ∈ K.P.harmonicSubspaceᗮ ∧ K.P.halfDifferentialMinusCommutator s = a ∧
      ∀ x, (∀ j, G.b' j (K.ι s x) = 0) ∧ prob n k (G.N + G.h) (K.ι s x) = K.ι s x

structure BaseLaws2 : Prop where
  (hEstimate14 : HolomorphicContDiff) (A1 : SpectralProjectorFacts) (A2 : Sl2LowWeightVanishing) (CanonicalFormConstruction : HodgeBundleStructure)
  (kaehlerIds : KaehlerIdentities) (harmonicChar : HarmonicCharacterization) (harmonicFiniteDim : HarmonicFiniteDim) (orthogonalSolvability : OrthogonalSolvability) (filtrationModule : HarmonicMatrixRep) (FrameHeight : FrameChangeLaws) (frameHeightBounds : FrameTransferLaws)
  (AdjointOps : FrameMatrixContinuity)
  (hGNonneg8 : ComplexLinearPullFacts) (hOneLe11 : FormModelsExist) (G2 : PullbackActionProperties) (contractionIds : ContractionIdentities) (lefschetzTriple : LefschetzTripleProperties) (hodgeSign : HodgeSignPositivity) (Inputs4 : BeltramiActionBound)
  (ComplexStructure2 : Sl2FormLaws)
  (delBarIds : DelBarIdentities) (E2 : DiffeoNaturality) (levelEstimates : IntegrationByParts2) (integralEstimate : MollifierHomotopyFacts) (E6 : FriedrichsCommutatorBound) (E7 : HolomorphicL2Limit) (E8 : chartOperatorIdentities) (auxIdentity : holomorphicParameterDerivative)
  (M0 : FrobeniusMatrixProperties)

structure ChartAnalysisLaws : Prop extends BaseLaws2 where
  (D1 : HolomorphicChartLaws) (D2 : BundleChartLaws) (auxInput10 : endomorphismFieldRepresentation) (HolomorphicChartDerivatives : ChartTransitionCompatibility) (SmoothBump : partitionOfUnityExists) (CompactUniformBounds : PointwiseNormLaws) (PointwiseNormEstimates : SectionNormLaws)
  (PointwiseActionOperators : operatorModelCompatibility) (seriesInput : pullbackPreservesCharts) (hJNonneg7 : localOperatorsLift)

structure ExtendedLaws : Prop extends ChartAnalysisLaws where
  (modelsExist : ModelsExistWithFrame) (HolomorphicFrameSmoothness : TopFormSectionProperties) (K1 : deformationOperatorProperties) (harmonicTransfer : TransportIsometryExists) (EstimateFacts : transportMultiplicationOperators) (OperatorBounds : transportedLaplacianDefect) (classBound : familyDeformationProperties)

structure FoundationalLaws : Prop where
  hEstimate14 : HolomorphicContDiff
  A1 : SpectralProjectorFacts
  A2 : Sl2LowWeightVanishing
  hHost : SpectralProjectorFacts → FiltrationProjectorDeriv
  form_line_reduction : ProjectorHolomorphicFrame
  LinearSubst : HolomorphicContDiff → SpectralProjectorFacts → FiltrationProjectorDeriv → ProjectorHolomorphicFrame → AdaptedFrameExistence
  JacobianTransfer : HolomorphicContDiff → SpectralProjectorFacts → FiltrationProjectorDeriv → ProjectorHolomorphicFrame → HiggsFieldCommute
  CanonicalFormConstruction : SpectralProjectorFacts → AdaptedFrameExistence → HiggsFieldCommute → HodgeBundleStructure
  C0 : SpectralProjectorFacts → FrobeniusMatrixProperties → NilpotentCommutatorBound
  C1 : FrobeniusMatrixProperties → GeneratedSheafContinuity
  approxLift : GramDeterminantProperties → AnalyticDeterminantSupport → GramDetPluriLower
  fieldEmbedding : FrobeniusMatrixProperties → GramDeterminantProperties → WeightedPairingDeterminantBound → AnalyticDeterminantSupport → NilpotentCommutatorBound → GramDetCurvatureBound
  matrixBound2 : SchwarzDiskBound → GeneratedSheafContinuity → GramDetCurvatureBound → HiggsSchwarzBound
  kaehlerIds : SpectralProjectorFacts → Sl2LowWeightVanishing → KaehlerIdentities
  harmonicBase : WeakStrongClosure
  harmonicChar : KaehlerIdentities → WeakStrongClosure → HarmonicCharacterization
  harmonicFiniteDim : KaehlerIdentities → HarmonicCharacterization → HarmonicFiniteDim
  orthogonalSolvability : KaehlerIdentities → HarmonicCharacterization → HarmonicFiniteDim → OrthogonalSolvability
  filtrationModule : SpectralProjectorFacts → KaehlerIdentities → HarmonicCharacterization → OrthogonalSolvability → HarmonicMatrixRep
  FrameHeight : Sl2LowWeightVanishing → KaehlerIdentities → HarmonicCharacterization → OrthogonalSolvability → HarmonicMatrixRep → FrameChangeLaws
  frameHeightBounds : SpectralProjectorFacts → KaehlerIdentities → HarmonicCharacterization → OrthogonalSolvability → HarmonicMatrixRep → FrameChangeLaws → FrameTransferLaws
  transported_basis_of_kaehler : KaehlerIdentities → FrameChangeLaws → TransportedBasisContinuous
  AdjointOps : SpectralProjectorFacts → KaehlerIdentities → HarmonicMatrixRep → FrameChangeLaws → TransportedBasisContinuous → FrameMatrixContinuity
  hGNonneg8 : ComplexLinearPullFacts
  hOneLe11 : FormModelsExist
  G2 : ComplexLinearPullFacts → PullbackActionProperties
  contractionIds : ComplexLinearPullFacts → PullbackActionProperties → ContractionIdentities
  lefschetzTriple : SpectralProjectorFacts → Sl2LowWeightVanishing → ComplexLinearPullFacts → PullbackActionProperties → ContractionIdentities → LefschetzTripleProperties
  hodgeSign : SpectralProjectorFacts → ComplexLinearPullFacts → PullbackActionProperties → ContractionIdentities → LefschetzTripleProperties → HodgeSignPositivity
  Inputs4 : SpectralProjectorFacts → ComplexLinearPullFacts → PullbackActionProperties → ContractionIdentities → LefschetzTripleProperties → HodgeSignPositivity → BeltramiActionBound
  ComplexStructure2 : SpectralProjectorFacts → ContractionIdentities → Sl2FormLaws
  delBarIds : ComplexLinearPullFacts → ContractionIdentities → DelBarIdentities
  E2 : PullbackActionProperties → ContractionIdentities → DelBarIdentities → DiffeoNaturality
  levelEstimates : IntegrationByParts2
  operatorBound : ConvolutionEstimates
  integralEstimate : DelBarIdentities → ConvolutionEstimates → MollifierHomotopyFacts
  E6 : ConvolutionEstimates → FriedrichsCommutatorBound
  E7 : FormModelsExist → ConvolutionEstimates → MollifierHomotopyFacts → chartOperatorIdentities → HolomorphicL2Limit
  E8 : ComplexLinearPullFacts → ContractionIdentities → DelBarIdentities → chartOperatorIdentities
  auxIdentity : holomorphicParameterDerivative
  D1 : BaseLaws2 → HolomorphicChartLaws
  D2 : BaseLaws2 → HolomorphicChartLaws → BundleChartLaws
  auxInput10 : BaseLaws2 → HolomorphicChartLaws → ChartTransitionCompatibility → endomorphismFieldRepresentation
  HolomorphicChartDerivatives : BaseLaws2 → HolomorphicChartLaws → ChartTransitionCompatibility
  heightTransfer : BaseLaws2 → HolomorphicChartLaws → endomorphismFieldRepresentation → volumeMeasureExists
  SmoothBump : BaseLaws2 → HolomorphicChartLaws → partitionOfUnityExists
  CompactUniformBounds : BaseLaws2 → HolomorphicChartLaws → BundleChartLaws → endomorphismFieldRepresentation → PointwiseNormLaws
  StandardPencilLemmas : ChartAnalysisLaws → volumeMeasureExists → ModelsExist2
  PointwiseNormEstimates : BaseLaws2 → HolomorphicChartLaws → BundleChartLaws → endomorphismFieldRepresentation → PointwiseNormLaws → SectionNormLaws
  PointwiseActionOperators : BaseLaws2 → HolomorphicChartLaws → BundleChartLaws → endomorphismFieldRepresentation → partitionOfUnityExists → PointwiseNormLaws → SectionNormLaws → operatorModelCompatibility
  DifferentialSkewAdjointProof : ChartAnalysisLaws → differentialSkewAdjoint
  OperatorRealizationLemmas : ChartAnalysisLaws → differentialSkewAdjoint → modelSatisfiesAxioms
  seriesInput : HolomorphicChartLaws → pullbackPreservesCharts
  hJNonneg7 : BaseLaws2 → BundleChartLaws → partitionOfUnityExists → SectionNormLaws → localOperatorsLift
  formFiberModel : ChartAnalysisLaws → smoothingSequenceExists
  smoothingBound : ChartAnalysisLaws → smoothingCommutesWithD
  smoothingCommutes : ChartAnalysisLaws → smoothingCommutesWithAlgebra
  smoothingHomotopy : ChartAnalysisLaws → smoothingHomotopyToIdentity
  nearlyCompact : ChartAnalysisLaws → smoothingNearlyCompact
  HolomorphicFrameSmoothness : ChartAnalysisLaws → TopFormSectionProperties
  K1 : ChartAnalysisLaws → deformationOperatorProperties
  harmonicTransfer : ChartAnalysisLaws → TransportIsometryExists
  EstimateFacts : ChartAnalysisLaws → TransportIsometryExists → transportMultiplicationOperators
  OperatorBounds : ChartAnalysisLaws → transportMultiplicationOperators → transportedLaplacianDefect
  classBound : ChartAnalysisLaws → familyDeformationProperties
  finiteClasses : ExtendedLaws → transportedSigmaContinuous
  secondCompanion2 : ExtendedLaws → transportedNumberOperatorExpansion
  OperatorExpansion : ExtendedLaws → transportedTopFormsHolomorphic
  T1 : ExtendedLaws → Regular2
  hMulLe17 : ExtendedLaws → Regular2 → harmonicRegularityLift
  FormFiber : ExtendedLaws → DeformationMapLinearBound
  FrameModel : ExtendedLaws → DimensionInvariantUnderPullback
  HolomorphicFrameData : ExtendedLaws → transportedSigmaContinuous → transportedNumberOperatorExpansion → transportedTopFormsHolomorphic → FamilyVariesHolomorphically
  boundedForms : ExtendedLaws → harmonicRegularityLift → KernelImpliesGloballyExact

structure DirectionsIncluded : Prop where
  (M0 : FrobeniusMatrixProperties) (firstModel : GramDeterminantProperties) (auxRoute : WeightedPairingDeterminantBound) (analyticSupport : AnalyticDeterminantSupport) (S1 : SchwarzDiskBound)

structure CurvatureLaws : Prop extends ExtendedLaws where
  (FormFiber : DeformationMapLinearBound) (FrameModel : DimensionInvariantUnderPullback) (HolomorphicFrameData : FamilyVariesHolomorphically) (boundedForms : KernelImpliesGloballyExact) (hMulLe17 : harmonicRegularityLift)
  (C1 : GeneratedSheafContinuity) (approxLift : GramDetPluriLower) (fieldEmbedding : GramDetCurvatureBound) (matrixBound2 : HiggsSchwarzBound) (firstModel : GramDeterminantProperties)

theorem FoundationalLaws.lib (R : FoundationalLaws) (o : DirectionsIncluded) : BaseLaws2 :=
  have a3 := R.hHost R.A1
  have hScaledN := R.kaehlerIds R.A1 R.A2
  have hFirstIndexCard := R.harmonicChar hScaledN R.harmonicBase
  have hSecondBound2 := R.harmonicFiniteDim hScaledN hFirstIndexCard
  have hFirstSize := R.orthogonalSolvability hScaledN hFirstIndexCard hSecondBound2
  have hThirdBound := R.filtrationModule R.A1 hScaledN hFirstIndexCard hFirstSize
  have hFourthBound := R.FrameHeight R.A2 hScaledN hFirstIndexCard hFirstSize hThirdBound
  have g2 := R.G2 R.hGNonneg8
  have hComp := R.contractionIds R.hGNonneg8 g2
  have hCompStep := R.lefschetzTriple R.A1 R.A2 R.hGNonneg8 g2 hComp
  have hCompFinal := R.hodgeSign R.A1 R.hGNonneg8 g2 hComp hCompStep
  have e1 := R.delBarIds R.hGNonneg8 hComp
  have hDescent := R.integralEstimate e1 R.operatorBound
  have hE8 := R.E8 R.hGNonneg8 hComp e1
  ⟨R.hEstimate14, R.A1, R.A2, R.CanonicalFormConstruction R.A1 (R.LinearSubst R.hEstimate14 R.A1 a3 R.form_line_reduction) (R.JacobianTransfer R.hEstimate14 R.A1 a3 R.form_line_reduction), hScaledN, hFirstIndexCard, hSecondBound2, hFirstSize, hThirdBound, hFourthBound,
    R.frameHeightBounds R.A1 hScaledN hFirstIndexCard hFirstSize hThirdBound hFourthBound, R.AdjointOps R.A1 hScaledN hThirdBound hFourthBound (R.transported_basis_of_kaehler hScaledN hFourthBound), R.hGNonneg8, R.hOneLe11, g2, hComp, hCompStep, hCompFinal, R.Inputs4 R.A1 R.hGNonneg8 g2 hComp hCompStep hCompFinal,
    R.ComplexStructure2 R.A1 hComp, e1, R.E2 g2 hComp e1, R.levelEstimates, hDescent, R.E6 R.operatorBound, R.E7 R.hOneLe11 R.operatorBound hDescent hE8, hE8, R.auxIdentity, o.M0⟩

theorem FoundationalLaws.calc (R : FoundationalLaws) (o : DirectionsIncluded) : ChartAnalysisLaws :=
  have l := R.lib o
  have d1 := R.D1 l
  have d2 := R.D2 l d1
  have d3 := R.auxInput10 l d1 (R.HolomorphicChartDerivatives l d1)
  have hDerivation := R.SmoothBump l d1
  have hDerivSixZero := R.CompactUniformBounds l d1 d2 d3
  have hDerivFinal := R.PointwiseNormEstimates l d1 d2 d3 hDerivSixZero
  ⟨l, d1, d2, d3, R.HolomorphicChartDerivatives l d1, hDerivation, hDerivSixZero, hDerivFinal, R.PointwiseActionOperators l d1 d2 d3 hDerivation hDerivSixZero hDerivFinal, R.seriesInput d1, R.hJNonneg7 l d2 hDerivation hDerivFinal⟩

theorem FoundationalLaws.operator_models_exist (R : FoundationalLaws) (o : DirectionsIncluded) : ModelsExistWithFrame := by
  have c := R.calc o
  intro n V _ _ _ G Z
  refine ⟨R.StandardPencilLemmas c (R.heightTransfer c.toBaseLaws2 c.D1 c.auxInput10) n V G Z, fun K => ?_⟩
  obtain ⟨m, x, A, χ, hp, -⟩ := c.SmoothBump.1 n Z (fun x => chartAt (E n) x) (fun _ => Set.univ)
    fun x => ⟨Z.holomorphic x, mem_chart_source _ x, univ_mem⟩
  obtain ⟨κ, hκ⟩ := c.integralEstimate.1 n
  obtain ⟨J, hJSpec, hb, hs⟩ := R.formFiberModel c n V G Z K m _ A χ κ hp hκ
  have h2 := R.smoothingBound c n V G Z K m _ A χ κ J hp hκ hJSpec
  have hP : K.P.IsAdmissible11 := ⟨R.OperatorRealizationLemmas c (R.DifferentialSkewAdjointProof c) n V G Z K, J, hs, hb, h2.1, R.smoothingCommutes c n V G Z K m _ A χ κ J hp hκ hJSpec, h2.2,
    R.smoothingHomotopy c n V G Z K m _ A χ κ J hp hκ hJSpec, R.nearlyCompact c n V G Z K m _ A χ κ J hp hκ hJSpec⟩
  exact ⟨hP, (c.harmonicFiniteDim K.S K.P hP).2.1⟩

theorem FoundationalLaws.outputMatrix (R : FoundationalLaws) (o : DirectionsIncluded) : CurvatureLaws :=
  have c := R.calc o
  have hAux := R.EstimateFacts c (R.harmonicTransfer c)
  have h : ExtendedLaws := ⟨c, R.operator_models_exist o, R.HolomorphicFrameSmoothness c, R.K1 c, R.harmonicTransfer c, hAux, R.OperatorBounds c hAux, R.classBound c⟩
  have t2 := R.hMulLe17 h (R.T1 h)
  have hBound := R.fieldEmbedding o.M0 o.firstModel o.auxRoute o.analyticSupport (R.C0 R.A1 o.M0)
  ⟨h, R.FormFiber h, R.FrameModel h, R.HolomorphicFrameData h (R.finiteClasses h) (R.secondCompanion2 h) (R.OperatorExpansion h), R.boundedForms h t2, t2, R.C1 o.M0, R.approxLift o.firstModel o.analyticSupport, hBound,
    R.matrixBound2 o.S1 (R.C1 o.M0) hBound, o.firstModel⟩

end ProjectiveVarieties2.OperatorModel
