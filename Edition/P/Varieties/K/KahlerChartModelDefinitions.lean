/- Reading edition
Defines holomorphic and oriented smooth charts, chart pullbacks of metrics, vectors and
densities, local Kähler primitives, compact Hermitian manifolds, Hilbert section models
and the statements about deformations built on them.
-/

import P.Varieties.F.FormModelAxiomsAndEstimates

noncomputable section

open Filter Topology Metric Complex MeasureTheory UniformSpace
open Matrix hiding vec
open scoped ContDiff ComplexOrder InnerProductSpace
open SmoothHypersurfaces2 SmoothHypersurfaces2.OperatorModel

namespace ProjectiveVarieties2.OperatorModel

variable {n : ℕ}

abbrev ComplexChart (n : ℕ) (M : Type) [TopologicalSpace M] : Type := OpenPartialHomeomorph M (E n)

section ManifoldCharts
variable {M : Type} [TopologicalSpace M] [ChartedSpace (E n) M]

def translateWitt (c c' : ComplexChart n M) (y : E n) : E n →L[ℝ] E n := fderiv ℝ (c' ∘ c.symm) y

def toP (c : ComplexChart n M) (y : E n) : E n →L[ℝ] E n := translateWitt c (chartAt (E n) (c.symm y)) y
def fromChartDeriv (c : ComplexChart n M) (y : E n) : E n →L[ℝ] E n := translateWitt (chartAt (E n) (c.symm y)) c (chartAt (E n) (c.symm y) (c.symm y))

def IsOrientedSmoothChart (c : ComplexChart n M) : Prop := ∀ x₀ : M, ∀ x ∈ c.source ∩ (chartAt (E n) x₀).source,
  ContDiffAt ℝ ∞ (chartAt (E n) x₀ ∘ c.symm) (c x) ∧ ContDiffAt ℝ ∞ (c ∘ (chartAt (E n) x₀).symm) (chartAt (E n) x₀ x) ∧
    0 < (translateWitt c (chartAt (E n) x₀) (c x)).det
def IsHolomorphicChart (c : ComplexChart n M) : Prop := ∀ x₀ : M, ∀ x ∈ c.source ∩ (chartAt (E n) x₀).source,
  DifferentiableAt ℂ (chartAt (E n) x₀ ∘ c.symm) (c x) ∧
    DifferentiableAt ℂ (c ∘ (chartAt (E n) x₀).symm) (chartAt (E n) x₀ x)

def chartMetric (g : M → SquareMatrix n) (c : ComplexChart n M) (y : E n) : SquareMatrix n := pull (toP c y) (g (c.symm y))
def chartVector (w : M → E n) (c : ComplexChart n M) (y : E n) : E n := fromChartDeriv c y (w (c.symm y))
def chartEndo (μ : M → E n →L[ℝ] E n) (c : ComplexChart n M) (y : E n) : E n →L[ℝ] E n := fromChartDeriv c y ∘L μ (c.symm y) ∘L toP c y
def chartCovector (η : M → E n →L[ℝ] ℂ) (c : ComplexChart n M) (y : E n) : E n →L[ℝ] ℂ := η (c.symm y) ∘L toP c y
def chartDensity (Ω : M → ℂ) (c : ComplexChart n M) (y : E n) : ℂ := (toMatrix5 (toP c y)).det * Ω (c.symm y)

def IsLocallySmoothRep {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (R : ComplexChart n M → E n → F) : Prop :=
  ∀ x : M, ∃ c, IsHolomorphicChart c ∧ x ∈ c.source ∧ ∀ᶠ y in 𝓝 (c x), ContDiffAt ℝ ∞ (R c) y

def IsLocalKahlerPrimitive (g : E n → SquareMatrix n) (θ : E n → Fin n → ℂ) (y₀ : E n) : Prop := ∀ᶠ y in 𝓝 y₀, ContDiffAt ℝ ∞ θ y ∧
  ∀ j k, antiholomorphicPartial k (fun z => θ z j) y = g y j k ∧ holomorphicPartial k (fun z => θ z j) y = holomorphicPartial j (fun z => θ z k) y

def IsLocallyHolomorphic (Ω : M → ℂ) : Prop := ∀ x : M, ∃ c : ComplexChart n M, IsHolomorphicChart c ∧ x ∈ c.source ∧ IsHolomorphicNear (chartDensity Ω c) (c x)

def IsLocalRepresentative (μ : M → E n →L[ℝ] E n) (c : ComplexChart n M) (W : E n → E n) (x : M) : Prop := IsHolomorphicChart c ∧ x ∈ c.source ∧
  ∀ᶠ y in 𝓝 (c x), ContDiffAt ℝ ∞ W y ∧ complexLinearPart3 (chartEndo μ c y) = complexLinearPart3 (fderiv ℝ W y)

def IsLocallyDbarExact (μ : M → E n →L[ℝ] E n) : Prop := ∀ x, ∃ c W, IsLocalRepresentative μ c W x
def IsGloballyDbarExact (μ : M → E n →L[ℝ] E n) : Prop := ∃ w : M → E n, ∀ x, ∃ c, IsLocalRepresentative μ c (chartVector w c) x

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (G : FormFiberModel n V)

def FormFiberModel.rep (u : M → V) (c : ComplexChart n M) (y : E n) : V := G.Γ (toP c y) (u (c.symm y))
def FormFiberModel.chartOperator (a : M → V →L[ℂ] V) (c : ComplexChart n M) (y : E n) : V →L[ℂ] V :=
  G.Γ (toP c y) * a (c.symm y) * G.Γ (fromChartDeriv c y)
def FormFiberModel.standardPencilAt (u : M → V) (x : M) : V := G.fullOperator (G.rep u (chartAt (E n) x)) (chartAt (E n) x x)
def FormFiberModel.ext (c : ComplexChart n M) (f : E n → V) : M → V := c.source.indicator fun x => G.Γ (fromChartDeriv c (c x)) (f (c x))

end ManifoldCharts

structure KahlerManifold (n : ℕ) where
  M : Type
  [top : TopologicalSpace M]
  [t2 : T2Space M]
  [hCompact2 : CompactSpace M]
  [ch : ChartedSpace (E n) M]
  holomorphic : ∀ x : M, IsHolomorphicChart (chartAt (E n) x)
  g : M → SquareMatrix n
  pos : ∀ x, (g x).PosDef
  distancePotential : ∀ x : M, ∃ c θ, IsHolomorphicChart c ∧ x ∈ c.source ∧ IsLocalKahlerPrimitive (chartMetric g c) θ (c x)

attribute [instance] KahlerManifold.top KahlerManifold.t2 KahlerManifold.hCompact2 KahlerManifold.ch
instance (Z : KahlerManifold n) : MeasurableSpace Z.M := borel Z.M
instance (Z : KahlerManifold n) : BorelSpace Z.M := ⟨rfl⟩

def KahlerManifold.IsVolumeMeasure (Z : KahlerManifold n) (μ : Measure Z.M) : Prop := IsFiniteMeasure μ ∧ μ.IsOpenPosMeasure ∧ ∀ c : ComplexChart n Z.M, IsOrientedSmoothChart c →
  ∀ F : Z.M → ℂ, Continuous F → ∀ A ⊆ c.source, MeasurableSet A →
    ∫ x in A, F x ∂μ = ∫ y in c '' A, ((toP c y).det : ℝ) * (Z.g (c.symm y)).det * F (c.symm y)

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

structure SectionHilbertModel (G : FormFiberModel n V) (Z : KahlerManifold n) where
  μ : Measure Z.M
  exists_measure_of_chart_densities : Z.IsVolumeMeasure μ
  S : Type
  [grp : NormedAddCommGroup S]
  [inner_mulVec_eq_sum_star_conjTranspose : InnerProductSpace ℂ S]
  ι : S →ₗ[ℂ] Z.M → V
  inj : Function.Injective ι
  range : ∀ u, (∃ s, ι s = u) ↔ IsLocallySmoothRep (G.rep u)
  inner : ∀ s s', ⟪s, s'⟫_ℂ = ∫ x, G.q (ι s x) (G.σ (Z.g x) (ι s' x)) / (Z.g x).det ∂μ
  d : Module.End ℂ S
  d_eq : ∀ s, ι (d s) = G.standardPencilAt (ι s)

attribute [instance] SectionHilbertModel.grp SectionHilbertModel.inner_mulVec_eq_sum_star_conjTranspose

namespace SectionHilbertModel
variable {G : FormFiberModel n V} {Z Z₀ : KahlerManifold n} (K : SectionHilbertModel G Z)

def IntertwinesPointwise (X : K.S →L[ℂ] K.S) (a : Z.M → V →L[ℂ] V) : Prop := ∀ s x, K.ι (X s) x = a x (K.ι s x)
open Classical in
def liftOperator (a : Z.M → V →L[ℂ] V) : K.S →L[ℂ] K.S := if h : ∃ X, K.IntertwinesPointwise X a then h.choose else 0
open Classical in
def liftValue (u : Z.M → V) : K.S := if h : ∃ s, K.ι s = u then h.choose else 0
def P : HodgePackage K.S := ⟨n, K.d, K.liftOperator fun _ => G.N, K.liftOperator fun x => G.L (Z.g x), K.liftOperator fun x => G.Λ (Z.g x), K.liftOperator fun _ => G.h⟩
def endoAction (μ : Z.M → E n →L[ℝ] E n) : K.S →L[ℂ] K.S := K.liftOperator fun x => G.endoAction (μ x)
def beltramiBarAction (μ : Z.M → E n →L[ℝ] E n) : K.S →L[ℂ] K.S := K.liftOperator fun x => G.beltramiBarAction (μ x)
def top (Ω : Z.M → ℂ) : K.S := K.liftValue fun x => Ω x • G.top
def subspaceRank : ℕ := Module.finrank ℂ K.P.harmonicSubspace
end SectionHilbertModel

def pullbackChart {Z₀ Z : KahlerManifold n} (Φ : Z₀.M ≃ₜ Z.M) (c : ComplexChart n Z.M) : ComplexChart n Z₀.M := Φ.toOpenPartialHomeomorph.trans c

def PullbackChartsSmooth {Z₀ Z : KahlerManifold n} (Φ : Z₀.M ≃ₜ Z.M) : Prop := ∀ z : Z.M, IsOrientedSmoothChart (pullbackChart Φ (chartAt (E n) z))
def PullbackChartsHolomorphic {Z₀ Z : KahlerManifold n} (Φ : Z₀.M ≃ₜ Z.M) : Prop := ∀ z : Z.M, IsHolomorphicChart (pullbackChart Φ (chartAt (E n) z))

def SectionsTransport {G : FormFiberModel n V} {Z₀ Z : KahlerManifold n} (K₀ : SectionHilbertModel G Z₀) (K : SectionHilbertModel G Z) (Φ : Z₀.M ≃ₜ Z.M) (e : K.S →L[ℂ] K₀.S) : Prop :=
  ∀ c, IsOrientedSmoothChart c → ∀ s, ∀ y ∈ c.target, G.rep (K₀.ι (e s)) (pullbackChart Φ c) y = G.rep (K.ι s) c y

def PreservesKahlerClass {Z₀ Z : KahlerManifold n} (Φ : Z₀.M ≃ₜ Z.M) : Prop := ∃ η : Z₀.M → E n →L[ℝ] ℂ, ∀ x, ∃ (c₀ : ComplexChart n Z₀.M)
  (c : ComplexChart n Z.M) (hBase64 θ : E n → Fin n → ℂ) (ψ : E n → ℂ), IsHolomorphicChart c₀ ∧ IsHolomorphicChart c ∧ x ∈ c₀.source ∧ Φ x ∈ c.source ∧
    IsLocalKahlerPrimitive (chartMetric Z₀.g c₀) hBase64 (c₀ x) ∧ IsLocalKahlerPrimitive (chartMetric Z.g c) θ (c (Φ x)) ∧ ∀ᶠ y in 𝓝 (c₀ x), ContDiffAt ℝ ∞ ψ y ∧
      chartCovector η c₀ y = ∑ j, θ (c (Φ (c₀.symm y))) j • (coordProj2 j ∘L translateWitt c₀ (pullbackChart Φ c) y) - ∑ j, hBase64 y j • coordProj2 j + fderiv ℝ ψ y

section BanachValued
variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]

structure IsFamilyTrivialization (O : Set B) (Z : B → KahlerManifold n) (Z₀ : KahlerManifold n) (Φ : ∀ t : O, Z₀.M ≃ₜ (Z t).M)
    (μ : ∀ t, B → (Z t).M → E n →L[ℝ] E n) (𝓢 : Set (∀ t, (Z t).M → ℂ)) (D : Set (E n × B)) (c₀ : ComplexChart n Z₀.M)
    (c : ∀ t : O, ComplexChart n (Z t).M) (φ : E n × B → E n) : Prop where
  isOpen : IsOpen D
  sub : D ⊆ c₀.target ×ˢ O
  baseHolomorphic : IsHolomorphicChart c₀
  holomorphic : ∀ t, IsHolomorphicChart (c t)
  smooth : ContDiffOn ℝ ∞ φ D
  holo : ∀ q ∈ D, DifferentiableAt ℂ (fun t => φ (q.1, t)) q.2
  det : ∀ q ∈ D, 0 < (fderiv ℝ (fun y => φ (y, q.2)) q.1).det
  eq : ∀ (t : O) y, (y, t.1) ∈ D → Φ t (c₀.symm y) ∈ (c t).source ∧ c t (Φ t (c₀.symm y)) = φ (y, t)
  metric : ∃ γ : E n × B → SquareMatrix n, ContinuousOn γ D ∧ ∀ (t : O) y, (y, t.1) ∈ D → chartMetric (Z t).g (c t) (φ (y, t)) = γ (y, t)
  isVector_sum_elim : ∀ (t : O) y v, (y, t.1) ∈ D → ∃ X, complexLinearPart3 X = complexLinearPart3 (chartEndo (μ t v) (c t) (φ (y, t))) ∧
    X ∘L fderiv ℝ (fun y' => φ (y', t)) y = fderiv ℝ (fun y' => fderiv ℝ φ (y', t) (0, v)) y
  top : ∀ Ω ∈ 𝓢, ∃ F : E n × B → ℂ, ContDiffOn ℝ ∞ F D ∧ (∀ q ∈ D, DifferentiableAt ℂ (fun t => F (q.1, t)) q.2) ∧
    ∀ (t : O) y, (y, t.1) ∈ D → chartDensity (Ω t) (c t) (φ (y, t)) = F (y, t)

structure IsHolomorphicFamily2 (O : Set B) (Z : B → KahlerManifold n) (Z₀ : KahlerManifold n) (Φ : ∀ t : O, Z₀.M ≃ₜ (Z t).M)
    (μ : ∀ t, B → (Z t).M → E n →L[ℝ] E n) (𝓢 : Set (∀ t, (Z t).M → ℂ)) : Prop where
  isOpen : IsOpen O
  loc : ∀ x : Z₀.M, ∀ s ∈ O, ∃ D c₀ c φ, IsFamilyTrivialization O Z Z₀ Φ μ 𝓢 D c₀ c φ ∧ x ∈ c₀.source ∧ (c₀ x, s) ∈ D
  cls : ∀ t, PreservesKahlerClass (Φ t)
  top : ∀ Ω ∈ 𝓢, ∀ t ∈ O, IsLocallyHolomorphic (n := n) (Ω t)

end BanachValued

def forAllModels (p : ∀ (n : ℕ) (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    (G : FormFiberModel n V) (Z : KahlerManifold n) (_K : SectionHilbertModel G Z), Prop) : Prop :=
  forallFormModels fun n V _ _ _ G => ∀ (Z : KahlerManifold n) (K : SectionHilbertModel G Z), p n V G Z K

def ModelsExistWithFrame : Prop := forallFormModels fun n _ _ _ _ G => ∀ Z : KahlerManifold n, Nonempty (SectionHilbertModel G Z) ∧
  ∀ K : SectionHilbertModel G Z, K.P.IsAdmissible11 ∧ ∃ b : Fin K.subspaceRank → Completion K.S, K.P.IsAdaptedBasis2 b

def DeformationMapLinearBound : Prop := forAllModels fun n _ _ _ _ _ Z K => ∀ (r : ℕ) (b : Fin r → Completion K.S), K.P.IsAdaptedBasis2 b →
  ∀ μ μ' : Z.M → E n →L[ℝ] E n, IsLocallyDbarExact μ → IsLocallyDbarExact μ' →
    (∀ a : ℂ, IsLocallyDbarExact (a • μ + μ') ∧ K.endoAction (a • μ + μ') = a • K.endoAction μ + K.endoAction μ') ∧
    (IsGloballyDbarExact (μ - μ') → selfOpMatrix b (K.endoAction μ) = selfOpMatrix b (K.endoAction μ')) ∧
    ∀ c ≥ (0 : ℝ), (∀ x w, hermQuadForm (Z.g x) (complexLinearPart3 (μ x) w) ≤ c ^ 2 * hermQuadForm (Z.g x) w) → ‖exists_bounded_bezout_coefficients (selfOpMatrix b (K.endoAction μ))‖ ^ 2 ≤ r * (n * c) ^ 2

def DimensionInvariantUnderPullback : Prop := forAllModels fun n _ _ _ _ G Z K => ∀ (Z₀ : KahlerManifold n) (K₀ : SectionHilbertModel G Z₀) (Φ : Z₀.M ≃ₜ Z.M), PullbackChartsHolomorphic Φ →
  PreservesKahlerClass Φ → K.subspaceRank = K₀.subspaceRank ∧ ∀ (r r₀ : ℕ) (b : Fin r → Completion K.S) (b₀ : Fin r₀ → Completion K₀.S), K.P.IsAdaptedBasis2 b →
    K₀.P.IsAdaptedBasis2 b₀ → ∀ μ μ₀, (∀ x, ∃ c W, IsLocalRepresentative μ c W (Φ x) ∧ IsLocalRepresentative μ₀ (pullbackChart Φ c) W x) →
      ‖exists_bounded_bezout_coefficients (selfOpMatrix b (K.endoAction μ))‖ = ‖exists_bounded_bezout_coefficients (selfOpMatrix b₀ (K₀.endoAction μ₀))‖

def FamilyVariesHolomorphically : Prop := forAllModels fun n _ _ _ _ G Z₀ K₀ => forallBases fun B _ _ _ => ∀ (O : Set B) (Z : B → KahlerManifold n)
  (K : ∀ t, SectionHilbertModel G (Z t)) Φ μ 𝓢, IsHolomorphicFamily2 O Z Z₀ Φ μ 𝓢 → (∀ t ∈ O, (K t).subspaceRank = K₀.subspaceRank ∧ ∀ v, IsLocallyDbarExact (μ t v)) ∧
    ∀ (r : ℕ) (b : ∀ t, Fin r → Completion (K t).S), (∀ t ∈ O, (K t).P.IsAdaptedBasis2 (b t)) →
      ∃ θ : B → B →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ, (∀ t ∈ O, ∀ v, θ t v = selfOpMatrix (b t) ((K t).endoAction (μ t v))) ∧
        FormMatrixRepresentation n r O θ fun _ => {x | ∃ Ω ∈ 𝓢, x = fun t => co (b t) ((K t).top (Ω t))}

def KernelImpliesGloballyExact : Prop := forAllModels fun n _ _ _ _ _ Z K => ∀ (r : ℕ) (b : Fin r → Completion K.S), K.P.IsAdaptedBasis2 b →
  ∀ (μ : Z.M → E n →L[ℝ] E n) (Ω : Z.M → ℂ), IsLocallyHolomorphic (n := n) Ω → (∀ x, Ω x ≠ 0) → selfOpMatrix b (K.endoAction μ) = 0 →
    (∀ x, ∃ c W θ, ∃ φ : E n → ℂ, IsLocalRepresentative μ c W x ∧ IsLocalKahlerPrimitive (chartMetric Z.g c) θ (c x) ∧
      ∀ᶠ y in 𝓝 (c x), ContDiffAt ℝ ∞ φ y ∧ ∀ k, antiholomorphicPartial k φ y = ∑ j, W y j * chartMetric Z.g c y j k) →
    ∃ (w : Z.M → E n) (f : Z.M → ℂ), ∀ c x, IsHolomorphicChart c → x ∈ c.source → IsLocalRepresentative μ c (chartVector w c) x ∧
      ContDiffAt ℝ ∞ (f ∘ c.symm) (c x) ∧ ∀ k, antiholomorphicPartial k (f ∘ c.symm) (c x) = ∑ j, chartVector w c (c x) j * chartMetric Z.g c (c x) j k

def TopFormSectionProperties : Prop := forAllModels fun n _ _ _ _ G Z K => ∀ Ω : Z.M → ℂ, IsLocallyHolomorphic (n := n) Ω →
  K.ι (K.top Ω) = (fun x => Ω x • G.top) ∧ K.d (K.top Ω) = 0 ∧ K.P.halfDifferentialMinusCommutator (K.top Ω) = 0 ∧ K.P.T (K.top Ω) = (n : ℂ) • K.top Ω ∧
    ‖K.top Ω‖ ^ 2 = ∫ x, ‖Ω x‖ ^ 2 / (Z.g x).det.re ∂K.μ

end ProjectiveVarieties2.OperatorModel
