/- Reading edition
Defines admissible plurisubharmonic-type weights on constructible sets with associated
Monge–Ampère-style measures, and states locality, monotonicity, pushforward,
equidistribution, Montel-type and inverse-branch properties.
-/

import P.AdditionalResults.F.FiniteMapsAndReturningInverseBranches
import P.AdditionalResults.C.ComplexMongeAmpereMeasures
import P.AdditionalResults.C.ContractionNeighborhoodsAndRenewal

set_option autoImplicit false
noncomputable section
namespace Bound2.Z
open MeasureTheory Filter Topology Metric Set MvPolynomial Bound2.K BoundContext
open scoped NNReal ENNReal
open Function (Injective update)
open ComplexDynamics.Control (zeroLocus6 FiniteMapWithFiberNorm AnalyticOnBall)
open ComplexConeDynamics.approxClosure (E IsLogHomogeneousGreenFunction puncturedCone)

section cmFieldPropertiesProof
variable {ι : Type} [Fintype ι] {k : ℕ}
def CoordIndex (k : ℕ) (Z : Set (ι → ℂ)) : Prop := ∃ (p : Ideal (MvPolynomial ι ℂ)) (σ : MvPolynomial ι ℂ), p.IsPrime ∧ σ ∉ p ∧
  Algebra.trdeg ℂ (MvPolynomial ι ℂ ⧸ p) = k ∧ Z = {x ∈ zeroLocus6 p | eval x σ ≠ 0}
def IsNonzeroOn (Z : Set (ι → ℂ)) (P : MvPolynomial ι ℂ) : Prop := ∃ x ∈ Z, eval x P ≠ 0
def principalOpen (Z : Set (ι → ℂ)) (P : MvPolynomial ι ℂ) : Set (ι → ℂ) := {x ∈ Z | eval x P ≠ 0}
def ev {μ : Type} (q : μ → MvPolynomial ι ℂ) (x : ι → ℂ) : μ → ℂ := fun j => eval x (q j)
def IsAnalyticParametrization (Z : Set (ι → ℂ)) (D : Set (E k)) (γ : E k → ι → ℂ) : Prop := IsHolomorphicMapInto D γ Z ∧ IsPreconnected D ∧ InjOn γ D ∧
  (∀ z ∈ D, Injective (fderiv ℂ γ z)) ∧ ∀ P, IsNonzeroOn Z P → IsNonzeroOn (γ '' D) P
def IsAdmissibleWeight4 (Z : Set (ι → ℂ)) (u : (ι → ℂ) → ℝ) : Prop := ContinuousOn u Z ∧ (∃ C : ℝ, ∀ x ∈ Z, u x ≤ C * logOneAddNormSqHalf x + C) ∧
  ∃ w : ℕ → (ι → ℂ) → ℝ, ForAllAdmissibleData4 fun κ _ _ => ∀ (D : Set (κ → ℂ)) γ, IsHolomorphicMapInto D γ Z → analyticDynamics D (u ∘ γ) (w · ∘ γ)
def IsChartwiseMeasure (Z : Set (ι → ℂ)) (u : Fin k → (ι → ℂ) → ℝ) (m : Measure (ι → ℂ)) : Prop := m Zᶜ = 0 ∧ (∀ P, IsNonzeroOn Z P → m {x | eval x P = 0} = 0) ∧
  ∀ D γ, IsAnalyticParametrization Z D γ → ∀ A ⊆ D, MeasurableSet A → m (γ '' A) = mixedMongeAmpereMeasure D (u · ∘ γ) A
def mixedMeasure (Z : Set (ι → ℂ)) (u : Fin k → (ι → ℂ) → ℝ) : Measure (ι → ℂ) := Classical.epsilon (IsChartwiseMeasure Z u)
def IsDominantMap {μ : Type} [Fintype μ] (Z : Set (ι → ℂ)) (π : (ι → ℂ) → μ → ℂ) (Z' : Set (μ → ℂ)) : Prop := MapsTo π Z Z' ∧ (∀ P, IsNonzeroOn Z' P → IsNonzeroOn (π '' Z) P) ∧
  ∃ (q : μ → MvPolynomial ι ℂ) (b : MvPolynomial ι ℂ), ∀ x ∈ Z, eval x b ≠ 0 ∧ π x = (eval x b)⁻¹ • ev q x
def normalizeAt (o : ι) (x : ι → ℂ) : ι → ℂ := (x o)⁻¹ • x
def affineChart3 (p : Ideal (MvPolynomial ι ℂ)) (o : ι) : Set (ι → ℂ) := {x ∈ zeroLocus6 p | x o = 1}
def IsProjectivePrimeOfDimension (r : ℕ) (p : Ideal (MvPolynomial ι ℂ)) (o : ι) : Prop := p.IsPrime ∧ Hom p ∧ X o ∉ p ∧ Algebra.trdeg ℂ (MvPolynomial ι ℂ ⧸ p) = (r + 1 : ℕ)
end cmFieldPropertiesProof
def ForAllDimensionData (P : ∀ {ι : Type} [Fintype ι] (k : ℕ), Set (ι → ℂ) → Prop) : Prop := ∀ (ι : Type) [Fintype ι] k (Z : Set (ι → ℂ)), CoordIndex k Z → P k Z

def PrincipalOpenAndNormalizationProperties : Prop := (ForAllDimensionData fun {ι _} k Z => (∀ P, IsNonzeroOn Z P → CoordIndex k (principalOpen Z P)) ∧ ∃ p y N w, ∃ C : ℝ, 0 < N ∧ Z ⊆ zeroLocus6 p ∧ FiniteMapWithFiberNorm p ⊥ (ev (μ := Fin k) y) N w ∧
    IsNonzeroOn Z (bind₁ y w) ∧ principalOpen (zeroLocus6 p) (bind₁ y w) ⊆ Z ∧ (∀ P, IsNonzeroOn Z P ↔ P ∉ p) ∧ ∀ x ∈ zeroLocus6 p, logOneAddNormSqHalf x ≤ C * logOneAddNormSqHalf (ev y x) + C) ∧
  ∀ (ι : Type) [Fintype ι] r p (o : ι), IsProjectivePrimeOfDimension r p o → CoordIndex r (affineChart3 p o) ∧ ∀ m P, P.IsHomogeneous m → (IsNonzeroOn (affineChart3 p o) P ↔ P ∉ p)
def DensePreconnectedPrincipalOpen : Prop := ForAllDimensionData fun _ Z => ∀ P, IsNonzeroOn Z P → Z ⊆ closure (principalOpen Z P) ∧ ∃ w, IsNonzeroOn Z w ∧ P ∣ w ∧ IsPreconnected (principalOpen Z w)
def AdmissibleWeightClosure : Prop := ∀ (ι : Type) [Fintype ι] (Z : Set (ι → ℂ)), (∀ u v (c : ℝ≥0) (a : ℝ), IsAdmissibleWeight4 Z u → IsAdmissibleWeight4 Z v → IsAdmissibleWeight4 Z (fun x => u x + c * v x + a) ∧ IsAdmissibleWeight4 Z (u ⊔ v)) ∧
  (∀ (μ : Type) [Fintype μ] (q : μ → MvPolynomial ι ℂ), (∀ x ∈ Z, ev q x ≠ 0) → IsAdmissibleWeight4 Z (logEuclideanNorm ∘ ev q)) ∧
  ∀ (u : ℕ → (ι → ℂ) → ℝ) v, (∀ l, IsAdmissibleWeight4 Z (u l) ∧ ForAllAdmissibleData4 fun κ _ _ => ∀ (D : Set (κ → ℂ)) γ, IsHolomorphicMapInto D γ Z → IsSmoothPlurisubharmonicOn D (u l ∘ γ)) → TendstoUniformlyOn u v atTop Z → IsAdmissibleWeight4 Z v
def Loc {ι : Type} [Fintype ι] {k : ℕ} (Z : Set (ι → ℂ)) (u : Fin k → (ι → ℂ) → ℝ) : Prop := ∀ (D : Set (E k)) γ, IsHolomorphicMapInto D γ Z → withinBounds D (u · ∘ γ)
def LocalMeasureComparison : Prop := ForAllDimensionData fun {ι _} k Z => (∀ u : Fin k → _, Loc Z u → IsChartwiseMeasure Z u (mixedMeasure Z u)) ∧ ∀ (m m' : Measure (ι → ℂ)) (O : Set (ι → ℂ)) Q, IsOpen O → IsNonzeroOn Z Q → m Zᶜ = 0 →
  (∀ P, IsNonzeroOn Z P → m {x | eval x P = 0} = 0) → (∀ (D : Set (E k)) γ, IsAnalyticParametrization Z D γ → MapsTo γ D (principalOpen O Q) → ∀ A ⊆ D, MeasurableSet A → m (γ '' A) ≤ m' (γ '' A)) →
    m.restrict O ≤ m'
def MeasureLocalityOnCompacts : Prop := ForAllDimensionData fun {ι _} k Z => ∀ p y N w, p.IsPrime → FiniteMapWithFiberNorm p ⊥ (ev (μ := Fin k) y) N w → Z = principalOpen (zeroLocus6 p) (bind₁ y w) → ∀ (K : Set (ι → ℂ)) (u u' : Fin k → _),
  IsCompact K → K ⊆ Z → (∀ i, IsAdmissibleWeight4 Z (u i) ∧ IsAdmissibleWeight4 Z (u' i) ∧ EqOn (u i) (u' i) (Z \ K)) → mixedMeasure Z u K = mixedMeasure Z u' K
def MeasureMonotoneUnderDomination : Prop := ForAllDimensionData fun k Z => ∀ u u' : Fin k → _, (∀ i, IsAdmissibleWeight4 Z (u i) ∧ IsAdmissibleWeight4 Z (u' i) ∧ ∃ C : ℝ, ∀ x ∈ Z, u i x ≤ u' i x + C) →
  mixedMeasure Z u univ ≤ mixedMeasure Z u' univ ∧ mixedMeasure Z u' univ ≠ ⊤
def MeasureSublevelComparison : Prop := ForAllDimensionData fun k Z => ∀ u u' a b (g C : ℝ) (ε : ℝ≥0), IsAdmissibleWeight4 Z u → IsAdmissibleWeight4 Z u' → IsAdmissibleWeight4 Z a → IsAdmissibleWeight4 Z b →
  (∀ x ∈ Z, |u x - u' x| ≤ g ∧ a x ≤ ε * u' x + C ∧ b x ≤ ε * u' x + C) → (mixedMeasure Z fun _ : Fin k => u).real {x | g < a x - b x} ≤
    (mixedMeasure Z fun _ : Fin k => u').real {x | -g ≤ a x - b x} + ((1 + ε) ^ k - 1) * (mixedMeasure Z fun _ : Fin k => u').real univ
def existsUnitJacobianMinor : Prop := ForAllDimensionData fun k Z => ForAllDimensionData fun j Z' => ∀ π, IsDominantMap Z π Z' → (∀ (D : Set (E k)) γ, IsAnalyticParametrization Z D γ → (∀ z ∈ D, growthRate (π ∘ γ) z ≤ j) ∧ ∃ z ∈ D, growthRate (π ∘ γ) z = j) ∧
  (j = k → (∀ P, IsNonzeroOn Z P → ∃ Q, IsNonzeroOn Z' Q ∧ ∀ x ∈ Z, eval x P = 0 → eval (π x) Q = 0) ∧
    ∃ (N : ℕ) (Q : _), 0 < N ∧ IsNonzeroOn Z' Q ∧ ∀ y ∈ principalOpen Z' Q, {x ∈ Z | π x = y}.encard = N)
def PushforwardFiberSumFormula : Prop := ForAllDimensionData fun k Z => ∀ (μ : Type) [Fintype μ] (Z' : Set (μ → ℂ)) π (u : Fin k → _), CoordIndex k Z' → IsDominantMap Z π Z' → Loc Z' u → ∀ g, Measurable g →
  ∫⁻ x, g x ∂mixedMeasure Z (u · ∘ π) = ∫⁻ y, ∑' x : {x ∈ Z | π x = y}, g x ∂mixedMeasure Z' u
def MixedMeasureZeroIffDimensionLtCard : Prop := ForAllDimensionData fun k Z => ForAllDimensionData fun j Z' => ∀ (μ : Type) [Fintype μ] (Z₀ : Set (μ → ℂ)) π π₀ (s : Finset (Fin k)), CoordIndex k Z₀ → IsDominantMap Z π Z' → IsDominantMap Z π₀ Z₀ →
  (mixedMeasure Z (fun i => if i ∈ s then logOneAddNormSqHalf ∘ π else logOneAddNormSqHalf ∘ π₀) = 0 ↔ j < s.card)
def GreenFunctionAdmissible : Prop := ∀ (T : Scheme2 ℂ) G, IsLogHomogeneousGreenFunction T G → ∀ (ι : Type) [Fintype ι] (Z : Set (ι → ℂ)) q, MapsTo (ev q) Z (puncturedCone T) → IsAdmissibleWeight4 Z (G ∘ ev q)

variable (S : Scheme2 ℂ) (G : (S.ι → ℂ) → ℝ) (o : S.ι)
def segmentProfile (r : ℕ) (p : Ideal S.R) : Measure (S.ι → ℂ) := (mixedMeasure (affineChart3 p o) (fun _ : Fin r => G) univ)⁻¹ • mixedMeasure (affineChart3 p o) fun _ : Fin r => G
def normalizedIterate (n : ℕ) (x : S.ι → ℂ) : S.ι → ℂ := normalizeAt o (S.map_mem2^[n] x)
def averagedPushforwardsConverge (r : ℕ) (p : Ideal S.R) : Prop := ∃ φ : ℕ → ℕ, StrictMono φ ∧
  TendstoVaguelyOn univ atTop (fun M => (φ M : ℝ≥0∞)⁻¹ • ∑ n ∈ Finset.range (φ M), (segmentProfile S G o r p).map (normalizedIterate S o n)) (segmentProfile S G o (S.n - 1) S.I)
def IsBoundedIterateSection {r : ℕ} (p : Ideal S.R) (n : ℕ) (l : (S.ι → ℂ) →L[ℂ] E r) (c : E r) (e C : ℝ) (s : E r → S.ι → ℂ) : Prop := AnalyticOnBall s c e ∧
  ∀ w ∈ ball c e, s w ∈ affineChart3 p o ∧ normalizedIterate S o n (s w) o = 1 ∧ l (normalizedIterate S o n (s w)) = w ∧ ‖normalizedIterate S o n (s w)‖ ≤ C
def ProjectedFiberAndSectionBounds : Prop := ∀ (S : Scheme2 ℂ) G o r p, IsLogHomogeneousGreenFunction S G → S.I ≤ p → IsProjectivePrimeOfDimension r p o → ∃ L : Finset ((S.ι → ℂ) →L[ℂ] E r),
  (∃ C : ℕ, ∀ n, ∀ l ∈ L, ∀ᵐ w, {x ∈ affineChart3 p o | normalizedIterate S o n x o = 1 ∧ l (normalizedIterate S o n x) = w}.encard ≤ (C * S.d ^ (n * r) : ℕ)) ∧
  ∀ R ε : ℝ, 0 < ε → ∃ e > (0 : ℝ), ∃ C : ℝ, ∀ n, (segmentProfile S G o r p).real {x | normalizedIterate S o n x o = 1 ∧ ‖normalizedIterate S o n x‖ ≤ R ∧
    ¬ ∃ l ∈ L, ∃ s, IsBoundedIterateSection S o p n l (l (normalizedIterate S o n x)) e C s ∧ s (l (normalizedIterate S o n x)) = x} ≤ ε
def SimultaneousFiniteIterateProjections : Prop := ∀ (S : Scheme2 ℂ) o r p, S.I ≤ p → IsProjectivePrimeOfDimension r p o → ∃ g : (S.ι → ℂ) ≃L[ℂ] S.ι → ℂ, ∀ n (φ : Fin r ↪ S.ι), X o ∉ S.push^[n] p →
  ∃ N w, 0 < N ∧ FiniteMapWithFiberNorm p ⊥ (fun x => (Fin.cons (S.map_mem2^[n] x o) (g (S.map_mem2^[n] x) ∘ φ) : E (r + 1))) N w ∧
    ∀ x ∈ zeroLocus6 p, S.map_mem2^[n] x o = 0 → g (S.map_mem2^[n] x) ∘ φ = 0 → x = 0
def RationalLocalInverseDerivativeBounds : Prop := ForAllDimensionData fun {ι _} k Z => ∃ c : ℕ, ∀ (m : ℕ) (q : Fin k → _) b, 1 ≤ m → (∀ i, (q i).totalDegree ≤ m) → b.totalDegree ≤ m → IsNonzeroOn Z b →
  IsDominantMap (principalOpen Z b) (fun x => (eval x b)⁻¹ • ev q x) univ → ∃ δ, IsNonzeroOn Z δ ∧ b ∣ δ ∧ δ.totalDegree ≤ c * m ∧ ∃ derivOp : E k → MvPolynomial ι ℂ → MvPolynomial ι ℂ,
    (∀ v P, (derivOp v P).totalDegree ≤ P.totalDegree + c * m) ∧ ∀ x ∈ principalOpen Z δ, ∃ s : E k → ι → ℂ, ∃ z, AnalyticAt ℂ s z ∧ s z = x ∧ map s (𝓝 z) = 𝓝[Z] x ∧
      (∀ᶠ w in 𝓝 z, (eval (s w) b)⁻¹ • ev q (s w) = w) ∧ ∀ v P, eval x δ * fderiv ℂ (fun w => eval (s w) P) z v = eval x (derivOp v P)
def OmittedValuesUniformBound : Prop := ∃ Γ : Finset ℂ, ∀ R : ℝ, ∃ A ≥ (1 : ℝ), ∀ (e : ℝ) (φ : ℂ → ℂ), AnalyticOnNhd ℂ φ (ball 0 e) → (∀ τ ∈ ball (0 : ℂ) e, φ τ ∉ Γ) → ‖φ 0‖ ≤ R →
  ∀ τ ∈ ball (0 : ℂ) (e / A), ‖φ τ‖ ≤ A
def directionalTaylorCoeff {k : ℕ} (φ : E k → ℂ) (c v : E k) (j : ℕ) : ℂ := iteratedDeriv j (fun τ : ℂ => φ (c + τ • v)) 0 / j.factorial
def DirectionalTaylorBoundsAndExtension : Prop := ∀ k, ∃ A ≥ (1 : ℝ), ∀ (φ : E k → ℂ) c (t : ℝ), 0 < t → AnalyticAt ℂ φ c → (∀ j, Continuous (directionalTaylorCoeff φ c · j)) ∧
  (volume (ball (0 : E k) 1) ≤ 2 * volume {v ∈ ball (0 : E k) 1 | ∀ j ≥ 1, ‖directionalTaylorCoeff φ c v j‖ ≤ t ^ j} → ∀ v ∈ ball (0 : E k) 1, ∀ j ≥ 1, ‖directionalTaylorCoeff φ c v j‖ ≤ (A * t) ^ j) ∧
  ((∀ v ∈ ball (0 : E k) 1, ∀ j ≥ 1, ‖directionalTaylorCoeff φ c v j‖ ≤ t ^ j) → ∃ ψ, AnalyticOnBall ψ c (1 / (2 * t)) ∧ ψ =ᶠ[𝓝 c] φ ∧ ∀ w ∈ ball c (1 / (2 * t)), ‖ψ w - φ c‖ ≤ 1)
def HasSectionWithTaylorBounds {ι μ : Type} [Fintype ι] {k : ℕ} (Z : Set (ι → ℂ)) (π : (ι → ℂ) → E k) (ψ : (ι → ℂ) → μ → ℂ) (t : ℝ) (x : ι → ℂ) : Prop := ∃ s, AnalyticAt ℂ s (π x) ∧ s (π x) = x ∧
  (∀ᶠ w in 𝓝 (π x), s w ∈ Z ∧ π (s w) = w) ∧ ∀ i, ∀ v ∈ ball (0 : E k) 1, ∀ j ≥ 1, ‖directionalTaylorCoeff (fun w => ψ (s w) i) (π x) v j‖ ≤ t ^ j
def rationalMap {ι μ : Type} [Fintype ι] (q : μ → MvPolynomial ι ℂ) (b : MvPolynomial ι ℂ) (x : ι → ℂ) : μ → ℂ := (eval x b)⁻¹ • ev q x
def RationalMapSectionSizeBounds : Prop := ForAllDimensionData fun {ι _} k Z => ∃ c : ℕ, ∀ (m : ℕ) (μ : Type) [Fintype μ] (q : μ → _) b (φ : Fin k → μ), 1 ≤ m → (∀ i, (q i).totalDegree ≤ m) → b.totalDegree ≤ m →
  IsNonzeroOn Z b → IsDominantMap (principalOpen Z b) (rationalMap (q ∘ φ) b) univ → ∃ (δ : _) (A : ℕ → (ι → ℂ) → ℝ), IsNonzeroOn Z δ ∧ b ∣ δ ∧ δ.totalDegree ≤ c * m ∧ Monotone A ∧
    (∀ J, IsAdmissibleWeight4 (principalOpen Z δ) (A J) ∧ ∃ C : ℝ, ∀ x ∈ principalOpen Z δ, A J x ≤ c * m * logOneAddNormSqHalf x + C) ∧ ∀ x ∈ principalOpen Z δ, ∀ t ≥ (1 : ℝ),
      (HasSectionWithTaylorBounds Z (rationalMap (q ∘ φ) b) (fun x => Sum.elim x (rationalMap q b x)) t x → ∀ J, A J x ≤ 2 * Real.log ‖eval x δ‖ + Real.log t + 1) ∧
      ((∀ J, A J x ≤ 2 * Real.log ‖eval x δ‖ + Real.log t) → HasSectionWithTaylorBounds Z (rationalMap (q ∘ φ) b) (fun x => Sum.elim x (rationalMap q b x)) t x)
def MixedMeasureLeCoordinateSum : Prop := ForAllDimensionData fun k Z => ∀ (μ : Type) [Fintype μ] [DecidableEq μ] (q : μ → _) b, (∀ x ∈ Z, eval x b ≠ 0) →
  (mixedMeasure Z fun _ : Fin k => logOneAddNormSqHalf ∘ rationalMap q b) ≤ ∑ φ : Fin k ↪ μ, mixedMeasure Z fun i x => ‖rationalMap q b x (φ i)‖ ^ 2
def ExceptionalSectionCountBound : Prop := ∀ (ι μ : Type) [Fintype ι] [Fintype μ] r p (o : ι), IsProjectivePrimeOfDimension r p o → ∀ (R : ℝ) (ε : ℝ≥0), 0 < ε → ∃ t ≥ (1 : ℝ), ∀ (m : ℕ) (q : μ → _) b (φ : Fin r → μ) N w,
  1 ≤ m → (∀ i, (q i).IsHomogeneous m) → b.IsHomogeneous m → FiniteMapWithFiberNorm p ⊥ (ev (Fin.cons b (q ∘ φ) : Fin (r + 1) → _)) N w → 0 < N →
  (∀ x ∈ zeroLocus6 p, eval x b = 0 → ev (q ∘ φ) x = 0 → x = 0) → IsDominantMap (principalOpen (affineChart3 p o) b) (rationalMap (q ∘ φ) b) univ ∧
    (∀ᵐ c, m * {x ∈ principalOpen (affineChart3 p o) b | rationalMap (q ∘ φ) b x = c}.encard = N) ∧ m * ∫⁻ c, ({x ∈ principalOpen (affineChart3 p o) b | rationalMap (q ∘ φ) b x = c ∧ ‖x‖ ≤ R ∧ ‖rationalMap q b x‖ ≤ R ∧
      ¬ HasSectionWithTaylorBounds (affineChart3 p o) (rationalMap (q ∘ φ) b) (fun x => Sum.elim x (rationalMap q b x)) t x}.encard : ℝ≥0∞) ≤ ε * N
def FiberBoundsFromAnalyticEstimates : Prop := StandardMongeAmpereDensityAndMoments → MeasureStatement → PlurisubharmonicExamples → PrincipalOpenAndNormalizationProperties → AdmissibleWeightClosure → LocalMeasureComparison → MeasureMonotoneUnderDomination → MeasureSublevelComparison → PushforwardFiberSumFormula → MixedMeasureZeroIffDimensionLtCard → GreenFunctionAdmissible → SimultaneousFiniteIterateProjections → DirectionalTaylorBoundsAndExtension → RationalMapSectionSizeBounds → MixedMeasureLeCoordinateSum → ExceptionalSectionCountBound → ProjectedFiberAndSectionBounds

def InvariantMeasureProperties : Prop := ∀ (S : Scheme2 ℂ) G o, IsLogHomogeneousGreenFunction S G → X o ∉ S.I → MeasurePreserving (normalizedIterate S o 1) (segmentProfile S G o (S.n - 1) S.I) (segmentProfile S G o (S.n - 1) S.I) ∧
  IsProbabilityMeasure (segmentProfile S G o (S.n - 1) S.I) ∧ ∀ N e, ComplexDynamics.Control.LinearApproachCondition S N e → N = S.d ^ S.n
def ManyShrinkingInverseBranches : Prop := ComplexDynamics.Control.ForAllAdmissiblePresentations fun S N => ∀ P ∉ S.I, ∃ W ∉ S.I, ∀ a r s, ComplexDynamics.Control.IsAnalyticParametrization S a r s → (∀ z ∈ ball a r, eval (s z) W ≠ 0) → ∀ ε > (0 : ℝ), ∃ b, ∀ i,
  ∃ (m : ℕ) (σ : Fin m → E S.n → S.ι → ℂ), N ^ i ≤ 2 * m ∧ ComplexDynamics.Control.IsAnalyticInverseBranchFamily S i a (r / 32) σ ∧ ∀ j, ∀ z ∈ ball a (r / 32), S.map_mem2^[i] (σ j z) = s z ∧
    ∀ k ≤ i, eval (S.map_mem2^[k] (σ j z)) P ≠ 0 ∧ (k + b ≤ i → ‖S.map_mem2^[k] (σ j z) - S.map_mem2^[k] (σ j a)‖ ≤ ε)

end Bound2.Z
