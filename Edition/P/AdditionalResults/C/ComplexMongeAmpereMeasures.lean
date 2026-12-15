/- Reading edition
Defines mixed complex Monge–Ampère measures of plurisubharmonic tuples as limits of smooth
approximations and records uniqueness, locality, multilinearity, continuity, mass bounds,
pullbacks and block determinant factorizations.
-/

import Mathlib

set_option autoImplicit false
noncomputable section
namespace Bound2.K
open MeasureTheory Filter Topology Metric Set
open scoped ComplexOrder ContDiff NNReal ENNReal
open Function (Injective Bijective update)

section cmFieldPropertiesProof
variable {κ : Type} [Fintype κ] [DecidableEq κ]
def holomorphicPartial2 (u : (κ → ℂ) → ℂ) (a : κ) (z : κ → ℂ) : ℂ :=
  (fderiv ℝ u z (Pi.single a 1) - Complex.I * fderiv ℝ u z (Pi.single a Complex.I)) / 2
def level2 (u : (κ → ℂ) → ℝ) (z : κ → ℂ) : Matrix κ κ ℂ := fun a b => holomorphicPartial2 (fun y => star (holomorphicPartial2 (fun x => (u x : ℂ)) b y)) a z
def scaledMixedDiscriminant (H : κ → Matrix κ κ ℂ) : ℝ := (2 / Real.pi) ^ Fintype.card κ *
  (∑ σ : Equiv.Perm κ, ∑ τ : Equiv.Perm κ, ((Equiv.Perm.sign σ * Equiv.Perm.sign τ : ℤˣ) : ℤ) * ∏ i, H i (σ i) (τ i)).re
def mixedMongeAmpereDensity (u : κ → (κ → ℂ) → ℝ) (z : κ → ℂ) : ℝ := scaledMixedDiscriminant fun i => level2 (u i) z
def IsSmoothPlurisubharmonicOn (U : Set (κ → ℂ)) (u : (κ → ℂ) → ℝ) : Prop := ContDiffOn ℝ ∞ u U ∧ ∀ z ∈ U, (level2 u z).PosSemidef
def analyticDynamics (U : Set (κ → ℂ)) (u : (κ → ℂ) → ℝ) (w : ℕ → (κ → ℂ) → ℝ) : Prop := (∀ l, IsSmoothPlurisubharmonicOn U (w l)) ∧ TendstoLocallyUniformlyOn w u atTop U
def IsPlurisubharmonicOn (U : Set (κ → ℂ)) (u : (κ → ℂ) → ℝ) : Prop := ∃ w, analyticDynamics U u w
def IsPluriharmonicOn (U : Set (κ → ℂ)) (h : (κ → ℂ) → ℝ) : Prop := IsSmoothPlurisubharmonicOn U h ∧ IsSmoothPlurisubharmonicOn U (-h)
def IsTestFunctionOn {X : Type} [TopologicalSpace X] (U : Set X) (χ : X → ℝ) : Prop := Continuous χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ U
def IsCarriedByAndFiniteOnCompacts {X : Type} [TopologicalSpace X] [MeasurableSpace X] (U : Set X) (m : Measure X) : Prop :=
  m Uᶜ = 0 ∧ ∀ K ⊆ U, IsCompact K → m K < ⊤
def TendstoVaguelyOn {X I : Type} [TopologicalSpace X] [MeasurableSpace X] (U : Set X) (F : Filter I) (m : I → Measure X) (m' : Measure X) : Prop :=
  ∀ χ, IsTestFunctionOn U χ → Tendsto (fun i => ∫ z, χ z ∂m i) F (𝓝 (∫ z, χ z ∂m'))
def IsMongeAmpereLimit (U : Set (κ → ℂ)) (u : κ → (κ → ℂ) → ℝ) (m : Measure (κ → ℂ)) : Prop := IsCarriedByAndFiniteOnCompacts U m ∧
  ∀ w : κ → ℕ → (κ → ℂ) → ℝ, (∀ i, analyticDynamics U (u i) (w i)) → ∀ χ, IsTestFunctionOn U χ →
    Tendsto (fun l => ∫ z, χ z * mixedMongeAmpereDensity (w · l) z) atTop (𝓝 (∫ z, χ z ∂m))
def mixedMongeAmpereMeasure (U : Set (κ → ℂ)) (u : κ → (κ → ℂ) → ℝ) : Measure (κ → ℂ) := Classical.epsilon (IsMongeAmpereLimit U u)
def withinBounds (U : Set (κ → ℂ)) (u : κ → (κ → ℂ) → ℝ) : Prop := IsOpen U ∧ ∀ i, IsPlurisubharmonicOn U (u i)
def euclideanNormSq {ι : Type} [Fintype ι] (z : ι → ℂ) : ℝ := ∑ i, ‖z i‖ ^ 2
def logEuclideanNorm {ι : Type} [Fintype ι] (z : ι → ℂ) : ℝ := Real.log (euclideanNormSq z) / 2
def logOneAddNormSqHalf {ι : Type} [Fintype ι] (z : ι → ℂ) : ℝ := Real.log (1 + euclideanNormSq z) / 2
def IsHolomorphicMapInto {ι : Type} [Fintype ι] (D : Set (κ → ℂ)) (γ : (κ → ℂ) → ι → ℂ) (M : Set (ι → ℂ)) : Prop :=
  IsOpen D ∧ AnalyticOnNhd ℂ γ D ∧ MapsTo γ D M
def growthRate {ι : Type} [Fintype ι] (γ : (κ → ℂ) → ι → ℂ) (z : κ → ℂ) : ℕ := Module.finrank ℂ (LinearMap.range (fderiv ℂ γ z).toLinearMap)
end cmFieldPropertiesProof
def ForAllAdmissibleData4 (P : ∀ (κ : Type) [Fintype κ] [DecidableEq κ], Prop) : Prop := ∀ (κ : Type) [Fintype κ] [DecidableEq κ], P κ

def MixedDiscriminantProperties : Prop := ForAllAdmissibleData4 fun κ _ _ => ∀ H : κ → Matrix κ κ ℂ, (∀ σ : Equiv.Perm κ, scaledMixedDiscriminant (H ∘ σ) = scaledMixedDiscriminant H) ∧ ((∀ i, (H i).PosSemidef) → 0 ≤ scaledMixedDiscriminant H) ∧
  (∀ A : Matrix κ κ ℂ, scaledMixedDiscriminant (fun i => A * H i * A.conjTranspose) = ‖A.det‖ ^ 2 * scaledMixedDiscriminant H) ∧
  (∀ i A (c : ℝ), scaledMixedDiscriminant (update H i (H i + (c : ℂ) • A)) = scaledMixedDiscriminant H + c * scaledMixedDiscriminant (update H i A)) ∧
  ∀ (s : Finset κ) (W : Submodule ℂ (κ → ℂ)), (∀ i, (H i).PosSemidef) → (∀ i ∈ s, ∀ v ∈ W, Matrix.vecMul v (H i) = 0) →
    (Fintype.card κ < Module.finrank ℂ W + s.card → scaledMixedDiscriminant H = 0) ∧ ((∀ i ∉ s, (H i).PosDef) → (∀ i ∈ s, ∀ v, Matrix.vecMul v (H i) = 0 → v ∈ W) →
      Module.finrank ℂ W + s.card ≤ Fintype.card κ → 0 < scaledMixedDiscriminant H)
def HolomorphicPullbackProperties : Prop := ForAllAdmissibleData4 fun κ _ _ => ForAllAdmissibleData4 fun ι _ _ => ∀ (D : Set (κ → ℂ)) (U : Set (ι → ℂ)) γ u, IsOpen U → IsHolomorphicMapInto D γ U →
  (ContDiffOn ℝ ∞ u U → ContDiffOn ℝ ∞ (u ∘ γ) D ∧ ∀ z ∈ D, ∀ A : Matrix κ ι ℂ, (∀ a i, A a i = fderiv ℂ γ z (Pi.single a 1) i) →
    level2 (u ∘ γ) z = A * level2 u (γ z) * A.conjTranspose) ∧ (IsSmoothPlurisubharmonicOn U u → IsSmoothPlurisubharmonicOn D (u ∘ γ)) ∧ (IsPlurisubharmonicOn U u → IsPlurisubharmonicOn D (u ∘ γ))
def PlurisubharmonicExamples : Prop := ForAllAdmissibleData4 fun κ _ _ => (∀ z : κ → ℂ, level2 euclideanNormSq z = 1 ∧ (level2 logOneAddNormSqHalf z).PosDef) ∧ IsSmoothPlurisubharmonicOn {z : κ → ℂ | z ≠ 0} logEuclideanNorm ∧ IsSmoothPlurisubharmonicOn (univ : Set (κ → ℂ)) (euclideanNormSq - logOneAddNormSqHalf) ∧
  (∀ z : κ → ℂ, z ≠ 0 → ∀ v, Matrix.vecMul v (level2 logEuclideanNorm z) = 0 ↔ v ∈ ℂ ∙ z) ∧ ∀ U : Set (κ → ℂ), IsOpen U →
  (∀ p : (κ → ℂ) → ℂ, AnalyticOnNhd ℂ p U → IsPluriharmonicOn U (fun z => (p z).re) ∧ ((∀ z ∈ U, p z ≠ 0) → IsPluriharmonicOn U fun z => Real.log ‖p z‖)) ∧
  ∀ u v, IsSmoothPlurisubharmonicOn U u → IsSmoothPlurisubharmonicOn U v → (∀ c ≥ (0 : ℝ), IsSmoothPlurisubharmonicOn U (u + c • v)) ∧ ∀ ε > (0 : ℝ), IsSmoothPlurisubharmonicOn U fun z => ε * Real.log (Real.exp (u z / ε) + Real.exp (v z / ε))
def MixedHessianIntegrationByParts : Prop := ForAllAdmissibleData4 fun κ _ _ => ∀ (A : Type) [CommRing A] [Algebra ℂ A] (D : κ ⊕ κ → Derivation ℂ A A) (J : Ideal A) (φ : A →+ ℂ),
  (∀ c c' x, D c (D c' x) = D c' (D c x)) → (∀ c, ∀ x ∈ J, D c x ∈ J ∧ φ (D c x) = 0) →
    let mixedDeriv := fun u : κ → A => ∑ σ : Equiv.Perm κ, ∑ τ : Equiv.Perm κ, ((Equiv.Perm.sign σ * Equiv.Perm.sign τ : ℤˣ) : ℤ) * ∏ j, D (.inl (σ j)) (D (.inr (τ j)) (u j))
    ∀ a ∈ J, ∀ u i, φ (a * mixedDeriv u) = φ (u i * mixedDeriv (update u i a))
def MongeAmpereIntegrationByParts : Prop := ForAllAdmissibleData4 fun κ _ _ => ∀ (U : Set (κ → ℂ)) a (u : κ → (κ → ℂ) → ℝ) i, IsOpen U → IsTestFunctionOn U a → ContDiff ℝ ∞ a →
  (∀ j, ContDiffOn ℝ ∞ (u j) U) → ∫ z, a z * mixedMongeAmpereDensity u z = ∫ z, u i z * mixedMongeAmpereDensity (update u i a) z
def LocalMassBoundSmooth : Prop := ForAllAdmissibleData4 fun κ _ _ => ∀ U K : Set (κ → ℂ), IsOpen U → IsCompact K → K ⊆ U → ∃ (K' : Set (κ → ℂ)) (C : ℝ), IsCompact K' ∧ K' ⊆ U ∧ K ⊆ interior K' ∧
  ∀ (u : κ → (κ → ℂ) → ℝ) (M : κ → ℝ), (∀ i, IsSmoothPlurisubharmonicOn (interior K') (u i) ∧ ∀ z ∈ interior K', |u i z| ≤ M i) → ∫ z in K, mixedMongeAmpereDensity u z ≤ C * ∏ i, M i
def MixedMongeAmpereIntegralStability : Prop := ForAllAdmissibleData4 fun κ _ _ => ∀ (U : Set (κ → ℂ)) χ, IsOpen U → IsTestFunctionOn U χ → ContDiff ℝ ∞ χ → ∃ (K' : Set (κ → ℂ)) (C : ℝ), IsCompact K' ∧ K' ⊆ U ∧
  tsupport χ ⊆ interior K' ∧ ∀ (u u' : κ → (κ → ℂ) → ℝ) (M δ : ℝ), 0 ≤ M → 0 ≤ δ → (∀ i, IsSmoothPlurisubharmonicOn (interior K') (u i) ∧ IsSmoothPlurisubharmonicOn (interior K') (u' i) ∧
    ∀ z ∈ interior K', |u i z| ≤ M ∧ |u' i z| ≤ M ∧ (¬ (χ =ᶠ[𝓝 z] fun _ => χ z) → |u i z - u' i z| ≤ δ)) →
      |(∫ z, χ z * mixedMongeAmpereDensity u z) - ∫ z, χ z * mixedMongeAmpereDensity u' z| ≤ C * δ * (1 + M) ^ Fintype.card κ
def VagueConvergenceAndMeasureOrderProperties : Prop := ForAllAdmissibleData4 fun κ _ _ => ∀ U : Set (κ → ℂ), IsOpen U → (∀ m m', IsCarriedByAndFiniteOnCompacts U m → IsCarriedByAndFiniteOnCompacts U m' →
    (∀ χ, IsTestFunctionOn U χ → ContDiff ℝ ∞ χ → 0 ≤ χ → ∫ z, χ z ∂m ≤ ∫ z, χ z ∂m') → m ≤ m') ∧
  ∀ m : ℕ → Measure (κ → ℂ), (∀ K ⊆ U, IsCompact K → ∃ C : ℝ≥0, ∀ᶠ l in atTop, m l K ≤ C) →
    ((∀ χ, IsTestFunctionOn U χ → ContDiff ℝ ∞ χ → CauchySeq fun l => ∫ z, χ z ∂m l) → ∃ m', IsCarriedByAndFiniteOnCompacts U m' ∧ TendstoVaguelyOn U atTop m m') ∧
    ∀ m', IsCarriedByAndFiniteOnCompacts U m' → TendstoVaguelyOn U atTop m m' → (∀ O ⊆ U, IsOpen O → m' O ≤ liminf (m · O) atTop) ∧ ∀ K ⊆ U, IsCompact K → limsup (m · K) atTop ≤ m' K
def MeasureStatement : Prop := ForAllAdmissibleData4 fun κ _ _ => ∀ (U : Set (κ → ℂ)) u, withinBounds U u → IsMongeAmpereLimit U u (mixedMongeAmpereMeasure U u) ∧ (∀ m, IsMongeAmpereLimit U u m → m = mixedMongeAmpereMeasure U u) ∧
  (∀ V u', IsOpen V → V ⊆ U → (∀ i, IsPluriharmonicOn V (u' i - u i)) → withinBounds V u' ∧ mixedMongeAmpereMeasure V u' = (mixedMongeAmpereMeasure U u).restrict V) ∧
  (∀ σ : Equiv.Perm κ, mixedMongeAmpereMeasure U (u ∘ σ) = mixedMongeAmpereMeasure U u) ∧ ((∀ i, IsSmoothPlurisubharmonicOn U (u i)) → mixedMongeAmpereMeasure U u = (volume.restrict U).withDensity fun z => .ofReal (mixedMongeAmpereDensity u z)) ∧
  ∀ i v (c c' : ℝ≥0), IsPlurisubharmonicOn U v → mixedMongeAmpereMeasure U (update u i ((c : ℝ) • u i + (c' : ℝ) • v)) = c • mixedMongeAmpereMeasure U u + c' • mixedMongeAmpereMeasure U (update u i v)
def MongeAmpereContinuityAndMass : Prop := ForAllAdmissibleData4 fun κ _ _ => (∀ (U : ℕ → Set (κ → ℂ)) (u : ℕ → κ → (κ → ℂ) → ℝ) U' u', (∀ l, withinBounds (U l) (u l)) → withinBounds U' u' → (∀ K ⊆ U', IsCompact K → (∀ᶠ l in atTop, K ⊆ U l) ∧
    ∀ i, TendstoUniformlyOn (u · i) (u' i) atTop K) → TendstoVaguelyOn U' atTop (fun l => mixedMongeAmpereMeasure (U l) (u l)) (mixedMongeAmpereMeasure U' u')) ∧
  ∀ U K : Set (κ → ℂ), IsOpen U → IsCompact K → K ⊆ U → ∃ C : ℝ, ∀ u (M : κ → ℝ), withinBounds U u → (∀ i, ∀ z ∈ U, |u i z| ≤ M i) → (mixedMongeAmpereMeasure U u).real K ≤ C * ∏ i, M i
def MongeAmpereChangeOfVariablesAndVanishing : Prop := ForAllAdmissibleData4 fun κ _ _ => ForAllAdmissibleData4 fun ι _ _ => ∀ (D : Set (κ → ℂ)) (U : Set (ι → ℂ)) γ, IsOpen U → IsHolomorphicMapInto D γ U →
  (∀ (e : κ ≃ ι) u, withinBounds U u → InjOn γ D → (∀ z ∈ D, Injective (fderiv ℂ γ z)) → ∀ A ⊆ D, MeasurableSet A → mixedMongeAmpereMeasure D (fun i => u (e i) ∘ γ) A = mixedMongeAmpereMeasure U u (γ '' A)) ∧
  ∀ (s : Finset κ) u, withinBounds D u → (∀ z ∈ D, growthRate γ z < s.card) → (∀ i ∈ s, ∃ v, IsPlurisubharmonicOn U v ∧ u i = v ∘ γ) → mixedMongeAmpereMeasure D u = 0
def MongeAmpereNullAnalyticZeroSets : Prop := ForAllAdmissibleData4 fun κ _ _ => ∀ (U : Set (κ → ℂ)) u (p : (κ → ℂ) → ℂ), withinBounds U u → AnalyticOnNhd ℂ p U → (∀ z ∈ U, ∃ᶠ y in 𝓝 z, p y ≠ 0) →
  mixedMongeAmpereMeasure U u {z | p z = 0} = 0
def MixedDeterminantBlockProduct : Prop := ForAllAdmissibleData4 fun κ _ _ => ForAllAdmissibleData4 fun ι _ _ => ∀ (H : κ → Matrix κ κ ℂ) (G : ι → Matrix (κ ⊕ ι) (κ ⊕ ι) ℂ), (∀ a, (H a).IsHermitian) →
  scaledMixedDiscriminant (Sum.elim (fun a => Matrix.fromBlocks (H a) 0 0 0) G) = scaledMixedDiscriminant H * scaledMixedDiscriminant fun i => (G i).toBlocks₂₂
def MixedMongeAmpereFiberIntegration : Prop := ForAllAdmissibleData4 fun κ _ _ => ForAllAdmissibleData4 fun ι _ _ => ∀ (U : Set (κ → ℂ)) (D : Set (κ ⊕ ι → ℂ)) v (u : ι → (κ ⊕ ι → ℂ) → ℝ), withinBounds U v → IsOpen D →
  MapsTo (· ∘ Sum.inl) D U → (∀ i, IsPlurisubharmonicOn D (u i)) → ∀ g : (κ ⊕ ι → ℂ) → ℝ≥0∞, Measurable g →
    ∫⁻ z, g z ∂mixedMongeAmpereMeasure D (Sum.elim (fun a z => v a (z ∘ Sum.inl)) u) =
      ∫⁻ y, ∫⁻ x, g (Sum.elim y x) ∂mixedMongeAmpereMeasure {x | Sum.elim y x ∈ D} (fun i x => u i (Sum.elim y x)) ∂mixedMongeAmpereMeasure U v
def StandardMongeAmpereDensityAndMoments : Prop := ForAllAdmissibleData4 fun κ _ _ => (∃ c > (0 : ℝ), ∀ z : κ → ℂ, mixedMongeAmpereDensity (fun _ => logOneAddNormSqHalf) z = c / (1 + euclideanNormSq z) ^ (Fintype.card κ + 1) ∧
    mixedMongeAmpereDensity (fun i z => ‖z i‖ ^ 2) z = (2 / Real.pi) ^ Fintype.card κ) ∧
  IsProbabilityMeasure (mixedMongeAmpereMeasure (univ : Set (κ → ℂ)) fun _ => logOneAddNormSqHalf) ∧ ∫⁻ z, .ofReal (∑ i, |Real.log ‖z i‖|) ∂mixedMongeAmpereMeasure (univ : Set (κ → ℂ)) (fun _ => logOneAddNormSqHalf) ≠ ⊤
def MixedMeasureProportionality : Prop := ForAllAdmissibleData4 fun κ _ _ => ForAllAdmissibleData4 fun ι _ _ => ∀ c : (ι → ℕ) → ℝ≥0, ∀ φ : κ → ι, ∃ c' : ℝ≥0, ∀ (U : Set (κ → ℂ)) (v : ι → (κ → ℂ) → ℝ) (m : Measure (κ → ℂ)),
  IsOpen U → (∀ j, IsPlurisubharmonicOn U (v j)) → (∀ s : ι → ℕ, mixedMongeAmpereMeasure U (fun _ => ∑ j, ((s j + 1 : ℕ) : ℝ) • v j) = c s • m) → mixedMongeAmpereMeasure U (v ∘ φ) = c' • m

end Bound2.K
