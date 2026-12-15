/- Reading edition
Defines local sections, fiber integration, complex differential operators, and the
geometric, measure theoretic, and calculus properties required of measured covers.
-/

import P.GeometricBounds.W.WeightedComplexAnalysisInputs

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

namespace ArithmeticCore.MilnorWood2.TensorValuationExtension
open Hyperbolic2 (ComplexVec normSq2 leviForm2 exists_conjugating wirtingerDbar restrictToVar isTestFunctionOn isPseudoconvexDomain)

structure MeasuredChart (Y : Type) [MeasurableSpace Y] (n : ℕ) where
  p : Y → ComplexVec n
  sec : Y → ComplexVec n → Y
  base : Set (ComplexVec n)
  μ : Measure Y

def wt {Y : Type} (f : Y → ℂ) (φ : Y → ℝ) (x : Y) : ℝ≥0∞ := ENNReal.ofReal (‖f x‖ ^ 2 * Real.exp (-φ x))

namespace MeasuredChart
variable {Y : Type} [MeasurableSpace Y] {n : ℕ} (C : MeasuredChart Y n) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def domain4 : Set Y := C.p ⁻¹' C.base

def restrict2 (B : Set (ComplexVec n)) : MeasuredChart Y n := ⟨C.p, C.sec, B, C.μ.restrict (C.p ⁻¹' B)⟩

def IsSmooth2 (f : Y → E) : Prop := ∀ x ∈ C.domain4, ContDiffAt ℝ ∞ (f ∘ C.sec x) (C.p x)

def IsRegularAlong (f : Y → ℂ) : Prop := ∀ x ∈ C.domain4, DifferentiableAt ℂ (f ∘ C.sec x) (C.p x)

def level2 (φ : Y → ℝ) (x : Y) (v : ComplexVec n) : ℝ := leviForm2 (φ ∘ C.sec x) (C.p x) v

def dbar2 (u : Y → ℂ) (x : Y) : ComplexVec n := dbar (u ∘ C.sec x) (C.p x)

def complexDivergence (a : Y → ComplexVec n) (x : Y) : ℂ := complexDivergence2 (a ∘ C.sec x) (C.p x)

def IsSmoothPlurisubharmonic (φ : Y → ℝ) : Prop := C.IsSmooth2 φ ∧ ∀ x ∈ C.domain4, ∀ v, 0 ≤ C.level2 φ x v

def IsAdmissibleZeta (v : Y → ComplexVec n) : Prop := ∀ x ∈ C.domain4, ∃ g : ComplexVec n → ℂ,
  ∀ᶠ ξ in 𝓝 (C.p x), ContDiffAt ℝ ∞ g ξ ∧ dbar g ξ = v (C.sec x ξ)

def IsDbarSolution (u : Y → ℂ) (v : Y → ComplexVec n) : Prop := C.IsSmooth2 u ∧ ∀ x ∈ C.domain4, C.dbar2 u x = v x

def HasBaseSupportIn (K : Set (ComplexVec n)) (f : Y → E) : Prop := IsCompact K ∧ K ⊆ C.base ∧ ∀ x ∈ C.domain4, C.p x ∉ K → f x = 0

def lift (O : Set (ComplexVec n)) (σ : ComplexVec n → Y) (θ : ComplexVec n → E) : Y → E := (σ '' O).indicator (θ ∘ C.p)

def α (x : Y) : ℝ := Real.log (1 + normSq2 (C.p x))

def sliceMass (C : MeasuredChart Y (n + 1)) (a : ComplexVec (n + 1)) (g : Y → ℝ≥0∞) : ℝ≥0∞ := ∫⁻ η, ∑' x : C.p ⁻¹' {affineGraph a η}, g x

variable [TopologicalSpace Y]

def IsLocalSection (O : Set (ComplexVec n)) (σ : ComplexVec n → Y) : Prop :=
  IsOpen O ∧ O ⊆ C.base ∧ ContinuousOn σ O ∧ ∀ ξ ∈ O, C.p (σ ξ) = ξ

def IsFiberTrivialization (O : Set (ComplexVec n)) {d : ℕ} (σ : Fin d → ComplexVec n → Y) : Prop :=
  (∀ i, C.IsLocalSection O (σ i)) ∧ ∀ ξ ∈ O, BijOn (fun i => σ i ξ) univ (C.p ⁻¹' {ξ})

structure Good : Prop where
  t2 : T2Space Y
  second : SecondCountableTopology Y
  borel : BorelSpace Y
  isOpen : IsOpen C.base
  cont : Continuous C.p
  sec : ∀ x ∈ C.domain4, (∃ O, C.IsLocalSection O (C.sec x) ∧ C.p x ∈ O) ∧ ∀ᶠ y in 𝓝 x, C.sec x (C.p y) = y
  split : ∀ O, IsOpen O → Convex ℝ O → O ⊆ C.base → ∃ (d : ℕ) (σ : Fin d → ComplexVec n → Y), C.IsFiberTrivialization O σ
  mass : ∀ g : Y → ℝ≥0∞, Measurable g → ∫⁻ x, g x ∂C.μ = ∫⁻ ξ in C.base, ∑' x : C.p ⁻¹' {ξ}, g x

def Closed2 (v : Y → ComplexVec n) : Prop := ∀ O σ, C.IsLocalSection O σ → HasWeakDbarForm O (v ∘ σ) 0

def HasWeakComplexDivergence (a : Y → ComplexVec n) (b : Y → ℂ) : Prop := ∀ O σ, C.IsLocalSection O σ → HasWeakComplexDivergence2 O (a ∘ σ) (b ∘ σ)

def HolomorphicOnSlice (C : MeasuredChart Y (n + 1)) (a : ComplexVec (n + 1)) (f : Y → ℂ) : Prop :=
  ∀ O σ, C.IsLocalSection O σ → DifferentiableOn ℂ (fun η => f (σ (affineGraph a η))) (affineGraph a ⁻¹' O)

structure ChartProperties : Prop where
  restrict : ∀ B, IsOpen B → B ⊆ C.base → (C.restrict2 B).Good
  secAtPoint : ∀ x ∈ C.domain4, C.sec x (C.p x) = x
  secLocal : ∀ x ∈ C.domain4, ∀ᶠ ξ in 𝓝 (C.p x), C.sec x ξ ∈ C.domain4 ∧ C.p (C.sec x ξ) = ξ ∧ C.sec (C.sec x ξ) =ᶠ[𝓝 ξ] C.sec x
  hAddition3 : ∀ O σ, C.IsLocalSection O σ → IsOpen (σ '' O) ∧ ∀ ξ ∈ O, C.sec (σ ξ) =ᶠ[𝓝 ξ] σ
  unique : ∀ O σ σ', C.IsLocalSection O σ → C.IsLocalSection O σ' → IsPreconnected O → (∃ ξ ∈ O, σ ξ = σ' ξ) → EqOn σ σ' O
  proper : ∀ K, IsCompact K → K ⊆ C.base → IsCompact (C.p ⁻¹' K)
  smooth : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (f : Y → E), C.IsSmooth2 f →
    ContinuousOn f C.domain4 ∧ ∀ O σ, C.IsLocalSection O σ → ContDiffOn ℝ ∞ (f ∘ σ) O
  pull : ∀ (E : Type) (f : ComplexVec n → E), ∀ x ∈ C.domain4, (fun y => f (C.p y)) ∘ C.sec x =ᶠ[𝓝 (C.p x)] f
  holomorphic_criterion : ∀ f, C.IsRegularAlong f → C.IsSmooth2 f ∧ (∀ x ∈ C.domain4, AnalyticAt ℂ (f ∘ C.sec x) (C.p x)) ∧
    ∀ O σ, C.IsLocalSection O σ → DifferentiableOn ℂ (f ∘ σ) O
  lift : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (O : Set (ComplexVec n)) (σ : ComplexVec n → Y) (θ : ComplexVec n → E),
    C.IsLocalSection O σ → ContDiff ℝ ∞ θ → HasCompactSupport θ → tsupport θ ⊆ O →
      C.IsSmooth2 (C.lift O σ θ) ∧ C.HasBaseSupportIn (tsupport θ) (C.lift O σ θ) ∧ ∀ x ∈ C.domain4,
        (x ∈ σ '' O → C.lift O σ θ ∘ C.sec x =ᶠ[𝓝 (C.p x)] θ) ∧ (x ∉ σ '' O → C.lift O σ θ ∘ C.sec x =ᶠ[𝓝 (C.p x)] 0)

structure CoverMeasureFacts : Prop where
  aeMemDomain : ∀ᵐ x ∂C.μ, x ∈ C.domain4
  finite : ∀ K, IsCompact K → K ⊆ C.base → C.μ (C.p ⁻¹' K) < ⊤
  fibre : ∀ g : Y → ℝ≥0∞, ContinuousOn g C.domain4 → ∫⁻ x, g x ∂C.μ = ∫⁻ ξ in C.base, ∑' x : C.p ⁻¹' {ξ}, g x
  split : ∀ O d (σ : Fin d → ComplexVec n → Y), IsOpen O → C.IsFiberTrivialization O σ →
    C.μ.restrict (C.p ⁻¹' O) = ∑ i, C.μ.restrict (σ i '' O)
  ae_and_lintegral_on_section_image : ∀ O σ, C.IsLocalSection O σ → (∀ P : Y → Prop, (∀ᵐ x ∂C.μ.restrict (σ '' O), P x) ↔
    ∀ᵐ ξ ∂volume.restrict O, P (σ ξ)) ∧ ∀ g : Y → ℝ≥0∞, ∫⁻ x in σ '' O, g x ∂C.μ = ∫⁻ ξ in O, g (σ ξ)
  hAddition3 : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (O : Set (ComplexVec n)) (σ : ComplexVec n → Y) (g : Y → E),
    C.IsLocalSection O σ → ∫ x in σ '' O, g x ∂C.μ = ∫ ξ in O, g (σ ξ) ∧
      ∀ q, MemLp g q (C.μ.restrict (σ '' O)) ↔ MemLp (g ∘ σ) q (volume.restrict O)
  cont : ∀ (E : Type) [NormedAddCommGroup E] (g : Y → E), ContinuousOn g C.domain4 → AEStronglyMeasurable g C.μ ∧
    (∀ K q, C.HasBaseSupportIn K g → MemLp g q C.μ) ∧ ∀ W, IsOpen W → IsCompact (closure W) → closure W ⊆ C.base →
      (∃ b, ∀ x ∈ C.p ⁻¹' W, ‖g x‖ ≤ b) ∧ ∀ q, MemLp g q (C.restrict2 W).μ

structure Approximation3 : Prop where
  exact : ∀ v, C.IsAdmissibleZeta v → C.IsSmooth2 v ∧ C.Closed2 v
  dbar2 : ∀ u, C.IsSmooth2 u → C.IsAdmissibleZeta (C.dbar2 u) ∧ ∀ K, C.HasBaseSupportIn K u → C.HasBaseSupportIn K (C.dbar2 u)
  complexDivergence : ∀ a, C.IsSmooth2 a → C.IsSmooth2 (C.complexDivergence a) ∧ C.HasWeakComplexDivergence a (C.complexDivergence a) ∧ ∀ K, C.HasBaseSupportIn K a → C.HasBaseSupportIn K (C.complexDivergence a)
  linear : ∀ (a a' : Y → ComplexVec n) (c : ℂ), C.IsSmooth2 a → C.IsSmooth2 a' → C.IsSmooth2 (a + a') ∧ C.IsSmooth2 (c • a) ∧
    ∀ x ∈ C.domain4, C.complexDivergence (a + a') x = C.complexDivergence a x + C.complexDivergence a' x ∧ C.complexDivergence (c • a) x = c * C.complexDivergence a x
  level2 : ∀ (φ : Y → ℝ) (κ : ComplexVec n → ℝ), C.IsSmooth2 φ → ContDiffOn ℝ ∞ κ C.base → C.IsSmooth2 (fun x => φ x + κ (C.p x)) ∧
    ∀ x ∈ C.domain4, ∀ v, C.level2 (fun x => φ x + κ (C.p x)) x v = C.level2 φ x v + leviForm2 κ (C.p x) v

end MeasuredChart

def ForAllAdmissibleCharts (P : ∀ {Y : Type} [MeasurableSpace Y] {n : ℕ}, MeasuredChart Y n → [TopologicalSpace Y] → Prop) : Prop :=
  ∀ (n : ℕ) (Y : Type) [MeasurableSpace Y] [TopologicalSpace Y] (C : MeasuredChart Y n), C.Good → P C

def UniversalCoverGermFacts : Prop := ForAllAdmissibleCharts MeasuredChart.ChartProperties

def UniversalCoverMeasureFacts : Prop := ForAllAdmissibleCharts MeasuredChart.CoverMeasureFacts

def ChartPrimality : Prop := ForAllAdmissibleCharts MeasuredChart.Approximation3

end ArithmeticCore.MilnorWood2.TensorValuationExtension
