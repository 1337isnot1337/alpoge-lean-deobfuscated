/- Reading edition
Formulates weighted ∂̄ estimates, weak and smooth solvability, holomorphic extension from
affine slices, and compactness principles for passing to global limits.
-/

import P.GeometricBounds.M.MeasuredCoverComplexAnalysis

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

namespace ArithmeticCore.MilnorWood2.TensorValuationExtension
open Hyperbolic2 (ComplexVec normSq2 leviForm2 exists_conjugating wirtingerDbar restrictToVar isTestFunctionOn isPseudoconvexDomain)

def CoverTwistedEstimate : Prop := ∀ (n : ℕ) (Y : Type) [MeasurableSpace Y] [TopologicalSpace Y] (C : MeasuredChart Y n) (φ : Y → ℝ)
  (τ : ComplexVec n → ℝ) (α : Y → ComplexVec n) (b : Y → ℂ), C.Good → C.IsSmooth2 φ → IsNonnegativeTestFunction C.base τ → MemLp α 2 C.μ →
  MemLp b 2 C.μ → C.Closed2 α → C.HasWeakComplexDivergence (fun x => Real.exp (-φ x) • α x) b →
    Integrable (fun x => twistedLeviForm τ (φ ∘ C.sec x) (C.p x) (α x) (b x)) C.μ ∧
      ∫ x, twistedLeviForm τ (φ ∘ C.sec x) (C.p x) (α x) (b x) ∂C.μ ≤ 0

def WeightedProjectionEstimate : Prop := ∀ (n : ℕ) (Y : Type) [MeasurableSpace Y] [TopologicalSpace Y] (C : MeasuredChart Y n) (ψ : Y → ℝ) (c : ℝ)
  (a v : Y → ComplexVec n) (b : Y → ℂ), C.Good → ContinuousOn ψ C.domain4 → (∀ x ∈ C.domain4, |ψ x| ≤ c) → MemLp a 2 C.μ →
  C.HasWeakComplexDivergence a b → MemLp v 2 C.μ → C.Closed2 v → ∃ α : Y → ComplexVec n, MemLp α 2 C.μ ∧ C.Closed2 α ∧
    C.HasWeakComplexDivergence (fun x => Real.exp (-ψ x) • α x) b ∧
    ∫ x, normSq2 (α x) * Real.exp (-ψ x) ∂C.μ ≤ ∫ x, normSq2 (a x) * Real.exp (ψ x) ∂C.μ ∧
    ∫ x, pair2 (v x) (a x) ∂C.μ = ∫ x, pair2 (v x) (Real.exp (-ψ x) • α x) ∂C.μ

def PointwiseWeightedPairingEstimate : Prop := ∀ (n : ℕ) (τ ψ : ComplexVec n → ℝ) (y v a : ComplexVec n) (b : ℂ) (F A L f t ε : ℝ), 0 < t → 0 < ε →
  0 ≤ F → 0 ≤ τ y → L ≤ leviForm2 ψ y a → f ≤ ψ y →
  (0 < A → 0 ≤ τ y * L - leviForm2 τ y a - ‖realWirtingerDeriv τ y a‖ ^ 2 / A →
    ‖pair2 v a‖ ^ 2 ≤ F * (τ y * L - leviForm2 τ y a - ‖realWirtingerDeriv τ y a‖ ^ 2 / A) →
      2 * ‖pair2 v (Real.exp (-ψ y) • a)‖ ≤
        t * (F * Real.exp (-f)) + t⁻¹ * (twistedLeviForm τ ψ y a b + ‖b‖ ^ 2 * ((τ y + A) * Real.exp (ψ y)))) ∧
  (leviForm2 τ y a ≤ τ y * L + ε ^ 2 * normSq2 a → Real.exp (-ψ y) ≤ ε ^ 2 * Real.exp (-f) →
    2 * ‖pair2 v (Real.exp (-ψ y) • a)‖ ≤ t⁻¹ * twistedLeviForm τ ψ y a 0 + (t⁻¹ * ε ^ 2 + ε) * (normSq2 a * Real.exp (-ψ y)) +
      ε * (normSq2 v * Real.exp (-f)))

def WeightedDivergenceDualEstimate : Prop := ∀ (n : ℕ) (Y : Type) [MeasurableSpace Y] [TopologicalSpace Y] (C : MeasuredChart Y n) (φ F : Y → ℝ)
  (τ A : ComplexVec n → ℝ) (v : Y → ComplexVec n), C.Good → isPseudoconvexDomain C.base → C.IsSmoothPlurisubharmonic φ → ContDiffOn ℝ ∞ τ C.base →
  ContinuousOn A C.base → (∀ y ∈ C.base, 0 < τ y ∧ 0 < A y) → C.IsAdmissibleZeta v →
  Integrable (fun x => F x * Real.exp (-φ x)) C.μ → (∀ x ∈ C.domain4, 0 ≤ F x ∧ ∀ a,
    0 ≤ τ (C.p x) * C.level2 φ x a - leviForm2 τ (C.p x) a - ‖realWirtingerDeriv τ (C.p x) a‖ ^ 2 / A (C.p x) ∧ ‖pair2 (v x) a‖ ^ 2 ≤
      F x * (τ (C.p x) * C.level2 φ x a - leviForm2 τ (C.p x) a - ‖realWirtingerDeriv τ (C.p x) a‖ ^ 2 / A (C.p x))) →
  ∀ a K, C.IsSmooth2 a → C.HasBaseSupportIn K a → ‖∫ x, pair2 (v x) (a x) ∂C.μ‖ ^ 2 ≤ (∫ x, F x * Real.exp (-φ x) ∂C.μ) *
    ∫ x, ‖C.complexDivergence a x‖ ^ 2 * ((τ (C.p x) + A (C.p x)) * Real.exp (φ x)) ∂C.μ

def WeakDbarSolutionOfDualEstimate : Prop := ∀ (n : ℕ) (Y : Type) [MeasurableSpace Y] [TopologicalSpace Y] (C : MeasuredChart Y n) (w : Y → ℝ)
  (v : Y → ComplexVec n) (M : ℝ), C.Good → ContinuousOn w C.domain4 → (∀ x ∈ C.domain4, 0 < w x) → C.IsSmooth2 v → 0 ≤ M →
  (∀ a K, C.IsSmooth2 a → C.HasBaseSupportIn K a → ‖∫ x, pair2 (v x) (a x) ∂C.μ‖ ^ 2 ≤ M * ∫ x, ‖C.complexDivergence a x‖ ^ 2 * w x ∂C.μ) →
    ∃ u : Y → ℂ, ∫⁻ x, ENNReal.ofReal (‖u x‖ ^ 2 / w x) ∂C.μ ≤ ENNReal.ofReal M ∧
      ∀ O σ, C.IsLocalSection O σ → HasWeakDbar O (u ∘ σ) (v ∘ σ)

def Regular2 : Prop := ∀ (n : ℕ) (Y : Type) [MeasurableSpace Y] [TopologicalSpace Y] (C : MeasuredChart Y n) (u : Y → ℂ)
  (v : Y → ComplexVec n), C.Good → C.IsAdmissibleZeta v → (∀ O σ, C.IsLocalSection O σ → HasWeakDbar O (u ∘ σ) (v ∘ σ)) →
    ∃ u', C.IsDbarSolution u' v ∧ u' =ᵐ[C.μ] u

def WeightedDbarSolvability : Prop := ∀ (n : ℕ) (Y : Type) [MeasurableSpace Y] [TopologicalSpace Y] (C : MeasuredChart Y n) (φ F : Y → ℝ)
  (s : ComplexVec n → ℝ) (v : Y → ComplexVec n), C.Good → isPseudoconvexDomain C.base → C.IsSmoothPlurisubharmonic φ → ContDiffOn ℝ ∞ s C.base →
  (∀ y ∈ C.base, s y ≤ 0) → C.IsAdmissibleZeta v → Integrable (fun x => F x * Real.exp (-φ x)) C.μ →
  (∀ x ∈ C.domain4, 0 ≤ F x ∧ ∀ a, 0 ≤ C.level2 φ x a + leviForm2 s (C.p x) a ∧
    ‖pair2 (v x) a‖ ^ 2 ≤ F x * (C.level2 φ x a + leviForm2 s (C.p x) a)) → ∃ u, C.IsDbarSolution u v ∧
      ∫⁻ x, wt u (fun x => φ x - s (C.p x)) x ∂C.μ ≤ ENNReal.ofReal (8 * ∫ x, F x * Real.exp (-φ x) ∂C.μ)

def SliceNeighborhoodExtension : Prop := ∀ (n : ℕ) (Y : Type) [MeasurableSpace Y] [TopologicalSpace Y] (C : MeasuredChart Y (n + 1))
  (a : ComplexVec (n + 1)) (φ : Y → ℝ) (f : Y → ℂ), C.Good → ContinuousOn φ C.domain4 → C.HolomorphicOnSlice a f →
  ∃ (N : Set (ComplexVec (n + 1))) (g : Y → ℂ), IsOpen N ∧ N ⊆ C.base ∧ (∀ z ∈ C.base, affineGraphEquation a z = 0 → z ∈ N) ∧
    (C.restrict2 N).IsRegularAlong g ∧ (∀ x ∈ C.domain4, affineGraphEquation a (C.p x) = 0 → g x = f x) ∧ ∀ z ∈ N,
      ∑' x : C.p ⁻¹' {z}, wt g φ x ≤ 3 * ∑' x : C.p ⁻¹' {affineGraph a (Fin.tail z)}, wt f φ x

def HolomorphicCutoffEstimate : Prop := ∃ c : ℝ, ∀ (n : ℕ) (Y : Type) [MeasurableSpace Y] [TopologicalSpace Y] (C : MeasuredChart Y (n + 1))
  (a : ComplexVec (n + 1)) (g : Y → ℂ) (ε : ℝ), C.Good → 0 < ε → (C.restrict2 (C.base ∩ {z | ‖affineGraphEquation a z‖ < ε})).IsRegularAlong g →
  ∃ (G : Y → ℂ) (v : Y → ComplexVec (n + 1)), C.IsAdmissibleZeta v ∧ (∀ u, C.IsDbarSolution u v → C.IsRegularAlong fun x => G x - affineGraphEquation a (C.p x) * u x) ∧
    ∀ x ∈ C.domain4, ‖G x‖ ≤ ‖g x‖ ∧ (affineGraphEquation a (C.p x) = 0 → G x = g x) ∧ (ε ≤ ‖affineGraphEquation a (C.p x)‖ → G x = 0 ∧ v x = 0) ∧
      ∀ w, ‖pair2 (v x) w‖ ^ 2 ≤
        c / ε ^ 2 * ‖g x‖ ^ 2 * leviForm2 (fun z => Real.log (ε ^ 2 + ‖affineGraphEquation a z‖ ^ 2)) (C.p x) w

def TubeToGlobalExtension : Prop := ∃ c : ℝ≥0, ∀ (n : ℕ) (Y : Type) [MeasurableSpace Y] [TopologicalSpace Y]
  (C : MeasuredChart Y (n + 1)) (a : ComplexVec (n + 1)) (φ : Y → ℝ) (g : Y → ℂ) (ε : ℝ) (M : ℝ≥0), C.Good → isPseudoconvexDomain C.base →
  C.IsSmoothPlurisubharmonic φ → 0 < ε → ε ≤ 1 → (C.restrict2 (C.base ∩ {z | ‖affineGraphEquation a z‖ < ε})).IsRegularAlong g →
  ∫⁻ x in C.p ⁻¹' (C.base ∩ {z | ‖affineGraphEquation a z‖ < ε}), wt g (φ + C.α) x ∂C.μ ≤ ENNReal.ofReal (ε ^ 2) * M →
    ∃ F, C.IsRegularAlong F ∧ (∀ x ∈ C.domain4, affineGraphEquation a (C.p x) = 0 → F x = g x) ∧
      ∫⁻ x, wt F (φ + 2 • C.α) x ∂C.μ ≤ c * ENNReal.ofReal (1 + normSq2 a) * M

def RelativelyCompactSliceExtension : Prop := ∃ c : ℝ≥0, ∀ (n : ℕ) (Y : Type) [MeasurableSpace Y] [TopologicalSpace Y]
  (C : MeasuredChart Y (n + 1)) (a : ComplexVec (n + 1)) (B : Set (ComplexVec (n + 1))) (φ : Y → ℝ) (f : Y → ℂ) (M : ℝ≥0), C.Good →
  isPseudoconvexDomain B → IsCompact (closure B) → closure B ⊆ C.base → C.IsSmoothPlurisubharmonic φ → C.HolomorphicOnSlice a f →
  C.sliceMass a (wt f (φ + C.α)) ≤ M → ∃ F, (C.restrict2 B).IsRegularAlong F ∧ (∀ x, C.p x ∈ B → affineGraphEquation a (C.p x) = 0 → F x = f x) ∧
    ∫⁻ x in C.p ⁻¹' B, wt F (φ + 2 • C.α) x ∂C.μ ≤ c * ENNReal.ofReal (1 + normSq2 a) * M

def LocallyBoundedHolomorphicSubsequence : Prop := ∀ (n : ℕ) (Y : Type) [MeasurableSpace Y] [TopologicalSpace Y] (C : MeasuredChart Y n) (F : ℕ → Y → ℂ),
  C.Good → (∀ x ∈ C.domain4, ∃ s > 0, ∃ b, ∀ᶠ k in atTop, DifferentiableOn ℂ (F k ∘ C.sec x) (ball (C.p x) s) ∧
    ∀ z ∈ ball (C.p x) s, ‖F k (C.sec x z)‖ ≤ b) →
  ∃ (G : Y → ℂ) (ν : ℕ → ℕ), StrictMono ν ∧ C.IsRegularAlong G ∧ ∀ x ∈ C.domain4, Tendsto (fun k => F (ν k) x) atTop (𝓝 (G x))

def WeightedHolomorphicSubsequence : Prop := ∀ (n : ℕ) (Y : Type) [MeasurableSpace Y] [TopologicalSpace Y] (C : MeasuredChart Y n)
  (B : ℕ → Set (ComplexVec n)) (φ : ℕ → Y → ℝ) (F : ℕ → Y → ℂ) (M : ℝ≥0∞), C.Good → Monotone B → (∀ k, IsOpen (B k)) →
  ⋃ k, B k = C.base → (∀ k, ContinuousOn (φ k) C.domain4) → Antitone φ → M < ⊤ →
  (∀ k, (C.restrict2 (B k)).IsRegularAlong (F k) ∧ ∫⁻ x in C.p ⁻¹' B k, wt (F k) (φ k) x ∂C.μ ≤ M) →
  ∃ (G : Y → ℂ) (ν : ℕ → ℕ), StrictMono ν ∧ C.IsRegularAlong G ∧ (∀ x ∈ C.domain4, Tendsto (fun k => F (ν k) x) atTop (𝓝 (G x))) ∧
    ∫⁻ x, ⨆ k, wt G (φ k) x ∂C.μ ≤ M

def PolynomialComplementSliceExtension : Prop := ∃ c : ℝ≥0, ∀ (n : ℕ) (Y : Type) [MeasurableSpace Y] [TopologicalSpace Y]
  (C : MeasuredChart Y (n + 1)) (a : ComplexVec (n + 1)) (Δ : MvPolynomial (Fin (n + 1)) ℂ) (φ : ℕ → Y → ℝ) (f : Y → ℂ) (M : ℝ≥0),
  C.Good → C.base = {ξ | MvPolynomial.eval ξ Δ ≠ 0} → (∀ k, C.IsSmoothPlurisubharmonic (φ k)) → Antitone φ → C.HolomorphicOnSlice a f →
  (∀ k, C.sliceMass a (wt f (φ k + C.α)) ≤ M) → ∃ F, C.IsRegularAlong F ∧ (∀ x ∈ C.domain4, affineGraphEquation a (C.p x) = 0 → F x = f x) ∧
    ∫⁻ x, ⨆ k, wt F (φ k + 2 • C.α) x ∂C.μ ≤ c * ENNReal.ofReal (1 + normSq2 a) * M

def SchemeSetting2 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : BranchedDomain X n) [MeasurableSpace U.Ω] [BorelSpace U.Ω],
  U.IsFiniteCover → ∃ C : MeasuredChart U.Ω n, C.Good ∧ (∀ x, C.p x = U.p x) ∧ C.base = {ξ | MvPolynomial.eval ξ U.Δ ≠ 0} ∧
    (∀ f : X → ℂ, U.IsRegularAlong f ↔ C.IsRegularAlong fun x => f x) ∧
    ∀ g : X → ℝ≥0∞, (Measurable fun x : U.Ω => g x) → U.mass2 g = ∫⁻ x, g x ∂C.μ

def SliceHolomorphyAndMassTransfer : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : BranchedDomain X (n + 1)) [MeasurableSpace U.Ω]
  (C : MeasuredChart U.Ω (n + 1)) (a : ComplexVec (n + 1)), (∀ x, C.p x = U.p x) →
    (∀ f : X → ℂ, (U.slice a).IsRegularAlong f → C.HolomorphicOnSlice a fun x => f x) ∧
    ∀ (g : U.Ω → ℝ≥0∞) (g' : X → ℝ≥0∞), (∀ x : U.Ω, g x ≤ g' x) → C.sliceMass a g ≤ (U.slice a).mass2 g'

end ArithmeticCore.MilnorWood2.TensorValuationExtension
