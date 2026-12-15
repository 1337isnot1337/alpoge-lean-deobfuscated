/- Reading edition
Defines normalized holomorphic weights and formulates differential, boundary integral, and
compactness estimates used to control total periods on the punctured complex plane.
-/

import P.GeometricBounds.O.OrderedKernelsAndPermutationLifts
import P.Hyperbolicity.P.PlurisubharmonicHormanderFramework

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex

namespace ArithmeticCore.MilnorWood2.Order
open Hyperbolic2 (ComplexVec)

def laplacian (w : ℂ → ℝ) (t : ℂ) : ℝ := fderiv ℝ (fderiv ℝ w) t 1 1 + fderiv ℝ (fderiv ℝ w) t I I

def curl (a : ℂ → ℂ →L[ℝ] ℝ) (t : ℂ) : ℝ := fderiv ℝ a t 1 I - fderiv ℝ a t I 1

variable {ι : Type}

def IsRegularFamily (O : Set ℂ) (f : ι → ℂ → ℂ) : Prop := IsOpen O ∧ (∀ i, DifferentiableOn ℂ (f i) O) ∧
  ∀ t ∈ O, ∃ M : ℝ, ∀ᶠ w in 𝓝 t, ∀ A : Finset ι, ∑ i ∈ A, ‖f i w‖ ^ 2 ≤ M

def sumNormSq (f : ι → ℂ → ℂ) (t : ℂ) : ℝ := ∑' i, ‖f i t‖ ^ 2

def normalizedNormSq (f : ι → ℂ → ℂ) (t : ℂ) (i : ι) : ℝ := ‖f i t‖ ^ 2 / sumNormSq f t

def mean2 (κ : ι → ℝ) (p : ℂ → ι → ℝ) (t : ℂ) : ℝ := ∑' i, κ i * p t i

def probabilityPairingDifferential (o : ι → ι → ℝ) (p : ℂ → ι → ℝ) (t : ℂ) : ℂ →L[ℝ] ℝ := fderiv ℝ (fun w => ∑' i, ∑' j, o i j * p t i * p w j) t

def HolomorphicL2Lift : Prop := ∀ (ι : Type) (O : Set ℂ) (f : ι → ℂ → ℂ), IsRegularFamily O f →
  ∃ Φ : ℂ → lp (fun _ : ι => ℂ) 2, DifferentiableOn ℂ Φ O ∧ ∀ t ∈ O, (∀ i, Φ t i = f i t) ∧ ‖Φ t‖ ^ 2 = sumNormSq f t

def LogNormSqLaplacianIdentity : Prop := ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (Φ : ℂ → H) (t : ℂ),
  AnalyticAt ℂ Φ t → Φ t ≠ 0 → ContDiffAt ℝ 2 (fun w => Real.log (‖Φ w‖ ^ 2)) t ∧
    laplacian (fun w => Real.log (‖Φ w‖ ^ 2)) t * ‖Φ t‖ ^ 2 =
      4 * ‖deriv Φ t - (inner ℂ (Φ t) (deriv Φ t) / (‖Φ t‖ ^ 2 : ℝ)) • Φ t‖ ^ 2

def ProbabilityDerivativeBound : Prop := ∀ (ι : Type) (O : Set ℂ) (f : ι → ℂ → ℂ), IsRegularFamily O f → (∀ t ∈ O, ∃ i, f i t ≠ 0) →
  ContDiffOn ℝ 2 (fun t => Real.log (sumNormSq f t)) O ∧ ∃ P : ℂ → lp (fun _ : ι => ℝ) 1, ContDiffOn ℝ 2 P O ∧ ∀ t ∈ O,
    (∀ i, P t i = normalizedNormSq f t i) ∧ HasSum (normalizedNormSq f t) 1 ∧ ∀ A : Finset ι,
      (∑ i ∈ A, ‖(⟨fderiv ℝ P t 1 i, fderiv ℝ P t I i⟩ : ℂ)‖) ^ 2 ≤ laplacian (fun t => Real.log (sumNormSq f t)) t

def SummableKernelAreaBound : Prop := ∀ (ι : Type) (o : ι → ι → ℝ) (v : ι → ℂ) (M l : ℝ), (∀ i j, |o i j| ≤ M) →
  HasFiniteKernelAreaBound o → (∀ A : Finset ι, (∑ i ∈ A, ‖v i‖) ^ 2 ≤ l) → HasSum v 0 →
    4 * Real.pi * |∑' i, ∑' j, o i j * (v i).re * (v j).im| ≤ l

def ProbabilityFormEstimates : Prop := ∀ (ι : Type) (O : Set ℂ) (f : ι → ℂ → ℂ), IsRegularFamily O f → (∀ t ∈ O, ∃ i, f i t ≠ 0) →
  ContDiffOn ℝ 2 (fun t => Real.log (sumNormSq f t)) O ∧ (∀ t ∈ O, HasSum (normalizedNormSq f t) 1) ∧
  (∀ (κ : ι → ℝ) (M : ℝ), (∀ i, |κ i| ≤ M) → ContDiffOn ℝ 2 (mean2 κ (normalizedNormSq f)) O) ∧
  ∀ o : ι → ι → ℝ, (∀ i j, |o i j| ≤ 1) → ContDiffOn ℝ 1 (probabilityPairingDifferential o (normalizedNormSq f)) O ∧ ∀ t ∈ O,
    ‖probabilityPairingDifferential o (normalizedNormSq f) t‖ ^ 2 ≤ laplacian (fun t => Real.log (sumNormSq f t)) t ∧
    (∀ (κ : ι → ℝ) (M : ℝ), (∀ i, |κ i| ≤ M) →
      probabilityPairingDifferential (fun i j => o i j + κ j - κ i) (normalizedNormSq f) t = probabilityPairingDifferential o (normalizedNormSq f) t + fderiv ℝ (mean2 κ (normalizedNormSq f)) t) ∧
    ((∀ i j, o i j = -o j i) → HasFiniteKernelAreaBound o →
      2 * Real.pi * |curl (probabilityPairingDifferential o (normalizedNormSq f)) t| ≤ laplacian (fun t => Real.log (sumNormSq f t)) t)

def punctureCircle (β : Option ℂ) (r θ : ℝ) : ℂ := β.elim (circleMap 0 r θ)⁻¹ fun b => circleMap b r θ

def punctureCircleIntegral (Φ : ℂ → ℂ → ℝ) (β : Option ℂ) (r : ℝ) : ℝ := ∫ θ in (0 : ℝ)..2 * Real.pi, Φ (punctureCircle β r θ) (deriv (punctureCircle β r) θ)

def PuncturedDiskStokesFormula : Prop := ∀ (S : Finset ℂ) (a : ℂ → ℂ →L[ℝ] ℝ) (r : Option ℂ → ℝ), ContDiffOn ℝ 1 a (↑S)ᶜ → (∀ β, 0 < r β) →
  (∀ b ∈ S, ‖b‖ + r b < (r none)⁻¹ ∧ ∀ b' ∈ S, b' ≠ b → r b + r b' < ‖b' - b‖) →
    IntegrableOn (curl a) (ball 0 (r none)⁻¹ \ ⋃ b ∈ S, ball b (r b)) ∧
    ∫ t in ball 0 (r none)⁻¹ \ ⋃ b ∈ S, ball b (r b), curl a t = -∑ β ∈ S.insertNone, punctureCircleIntegral (fun t => a t) β (r β)

def LogGrowthFluxLowerBound : Prop := ∀ (S : Finset ℂ) (w : ℂ → ℝ) (β : Option ℂ) (α C ε : ℝ), ContDiffOn ℝ 1 w (↑S)ᶜ → 0 < ε →
  (∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ θ, w (punctureCircle β r θ) ≤ 2 * α * Real.log r + C) →
    ∃ᶠ r in 𝓝[>] (0 : ℝ), 4 * Real.pi * α - ε ≤ punctureCircleIntegral (fun t v => fderiv ℝ w t (-I * v)) β r

def HasSubharmonicLogGrowth (S : Finset ℂ) (w : ℂ → ℝ) (δ : ℝ) : Prop := ContDiffOn ℝ 2 w (↑S)ᶜ ∧ (∀ t ∉ S, 0 ≤ laplacian w t) ∧
  ∃ (a : ℂ → ℝ) (C : ℝ), ∀ t ∉ S, w t ≤ ∑ b ∈ S, a b * Real.log (‖t - b‖ ^ 2) + δ * Real.log (1 + ‖t‖ ^ 2) + C

def SubharmonicLaplacianIntegralBound : Prop := ∀ (S : Finset ℂ) (w : ℂ → ℝ) (δ : ℝ), HasSubharmonicLogGrowth S w δ →
  IntegrableOn (laplacian w) (↑S)ᶜ ∧ ∫ t in (↑S)ᶜ, laplacian w t ≤ 4 * Real.pi * δ

def ArbitrarilySmallWeightedCircles : Prop := ∀ (S : Finset ℂ) (m : ℂ → ℝ) (β : Option ℂ) (ε : ℝ), ContinuousOn m (↑S)ᶜ → (∀ t ∉ S, 0 ≤ m t) →
  IntegrableOn m (↑S)ᶜ → 0 < ε → ∃ᶠ r in 𝓝[>] (0 : ℝ), punctureCircleIntegral (fun t v => √(m t) * ‖v‖) β r ≤ ε

def TotalPeriodBoundOfCurlBound : Prop := ∀ (S : Finset ℂ) (w : ℂ → ℝ) (a : ℂ → ℂ →L[ℝ] ℝ) (m : Option ℂ → ℝ) (δ K : ℝ), HasSubharmonicLogGrowth S w δ →
  ContDiffOn ℝ 1 a (↑S)ᶜ → (∀ t ∉ S, 2 * Real.pi * |curl a t| ≤ laplacian w t) → (∀ β ∈ S.insertNone, ∀ᶠ r in 𝓝[>] (0 : ℝ),
    |punctureCircleIntegral (fun t => a t) β r - m β| ≤ K * punctureCircleIntegral (fun t v => √(laplacian w t) * ‖v‖) β r) →
    |∑ β ∈ S.insertNone, m β| ≤ 2 * δ

def VanishingLocusFiberBound : Prop := ∀ (Q : Polynomial ℂ) (N : ℂ → ℝ) (m k : ℕ) (C : ℝ), Q ≠ 0 → ContinuousOn N {t | Q.eval t ≠ 0} →
  (∀ t, Q.eval t ≠ 0 → ‖Q.eval t‖ ^ m * N t ^ 2 ≤ C * (1 + ‖t‖ ^ 2) ^ k ∧
    (∃ h : ℂ → ℂ, AnalyticAt ℂ h t ∧ ‖h t‖ = N t ∧ ∀ᶠ w in 𝓝 t, ‖h w‖ ≤ N w) ∧
    (N t = 0 → ∃ M, ∀ᶠ w in 𝓝 t, N w ≤ M * ‖w - t‖)) →
  (∃ t, Q.eval t ≠ 0 ∧ N t ≠ 0) → {t | Q.eval t ≠ 0 ∧ N t = 0}.Finite

def TwiceDifferentiablePartitionOfUnity : Prop := ∀ (ι : Type) (O : ι → Set ℂ), (∀ i, IsOpen (O i)) → ∃ χ : ι → ℂ → ℝ, ∀ t ∈ ⋃ i, O i,
  (∀ i, ContDiffAt ℝ 2 (χ i) t) ∧ ∃ A : Finset ι, (∀ i ∈ A, t ∈ O i) ∧
    ∀ᶠ w in 𝓝 t, ∑ i ∈ A, χ i w = 1 ∧ ∀ i ∉ A, χ i w = 0

def LocallyBoundedHolomorphicLimit : Prop := ∀ (n : ℕ) (O : Set (ComplexVec n)) (l : Filter ℕ) (f : ℕ → ComplexVec n → ℂ) (g : ComplexVec n → ℂ), l.NeBot →
  IsOpen O → (∀ j, DifferentiableOn ℂ (f j) O) → (∀ y ∈ O, ∃ s > 0, ∃ b, ∀ᶠ j in l, ∀ z ∈ ball y s, ‖f j z‖ ≤ b) →
  (∀ y ∈ O, Tendsto (fun j => f j y) l (𝓝 (g y))) → DifferentiableOn ℂ g O ∧ TendstoLocallyUniformlyOn f g l O

def FiniteDimensionalL2PeakBound : Prop := ∀ (Y : Type) [MeasurableSpace Y] (μ : Measure Y) [IsFiniteMeasure μ] (A : Set Y)
  (V : Submodule ℂ (Y → ℂ)), Module.Finite ℂ V → V ≠ ⊥ → μ Aᶜ = 0 → (∀ f ∈ V, MemLp f 2 μ ∧ (f =ᵐ[μ] 0 → f = 0)) →
    ∃ f ∈ V, ∫⁻ y, ‖f y‖ₑ ^ 2 ∂μ ≤ 1 ∧ ∃ y ∈ A, (Module.finrank ℂ V : ℝ) ≤ μ.real univ * ‖f y‖ ^ 2

end ArithmeticCore.MilnorWood2.Order
