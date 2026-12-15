/- Reading edition
Defines weak complex derivatives, weighted integral estimates, plurisubharmonic cutoffs,
and analytic and functional prerequisites for holomorphic extension.
-/

import P.GeometricBounds.W.WeightedExtensionAndPositivityInputs

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

namespace ArithmeticCore.MilnorWood2.TensorValuationExtension
open Hyperbolic2 (ComplexVec normSq2 leviForm2 exists_conjugating wirtingerDbar restrictToVar isTestFunctionOn isPseudoconvexDomain)

variable {n : ℕ}

def pair2 (v a : ComplexVec n) : ℂ := ∑ j, v j * conj (a j)

def realWirtingerDeriv (f : ComplexVec n → ℝ) (y v : ComplexVec n) : ℂ := exists_conjugating (fun z => (f z : ℂ)) y v

def dbar (g : ComplexVec n → ℂ) (y : ComplexVec n) : ComplexVec n := fun j => wirtingerDbar g y (restrictToVar j)

def complexDivergence2 (a : ComplexVec n → ComplexVec n) (y : ComplexVec n) : ℂ := ∑ j, exists_conjugating (fun z => a z j) y (restrictToVar j)

def IsNonnegativeTestFunction (O : Set (ComplexVec n)) (τ : ComplexVec n → ℝ) : Prop :=
  ContDiff ℝ ∞ τ ∧ HasCompactSupport τ ∧ tsupport τ ⊆ O ∧ ∀ y, 0 ≤ τ y

def HasWeakDbarForm (O : Set (ComplexVec n)) (α : ComplexVec n → ComplexVec n) (γ : Fin n → Fin n → ComplexVec n → ℂ) : Prop :=
  ∀ θ, isTestFunctionOn O θ → ∀ j k,
    ∫ y in O, γ j k y * θ y = -∫ y in O, (α y k * wirtingerDbar θ y (restrictToVar j) - α y j * wirtingerDbar θ y (restrictToVar k))

def HasWeakComplexDivergence2 (O : Set (ComplexVec n)) (a : ComplexVec n → ComplexVec n) (b : ComplexVec n → ℂ) : Prop :=
  ∀ θ, isTestFunctionOn O θ → ∫ y in O, b y * θ y = -∫ y in O, ∑ j, a y j * exists_conjugating θ y (restrictToVar j)

def HasWeakDbar (O : Set (ComplexVec n)) (u : ComplexVec n → ℂ) (v : ComplexVec n → ComplexVec n) : Prop :=
  LocallyIntegrableOn u O ∧ ∀ θ, isTestFunctionOn O θ → ∀ j, ∫ y in O, u y * wirtingerDbar θ y (restrictToVar j) = -∫ y in O, v y j * θ y

def twistedLeviForm (τ φ : ComplexVec n → ℝ) (y a : ComplexVec n) (b : ℂ) : ℝ :=
  (τ y * leviForm2 φ y a - leviForm2 τ y a) * Real.exp (-φ y) - τ y * ‖b‖ ^ 2 * Real.exp (φ y) - 2 * (b * conj (realWirtingerDeriv τ y a)).re

def affineGraphEquation (a z : ComplexVec (n + 1)) : ℂ := z 0 - (a 0 + ∑ i : Fin n, a i.succ * z i.succ)

def affineGraph (a : ComplexVec (n + 1)) (η : ComplexVec n) : ComplexVec (n + 1) := Fin.cons (a 0 + ∑ i : Fin n, a i.succ * η i) η

structure FirstOrderComplexCalculus : Prop where
  coords : ∀ (n : ℕ) (g : ComplexVec n → ℂ) (y v : ComplexVec n),
    exists_conjugating g y v = ∑ j, v j * exists_conjugating g y (restrictToVar j) ∧ wirtingerDbar g y v = pair2 (dbar g y) v
  star : ∀ (n : ℕ) (g : ComplexVec n → ℂ) (y v : ComplexVec n),
    exists_conjugating (fun z => conj (g z)) y v = conj (wirtingerDbar g y v) ∧ wirtingerDbar (fun z => conj (g z)) y v = conj (exists_conjugating g y v)
  ring : ∀ (n : ℕ) (f g : ComplexVec n → ℂ) (y v : ComplexVec n), DifferentiableAt ℝ f y → DifferentiableAt ℝ g y →
    exists_conjugating (fun z => f z + g z) y v = exists_conjugating f y v + exists_conjugating g y v ∧ wirtingerDbar (fun z => f z + g z) y v = wirtingerDbar f y v + wirtingerDbar g y v ∧
    exists_conjugating (fun z => f z - g z) y v = exists_conjugating f y v - exists_conjugating g y v ∧ wirtingerDbar (fun z => f z - g z) y v = wirtingerDbar f y v - wirtingerDbar g y v ∧
    exists_conjugating (fun z => f z * g z) y v = f y * exists_conjugating g y v + exists_conjugating f y v * g y ∧
    wirtingerDbar (fun z => f z * g z) y v = f y * wirtingerDbar g y v + wirtingerDbar f y v * g y
  holomorphic_criterion : ∀ (n : ℕ) (g : ComplexVec n → ℂ) (y : ComplexVec n), DifferentiableAt ℝ g y → (DifferentiableAt ℂ g y ↔ dbar g y = 0)
  chain : ∀ (n : ℕ) (h : ℂ → ℂ) (l : ComplexVec n → ℂ) (y v : ComplexVec n), DifferentiableAt ℝ h (l y) →
    DifferentiableAt ℂ l y → wirtingerDbar (fun z => h (l z)) y v = wirtingerDbar h (l y) 1 * conj (fderiv ℂ l y v)
  real : ∀ (n : ℕ) (χ : ℝ → ℝ) (f : ComplexVec n → ℝ) (y v : ComplexVec n), DifferentiableAt ℝ f y →
    DifferentiableAt ℝ χ (f y) → realWirtingerDeriv (fun z => χ (f z)) y v = (deriv χ (f y) : ℝ) * realWirtingerDeriv f y v
  bound : ∀ (n : ℕ) (f : ComplexVec n → ℝ) (y v a : ComplexVec n), ‖realWirtingerDeriv f y v‖ ≤ ‖fderiv ℝ f y‖ * ‖v‖ ∧
    ‖pair2 v a‖ ^ 2 ≤ normSq2 v * normSq2 a ∧ ‖v‖ ^ 2 ≤ normSq2 v ∧ normSq2 v ≤ n * ‖v‖ ^ 2
  smooth : ∀ (n : ℕ) (g : ComplexVec n → ℂ) (y v : ComplexVec n), ContDiffAt ℝ ∞ g y →
    ContDiffAt ℝ ∞ (fun z => exists_conjugating g z v) y ∧ ContDiffAt ℝ ∞ (fun z => wirtingerDbar g z v) y

structure SecondOrderComplexCalculus : Prop where
  secondDerivRules : ∀ (n : ℕ) (f g : ComplexVec n → ℝ) (c : ℝ) (y v : ComplexVec n), ContDiffAt ℝ 2 f y → ContDiffAt ℝ 2 g y →
    leviForm2 (fun z => f z + g z) y v = leviForm2 f y v + leviForm2 g y v ∧ leviForm2 (fun z => f z - g z) y v = leviForm2 f y v - leviForm2 g y v ∧
    leviForm2 (fun z => c * f z) y v = c * leviForm2 f y v ∧ leviForm2 (fun _ => c) y v = 0 ∧
    leviForm2 (fun z => f z * g z) y v = f y * leviForm2 g y v + leviForm2 f y v * g y + 2 * (realWirtingerDeriv f y v * conj (realWirtingerDeriv g y v)).re
  secondDerivAdd : ∀ (n : ℕ) (f g : ComplexVec n → ℝ) (y v : ComplexVec n),
    |leviForm2 f y v| ≤ ‖fderiv ℝ (fderiv ℝ f) y‖ * ‖v‖ ^ 2 ∧ (f =ᶠ[𝓝 y] g → leviForm2 f y v = leviForm2 g y v)
  symm : ∀ (n : ℕ) (g : ComplexVec n → ℂ) (y u v : ComplexVec n), ContDiffAt ℝ 2 g y →
    wirtingerDbar (fun z => wirtingerDbar g z u) y v = wirtingerDbar (fun z => wirtingerDbar g z v) y u
  parts : ∀ (n : ℕ) (O : Set (ComplexVec n)) (g θ : ComplexVec n → ℂ) (v : ComplexVec n), IsOpen O → ContDiffOn ℝ ∞ g O → isTestFunctionOn O θ →
    isTestFunctionOn O (fun z => g z * θ z) ∧ isTestFunctionOn O (fun z => conj (θ z)) ∧ isTestFunctionOn O (fun z => exists_conjugating θ z v) ∧
    isTestFunctionOn O (fun z => wirtingerDbar θ z v) ∧ ∫ y in O, g y * exists_conjugating θ y v = -∫ y in O, exists_conjugating g y v * θ y ∧
    ∫ y in O, g y * wirtingerDbar θ y v = -∫ y in O, wirtingerDbar g y v * θ y
  second_estimate : ∀ (n k : ℕ) (t : Fin k → ComplexVec n → ℝ) (φ : ComplexVec n → ℝ) (y a : ComplexVec n) (b : ℂ),
    (∀ i, ContDiffAt ℝ 2 (t i) y) → twistedLeviForm (∑ i, t i) φ y a b = ∑ i, twistedLeviForm (t i) φ y a b
  slopeCompat : ∀ (n : ℕ) (τ τ' φ φ' : ComplexVec n → ℝ) (y a : ComplexVec n) (b : ℂ),
    (τ =ᶠ[𝓝 y] τ' → φ =ᶠ[𝓝 y] φ' → twistedLeviForm τ φ y a b = twistedLeviForm τ' φ' y a b) ∧ (y ∉ tsupport τ → twistedLeviForm τ φ y a b = 0)

def WholeSpaceTwistedEstimate : Prop := ∀ (n : ℕ) (φ τ : ComplexVec n → ℝ) (α : ComplexVec n → ComplexVec n) (b : ComplexVec n → ℂ)
  (γ : Fin n → Fin n → ComplexVec n → ℂ) (R : ℝ), ContDiff ℝ ∞ φ → ContDiff ℝ ∞ τ → (∀ y, 0 ≤ τ y) → MemLp α 2 → MemLp b 2 →
  (∀ j k, MemLp (γ j k) 2) → (∀ y, R < ‖y‖ → α y = 0 ∧ b y = 0 ∧ ∀ j k, γ j k y = 0) →
  (∀ y, τ y ≠ 0 → ∀ j k, γ j k y = 0) → HasWeakDbarForm univ α γ → HasWeakComplexDivergence2 univ (fun y => Real.exp (-φ y) • α y) b →
    Integrable (fun y => twistedLeviForm τ φ y (α y) (b y)) ∧ ∫ y, twistedLeviForm τ φ y (α y) (b y) ≤ 0

def OpenSetTwistedEstimate : Prop := ∀ (n : ℕ) (O : Set (ComplexVec n)) (φ τ : ComplexVec n → ℝ) (α : ComplexVec n → ComplexVec n) (b : ComplexVec n → ℂ),
  IsOpen O → ContDiffOn ℝ ∞ φ O → IsNonnegativeTestFunction O τ → MemLp α 2 (volume.restrict O) → MemLp b 2 (volume.restrict O) →
  HasWeakDbarForm O α 0 → HasWeakComplexDivergence2 O (fun y => Real.exp (-φ y) • α y) b →
    IntegrableOn (fun y => twistedLeviForm τ φ y (α y) (b y)) O ∧ ∫ y in O, twistedLeviForm τ φ y (α y) (b y) ≤ 0

def ConvexSupportDecomposition : Prop := ∀ (n : ℕ) (B : Set (ComplexVec n)) (τ : ComplexVec n → ℝ), IsOpen B → IsNonnegativeTestFunction B τ →
  ∃ (k : ℕ) (O : Fin k → Set (ComplexVec n)) (t : Fin k → ComplexVec n → ℝ),
    (∀ i, IsOpen (O i) ∧ Convex ℝ (O i) ∧ O i ⊆ B ∧ IsNonnegativeTestFunction (O i) (t i)) ∧ τ = ∑ i, t i

def PlurisubharmonicBarrierExistence : Prop := ∀ (n : ℕ) (B Q : Set (ComplexVec n)), isPseudoconvexDomain B → IsCompact Q → Q ⊆ B →
  ∃ (G : Set (ComplexVec n)) (κ : ComplexVec n → ℝ), IsOpen G ∧ Q ⊆ G ∧ IsCompact (closure G) ∧ closure G ⊆ B ∧
    ContDiffOn ℝ ∞ κ B ∧ (∀ y ∈ Q, κ y = 0) ∧ (∀ y ∈ B, 0 ≤ κ y ∧ ∀ v, 0 ≤ leviForm2 κ y v) ∧
    ∀ y ∈ B \ G, 1 ≤ κ y ∧ ∀ v, normSq2 v ≤ leviForm2 κ y v

def ControlledTwistCutoff : Prop := ∀ (n : ℕ) (B Q : Set (ComplexVec n)) (τ : ComplexVec n → ℝ), isPseudoconvexDomain B → IsCompact Q → Q ⊆ B →
  ContDiffOn ℝ ∞ τ B → (∀ y ∈ B, 0 < τ y) → ∃ (G W : Set (ComplexVec n)) (τ' : ComplexVec n → ℝ), IsOpen G ∧ IsOpen W ∧ Q ⊆ G ∧
    G ⊆ W ∧ IsCompact (closure W) ∧ closure W ⊆ B ∧ IsNonnegativeTestFunction W τ' ∧ EqOn τ' τ G ∧ ∀ ε > (0 : ℝ), ∃ κ : ComplexVec n → ℝ,
      ContDiffOn ℝ ∞ κ B ∧ (∀ y ∈ Q, κ y = 0) ∧ (∀ y ∈ B, 0 ≤ κ y ∧ ∀ v, 0 ≤ leviForm2 κ y v) ∧
      ∀ y ∈ W \ G, Real.exp (-κ y) ≤ ε ∧ ∀ v, leviForm2 τ' y v ≤ τ' y * leviForm2 κ y v + ε * normSq2 v

def TwistedWeightEstimates : Prop := ∀ (n : ℕ) (s : ComplexVec n → ℝ) (y v : ComplexVec n) (L : ℝ), ContDiffAt ℝ 2 s y → s y ≤ 0 →
  Real.exp (s y) * (3 - s y - Real.exp (s y) + 4 * Real.exp (-s y)) ≤ 8 ∧ (0 ≤ L → 0 ≤ L + leviForm2 s y v →
    L + leviForm2 s y v ≤ (3 - s y - Real.exp (s y)) * L - leviForm2 (fun z => 3 - s z - Real.exp (s z)) y v -
      ‖realWirtingerDeriv (fun z => 3 - s z - Real.exp (s z)) y v‖ ^ 2 / (4 * Real.exp (-s y)))

def RegularizedLogLeviFormulas : Prop := ∀ (n : ℕ) (y : ComplexVec n) (δ : ℝ), 0 < δ →
  (∀ (ι : Type) [Fintype ι] (G : ComplexVec n → ι → ℂ), (∀ i, AnalyticAt ℂ (fun z => G z i) y) →
    ContDiffAt ℝ ∞ (fun z => Real.log (δ + normSq2 (G z))) y ∧ ∀ v, 0 ≤ leviForm2 (fun z => Real.log (δ + normSq2 (G z))) y v) ∧
  ∀ l : ComplexVec n → ℂ, AnalyticAt ℂ l y → ContDiffAt ℝ ∞ (fun z => Real.log (δ + ‖l z‖ ^ 2)) y ∧ ∀ v,
    leviForm2 (fun z => Real.log (δ + ‖l z‖ ^ 2)) y v = δ * ‖fderiv ℂ l y v‖ ^ 2 / (δ + ‖l y‖ ^ 2) ^ 2

def CutOutInWeight2 : Prop := ∃ c : ℝ, ∀ ε > (0 : ℝ), ∃ h : ℂ → ℂ, ContDiff ℝ ∞ h ∧
  ∀ z, ‖1 + z * h z‖ ≤ 1 ∧ ‖wirtingerDbar h z 1‖ ≤ c / ε ^ 2 ∧ (ε / 2 ≤ ‖z‖ → 1 + z * h z = 0)

def PolynomialComplementExhaustion : Prop := ∀ (n : ℕ) (Δ : MvPolynomial (Fin n) ℂ), ∃ B : ℕ → Set (ComplexVec n), Monotone B ∧
  ⋃ k, B k = {ξ | MvPolynomial.eval ξ Δ ≠ 0} ∧
  ∀ k, isPseudoconvexDomain (B k) ∧ IsCompact (closure (B k)) ∧ closure (B k) ⊆ {ξ | MvPolynomial.eval ξ Δ ≠ 0}

def AffineGraphEstimates : Prop := ∀ (n : ℕ) (a : ComplexVec (n + 1)),
  (∀ z, AnalyticAt ℂ (affineGraphEquation a) z ∧ ‖affineGraphEquation a z‖ ^ 2 ≤ (1 + normSq2 a) * (1 + normSq2 z) ∧ (affineGraphEquation a z = 0 ↔ affineGraph a (Fin.tail z) = z) ∧
    normSq2 z = ‖z 0‖ ^ 2 + normSq2 (Fin.tail z : ComplexVec n)) ∧ Differentiable ℂ (affineGraph a) ∧
  ∀ (G : ComplexVec n → ℝ≥0∞) (ε : ℝ),
    ∫⁻ z in {z | ‖affineGraphEquation a z‖ < ε}, G (Fin.tail z) ≤ ENNReal.ofReal (Real.pi * ε ^ 2) * ∫⁻ η, G η

def RegularizedWeightSupremum : Prop := ∀ (w : ℂ) (q c t : ℝ) (m : ℕ), 0 ≤ q → 0 ≤ c → 0 < t →
  ⨆ k : ℕ, ENNReal.ofReal (‖w‖ ^ 2 * Real.exp (-(c * Real.log (((k : ℝ) + 1)⁻¹ + q) + m * Real.log t))) =
    ‖w‖ₑ ^ 2 * (ENNReal.ofReal q ^ (-c) * ENNReal.ofReal (t ^ m)⁻¹)

def weightedL2Solvability : Prop := ∀ (n : ℕ) (Y : Type) [MeasurableSpace Y] (μ : Measure Y) (ψ : Y → ℝ) (c : ℝ)
  (T : Set (Y → ComplexVec n)) (a : Y → ComplexVec n), AEStronglyMeasurable ψ μ → (∀ᵐ x ∂μ, |ψ x| ≤ c) → (∀ t ∈ T, MemLp t 2 μ) →
  MemLp a 2 μ → ∃ α : Y → ComplexVec n, MemLp α 2 μ ∧ (∀ t ∈ T, ∫ x, pair2 (α x) (t x) ∂μ = 0) ∧
    ∫ x, normSq2 (α x) * Real.exp (-ψ x) ∂μ ≤ ∫ x, normSq2 (a x) * Real.exp (ψ x) ∂μ ∧
    ∀ v : Y → ComplexVec n, MemLp v 2 μ → (∀ t ∈ T, ∫ x, pair2 (v x) (t x) ∂μ = 0) →
      ∫ x, pair2 (v x) (a x) ∂μ = ∫ x, pair2 (v x) (Real.exp (-ψ x) • α x) ∂μ

def L2Representation : Prop := ∀ (Y V : Type) [MeasurableSpace Y] [AddCommGroup V] [Module ℂ V] (μ : Measure Y)
  (D : V → Y → ℂ) (Λ : V →ₗ[ℂ] ℂ) (M : ℝ), 0 ≤ M → (∀ a, MemLp (D a) 2 μ) → (∀ a a', D (a + a') =ᵐ[μ] D a + D a') →
  (∀ (c : ℂ) (a : V), D (c • a) =ᵐ[μ] c • D a) → (∀ a, ‖Λ a‖ ^ 2 ≤ M * ∫ x, ‖D a x‖ ^ 2 ∂μ) →
    ∃ h : Y → ℂ, MemLp h 2 μ ∧ ∫ x, ‖h x‖ ^ 2 ∂μ ≤ M ∧ ∀ a, Λ a = ∫ x, h x * D a x ∂μ

def DiagonalSubsequencePrinciple : Prop := ∀ P : ℕ → (ℕ → ℕ) → Prop,
  (∀ (i : ℕ) (ν : ℕ → ℕ), StrictMono ν → ∃ ρ : ℕ → ℕ, StrictMono ρ ∧ P i (ν ∘ ρ)) →
  (∀ i (ν ν' ρ : ℕ → ℕ), P i ν → Tendsto ρ atTop atTop → ν' =ᶠ[atTop] ν ∘ ρ → P i ν') → ∃ ν, StrictMono ν ∧ ∀ i, P i ν

end ArithmeticCore.MilnorWood2.TensorValuationExtension
