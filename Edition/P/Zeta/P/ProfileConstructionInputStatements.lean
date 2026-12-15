/- Reading edition
Formulates the depth one plateau approximation, stage exponent growth, and profile
conversion hypotheses used to construct expansions with prescribed exponent schedules.
-/

module
public import P.Zeta.S.ShiftedProfileStageDefinitions
public import P.Zeta.P.ProfileFamilyScaleConditions

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.ProfileFamilyConstruction
open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.MatrixExpBound

def DepthOnePlateauApproximation : Prop :=
  ∃ (cMin3 : ℕ) (c : ℝ), 0 < c ∧ ∀ ce : ℕ, cMin3 ≤ ce → ∀ (C₁ C₂ : ℝ) (cg : ℕ), 0 ≤ C₂ → ∃ C : ℝ, ∀ ϑ A : ℝ, 0 < ϑ → ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ a : ℝ,
    ∃ (a' : ℝ) (c' : ℕ), ∀ B : ℝ, ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → ∀ η : ℝ, x ^ (-a) ≤ η → η ≤ x ^ (-h₀) →
    ∀ n : ℕ, x ^ ϑ ≤ n → (n : ℝ) ≤ x ^ (0.95 : ℝ) →
    ∃ (m : ℕ) (Λ : Type) (_ : Fintype Λ) (_ : DecidableEq Λ) (_ : Nonempty Λ) (f : Λ → ℤ → ℕ) (G e₀ : ℕ),
      c * n ≤ m ∧ m ≤ n ∧ UnitIntervalModel η f ∧ isConcentratedProfile c m η f ∧ (∀ ℓ k, f ℓ k ≤ m) ∧ (Fintype.card Λ : ℝ) ≤ x ^ a' ∧
      C₂ * Real.log n ≤ G ∧ (G : ℝ) ≤ 2 * C₂ * Real.log n + 2 ∧ (e₀ : ℝ) ≤ C * n * Real.log n ∧
      ∀ (w : Setup2) (sc : InfiniteDepthScaling) (h : ℝ), ProfileScaleHypotheses ce c' B x sc h → sc.n = n →
        (m + 1) * Real.log 5 + cg * Real.log sc.T ≤ ((e₀ : ℝ) - 1) * Real.log 2 ∧
        stageDominates w sc h η m f (fun s => e₀ + (G + 1) * s) (C * n ^ 2 * Real.log n) n (sc.T ^ (-(3 / 4 : ℝ)))
          ((n : ℝ) ^ (-C₁)) (3 * sc.n * Real.log sc.Y) (sc.T ^ (1 / 1000 : ℝ) / 3) (x ^ (-A))

def StageExponentGrowth : Prop :=
  ∀ c₁ : ℝ, ∃ (c₂ : ℝ) (c : ℕ), ∀ Θ : ℝ, 10 ^ 9 ≤ Θ →
    ∀ (w : Setup2) (sc : InfiniteDepthScaling) (h η : ℝ) (m : ℕ) (Λ : Type) [Fintype Λ] [DecidableEq Λ] [Nonempty Λ]
      (f : Λ → ℤ → ℕ) (e e' : ℕ → ℕ) (G : ℕ) (E ρ o ε lo U δ zc : ℝ),
    m ≤ sc.n → UnitIntervalModel η f → (∀ ℓ k, f ℓ k ≤ m) →
    (∀ s ≤ m, e s ≤ e' s) → e' 0 = e 0 →
    Θ ^ c₂ ≤ 2 ^ G → (∀ s < m, e s + G + 1 ≤ e (s + 1)) →
    (m + 1) * Real.log 5 + c * Real.log sc.T ≤ ((e 0 : ℝ) - 1) * Real.log 2 →
    (∀ s ≤ m, (m : ℝ) ^ 2 * e' s ≤ Θ) → ρ ≤ Θ → 0 ≤ E → E ≤ Θ → ε ≤ Θ ^ (-c₂) →
    0 ≤ o → o ≤ sc.T ^ (-(1 / 2 : ℝ)) / 2 →
    (∀ s ≤ m, Real.log (2 ^ e' s) ≤ sc.T ^ (1 / 2000 : ℝ)) →
    (∀ s ≤ m, zc + c * Real.log sc.T + Real.log 2 ≤ Real.log (2 ^ e s)) →
    2 * sc.n * Real.log sc.Y + c * Real.log sc.T ≤ lo → lo ≤ 3 * Θ → U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    0 ≤ δ →
    2 * sc.T ^ (1 / 2000 : ℝ) + Θ ^ 3 ≤ U →
    0 ≤ zc → zc ≤ lo → HasUniformWeightApproximations w sc h η m 0 (topScaleIndex η) lo (U + 30 * Real.log sc.T) zc →
    ScaleBounds7 c Θ sc h η (Fintype.card Λ * (m + 1)) → (Fintype.card Λ * (m + 1) : ℝ) * (4 * Θ) ≤ sc.T ^ (1 / 1000 : ℝ) →
    ∀ S : StageExpansion w sc h η m f e E ρ o ε,
      ∃ S' : StageExpansion w sc h η m f e' (E + 1 / Θ) (Θ ^ 3) (2 * o + sc.T⁻¹) (Θ ^ (-c₁)),
        PrimePowerApproximation.UniformStackApproximation sc (shiftedBoundedStep h η m f) S.y lo U δ →
          PrimePowerApproximation.UniformStackApproximation sc (shiftedBoundedStep h η m f) S'.y lo (U - Θ ^ 3) (2 * δ + Θ ^ 6 * (o + o₁ sc + Real.sqrt η))

def PlateauProfileConversion : Prop :=
  ∃ (cMin3 : ℕ) (C₃ : ℝ), ∀ ce : ℕ, cMin3 ≤ ce → ∀ β₀ cp : ℝ, 0 < β₀ → β₀ ≤ 1 / 100 → 0 < cp → ∃ c₁ cr C : ℝ, 0 < c₁ ∧ 0 < cr ∧
    ∀ (ϑ C' A'' : ℝ) (cg : ℕ), 0 < ϑ → ∃ (A' h₀ : ℝ), 0 < h₀ ∧ ∀ a : ℝ, ∃ (a' : ℝ) (c : ℕ),
    ∀ B : ℝ, ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → ∀ η : ℝ, x ^ (-a) ≤ η → η ≤ x ^ (-h₀) →
    ∀ n : ℕ, x ^ ϑ ≤ n → (n : ℝ) ≤ x ^ (0.95 : ℝ) →
    ∀ (m : ℕ) (Λ : Type) [Fintype Λ] [DecidableEq Λ] [Nonempty Λ] (f : Λ → ℤ → ℕ) (e₀ G G' : ℕ),
      cp * n ≤ m → m ≤ n → (Fintype.card Λ : ℝ) ≤ x ^ a → UnitIntervalModel η f → isConcentratedProfile cp m η f → (∀ ℓ k, f ℓ k ≤ m) →
      ((e₀ + (G + 1) * m : ℕ) : ℝ) ≤ n * Real.log x ^ 2 → (G' : ℝ) ≤ C' * Real.log x →
    ∃ side : ℕ, (n : ℝ) * Real.log x ^ 3 / Real.log 2 ≤ side ∧
      (side : ℝ) ≤ 2 * n * Real.log x ^ 3 / Real.log 2 ∧
    ∃ (r N M' : ℕ) (g : Fin N → ℤ → ℕ) (k₀ : ℤ) (bits2 : ℕ), cr * n ≤ r ∧ r ≤ n ∧ 1 ≤ N ∧ 1 ≤ M' ∧
      ((N * M' : ℕ) : ℝ) ≤ x ^ a' ∧ (∀ t k, g t k ≤ r) ∧ UnitIntervalModel η g ∧ 0 ≤ k₀ ∧ |(k₀ : ℝ) * η| ≤ 1 ∧
      (∀ t k, g t k ≠ 0 → 0 ≤ k - k₀ ∧ (k - k₀ + 1) * η ≤ β₀) ∧
      c₁ * n ≤ η * ∑ k ∈ Finset.Ico k₀ (k₀ + ⌈β₀ / η⌉), (∑ t, (g t k : ℝ)) / N ∧
      ((bits2 + (G' + 1) * r : ℕ) : ℝ) ≤ 2 * n * Real.log x ^ 3 ∧
      ∀ (w : Setup2) (sc : InfiniteDepthScaling) (h : ℝ) (E ρ o ε lo U δ : ℝ), ProfileScaleHypotheses ce c B x sc h → sc.n = n →
        (r + 1) * Real.log 5 + cg * Real.log sc.T ≤ ((bits2 : ℝ) - 1) * Real.log 2 ∧
        (0 ≤ E → E ≤ (n : ℝ) ^ 3 → ρ ≤ x ^ a → lo = 3 * sc.n * Real.log sc.Y →
          sc.T ^ (1 / 1000 : ℝ) / 4 ≤ U → ε ≤ (n : ℝ) ^ (-C₃) → o ≤ sc.T ^ (-(7 / 10 : ℝ)) → δ ≤ x ^ (-A') →
          stageDominates w sc h η m f (fun s => if s = 0 then e₀ else side) E ρ o ε lo U δ →
          Nonempty (StageExpansion w sc h η r (Λ := Fin N × Fin M') (fun α => g α.1) (fun s => bits2 + (G' + 1) * s)
            (C * (E + n ^ 2 * Real.log n)) n (sc.T ^ (-(3 / 5 : ℝ))) (x ^ (-A''))))

end ZetaTheory.ProfileFamilyConstruction
