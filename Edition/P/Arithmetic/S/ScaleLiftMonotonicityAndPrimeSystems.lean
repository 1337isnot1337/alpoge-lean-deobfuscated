/- Reading edition
Proves monotonicity of two lifting bounds in their exponents and defines a prime-indexed
combination lifting condition with separated intervals and approximation requirements.
-/

import P.CoordinateModels.S.SeparatedIntervalFrameApproximation
import P.PrimeCoordinates.R.RationalLiftAndBoxApproximationConditions
import P.PrimeCoordinates.R.RationalBoxLawLiftConditions
import P.Arithmetic.S.ScaleFilterAndPowerEstimates
import P.PrimeCoordinates.Q.QuantitativePartitionSumApproximation
import P.PrimeCoordinates.R.RationalApproximationAndPrimeReduction
import P.PrimeCoordinates.F.ForwardBoundsForIncreasingBudgets
import P.PrimeCoordinates.G.GoodApproximationAndProjectionBounds
import P.PrimeCoordinates.S.StabilizerApproximationForLinearCombinations
import P.PrimeCoordinates.Z.ZeroIndexLinearBoxLiftBound

section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticCore.Scale3
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone

section OrderedLevels
variable [K : logT] {A : ArithmeticModel} {d : DegreeTheory A} {C : ℝ} {n C₀ : ℕ}

theorem eventually_errorBound_mono {a a' c c' : ℕ} (ha : a' ≤ a) (hc : c ≤ c') : ∀ᶠ s : Sc in scaleFilter,
    (ArithmeticCore.Scale3.invLogPow s) a ≤ (ArithmeticCore.Scale3.invLogPow s) a' ∧ s.lam ^ c ≤ s.lam ^ c' := by
  filter_upwards [eventually_invPowers_pos_antitone, eventually_scale_pos] with s h₁ h₂
  exact ⟨h₁.2.1 ha, pow_le_pow_right₀ (by linarith [h₂.1, h₂.2.1]) hc⟩

theorem HasBoundedInputLifts.mono {j a a' c c' : ℕ} (h : HasBoundedInputLifts d n C₀ j a c) (ha : a' ≤ a)
    (hc : c ≤ c') :
    HasBoundedInputLifts d n C₀ j a' c' := by
  filter_upwards [h, eventually_errorBound_mono ha hc] with s H m 𝒮 V hV hb
  obtain ⟨y, hy, hl⟩ := H 𝒮 V hV hb
  exact ⟨y, hy.mono le_rfl m.2, hl.mono m.1 m.1⟩

theorem HasLinearBoxLiftBound.mono {C₁ : ℝ} {j a c c' : ℕ} (h : HasLinearBoxLiftBound d n C₀ C₁ j a c) (hc : c ≤ c') :
    HasLinearBoxLiftBound d n C₀ C₁ j a c' := by
  filter_upwards [h, eventually_errorBound_mono (le_refl a) hc] with s H m 𝒮 z h₁ h₂ L hL
  obtain ⟨y, hy, hl⟩ := H 𝒮 z h₁ h₂ L hL
  exact ⟨y, hy.mono le_rfl (by linarith [m.2]), hl⟩

variable [Control (n : ℝ)] [Control (C₀ : ℝ)] [Control C]

end OrderedLevels

open Classical in
def hasPrimeCombinationLifts {A : ArithmeticModel} (d : DegreeTheory A)
    (Q : ∀ (p : Nat.Primes) (n : ℕ) (η : ℝ) (Λ : Finset ℝ), CombinationSystem (p := p) (A.res p) n η Λ → Prop)
    (n C₀ : ℕ) (C₁ : ℝ) (b C : ℕ) (J t : ℝ) : Prop :=
    ∀ Λ : Finset ℝ, (∀ l ∈ Λ, t ^ b / 2 ≤ l ∧ l ≤ t ^ b) →
    (∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → upperWindow (t⁻¹ ^ 2) l ≤ lo (t⁻¹ ^ 2) l') →
    ∃ 𝒥 : ∀ p : Nat.Primes, J ^ C₀ ≤ (p : ℕ) → (p : ℕ) ≤ 2 * J ^ C₀ →
        CombinationSystem (p := p) (A.res p) n (t⁻¹ ^ 2) Λ,
      (∀ p h h', (𝒥 p h h').SatisfiesFiberIdentity ∧ Q p _ _ _ (𝒥 p h h')) ∧
      ∀ (l : Λ) (j : Fin n) (z : ℝ) (L : SampleDomain → ℤ), C * t ≤ z → z ≤ C₁ * J → BoxLaw J z L →
        ∃ (y : A.M.F) (badLocus : Finset ℕ), A.isFiniteBasic y ∧ y.firstMoment = 0 ∧
          y.step (t + 2) = ⊥ ∧ y.step (-(t + 2)) = ⊤ ∧
          d.D y ≤ (1 + 3 / √t) * (j + 1) * lo (t⁻¹ ^ 2) l * windowLogWidth (t⁻¹ ^ 2) * z +
            t ^ C ∧
          (badLocus.card : ℝ) ≤ t⁻¹ ^ 5 *
            ((Finset.Icc ⌈J ^ C₀⌉₊ ⌊2 * J ^ C₀⌋₊).filter Nat.Prime).card ∧
          ∀ (p : Nat.Primes) h h', p.1 ∉ badLocus → ∀ (E : SampleDomain → ZMod ((p : ℕ) ^ n)) (I : Finset CoordSlot),
              Uniform2 E →
            ConfigPartition.DependsOnlyOn (Setoid.ker E) I → ConfigPartition.DependsOnlyOn (Setoid.ker L) I →
            finiteProb I (fun ω => E ω ≠ L ω) ≤ J⁻¹ ^ 4 →
            dist (A.reduceFiltration p y) ((𝒥 p h h').comb (fun _ : Unit => E) fun q => if q.2 =
                (l, j) then 1 else 0) ≤
              2 * t⁻¹ ^ 5

end ArithmeticCore.Scale3
