/- Reading edition
Defines a witness predicate combining a uniform box bound, prime support and an ideal with
a small lift that kills the first local digit but not the second, then attaches it to
scale data.
-/

module
public import P.AuxiliaryBounds.W.WeightedApproximantFamilies

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field

namespace Setup2
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : Setup2 L)

def HasVanishingLift (ω : PrimeWeights2) (Y : ℕ) (ζ : ℝ) : Prop :=
  ω.InDyadicRange Y ζ ∧ w.Support2 ω ∧ ∃ (m₀ : ℕ) (H : 𝓞 L) (𝔞 : Ideal (𝓞 L)), 0 < m₀ ∧ (m₀ : ℝ) ≤ w.supportedSet ∧
    Ideal.absNorm 𝔞 = Y ∧ (∀ x ∈ 𝔞, H ∣ (m₀ : 𝓞 L) * x) ∧
    (∀ φ : L →+* ℂ, (Y : ℝ) ^ ((1 : ℝ) / Fintype.card w.D) ≤ w.supportedSet * ‖φ (H : L)‖ ∧
      ‖φ (H : L)‖ ≤ w.supportedSet * (Y : ℝ) ^ ((1 : ℝ) / Fintype.card w.D)) ∧
    ∀ P ∈ ω.S, w.primePowerReduction P 1 H ≠ 0 ∧ ∃ u : 𝓞 L,
      NumberField.house (u : L) ≤ ζ * (Y : ℝ) ^ ((1 : ℝ) / Fintype.card w.D) ∧
      w.primePowerReduction P 1 (H + (m₀ : 𝓞 L) * u) = 0 ∧ w.primePowerReduction P 2 (H + (m₀ : 𝓞 L) * u) ≠ 0

theorem HasVanishingLift.mono {ω : PrimeWeights2} {Y : ℕ} {ζ ζ' : ℝ} (hζ : ζ ≤ ζ') (h : w.HasVanishingLift ω Y ζ) :
    w.HasVanishingLift ω Y ζ' := by
  obtain ⟨hT, hIn, m₀, H, 𝔞, h0, hm, hN, hdvd, hIdealSpec, hP⟩ := h
  refine ⟨fun P hPMem5 => ⟨(hT P hPMem5).1, (hT P hPMem5).2.trans ?_⟩, hIn, m₀, H, 𝔞, h0, hm, hN, hdvd, hIdealSpec,
    fun P hPMem5 => ?_⟩
  · exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  · obtain ⟨primeWitness, u, hu, h1, h2⟩ := hP P hPMem5
    exact ⟨primeWitness, u, hu.trans (mul_le_mul_of_nonneg_right hζ (Real.rpow_nonneg (Nat.cast_nonneg _) _)), h1, h2⟩

theorem HasVanishingLift.has_uniform_box_bound {ω : PrimeWeights2} {Y : ℕ} {ζ : ℝ} (h : w.HasVanishingLift ω Y ζ) : ω.InDyadicRange Y ζ := h.1

theorem HasVanishingLift.supported4 {ω : PrimeWeights2} {Y : ℕ} {ζ : ℝ} (h : w.HasVanishingLift ω Y ζ) : w.Support2 ω := h.2.1

def HasWitnessAtScale (c : ℕ) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint) (T' : ℝ) : Prop :=
  GridSizeBounds c sc g T' ∧ w.HasVanishingLift sc.ω ⌊sc.lo⌋₊ (T' ^ c)⁻¹ ∧ w.supportedSet ^ 10 ≤ T'

def HasBalancedWitness (c : ℕ) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint) : Prop := ScalingGridBounds c sc g ∧ w.HasWitnessAtScale c sc g sc.T

theorem HasWitnessAtScale.mono_exponent {c c' : ℕ} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {T' : ℝ} (hW : w.HasWitnessAtScale c sc g T') (hT : 1 ≤ T')
    (hc : c' ≤ c) : w.HasWitnessAtScale c' sc g T' := by
  obtain ⟨⟨h1, h2, h3, h4, h5, hDepthExpLower, h7, hAuxBound⟩, hScaleCond, hcLarge⟩ := hW
  have hβ : 1 ≤ g.β := (one_le_pow₀ hT).trans h3
  have hOneLeBetaT : 1 ≤ g.β * T' := one_le_mul_of_one_le_of_one_le hβ hT
  have p1 : T' ^ c' ≤ T' ^ c := pow_le_pow_right₀ hT hc
  have p2 : (g.β * T') ^ c' ≤ (g.β * T') ^ c := pow_le_pow_right₀ hOneLeBetaT hc
  have hinv : (T' ^ c)⁻¹ ≤ (T' ^ c')⁻¹ := inv_anti₀ (by positivity) p1
  refine ⟨⟨h1, h2, p1.trans h3, p2.trans h4, p2.trans h5, hDepthExpLower, fun P hP => ?_, hAuxBound⟩, HasVanishingLift.mono w hinv hScaleCond, hcLarge⟩
  obtain ⟨hl, hr⟩ := h7 P hP
  refine ⟨hl, hr.trans ?_⟩
  gcongr

end Setup2

end ZeroEstimates.Field.Quantitative2
