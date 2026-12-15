/- Reading edition
Defines frames adapted to a projective direction modulo a prime and decomposes the
associated filtration into two layered digit sums for interlacing decreasing profiles.
-/

module
public import P.AuxiliaryBounds.L.LayeredSumThresholdSplitting
public import P.AuxiliaryBounds.C.ConeDigitUnitLemmas

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates.Cone
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportData W} (S : Scheme2 D)
  {n : ℕ} {a b c e : ℕ → ℝ → ℝ≥0} {E : SampleDomain → ZMod (p ^ n)}

def IsAdaptedProjectiveBasis (E₁ E₂ : SampleDomain → ZMod (p ^ n)) (v : OnePoint (ZMod p)) (L L' : SampleDomain → ZMod (p ^ n)) : Prop :=
  ∃ g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ n)), IsUnit g.det ∧ L = ratio_scalar_descends (g 0) ![E₁, E₂] ∧
    L' = ratio_scalar_descends (g 1) ![E₁, E₂] ∧ ∃ u : (ZMod p)ˣ, ∀ ω, slotCompression p 0 (L ω) = u * slotCompression p 0 (projectiveForm E₁ E₂ v ω)

omit [W.IsDense] in
theorem layered_digit_sum_congr_on_window (h : ∀ i, ∀ μ ∈ admissibleInterval p, a i μ = b i μ) : layeredDigitSum S n a = layeredDigitSum S n b := by
  have hc : ∀ m, ZeroEstimates.cut2 p (a m - a (m + 1)) = ZeroEstimates.cut2 p (b m - b (m + 1)) := by
    intro m
    funext μ
    by_cases hμ : μ ∈ admissibleInterval p
    · simp [ZeroEstimates.cut2, hμ, h m μ hμ, h (m + 1) μ hμ]
    · simp [ZeroEstimates.cut2, hμ]
  funext E
  simp only [layeredDigitSum, hc]

theorem projective_eq_digit_sums_of_frame (hb : IsDecreasingProfile n b) (he : IsDecreasingProfile n e)
    (hint : ∀ m, ∀ μ ∈ admissibleInterval p, e m μ ≤ b m μ ∧ b (m + 1) μ ≤ e m μ) {E₁ E₂ : SampleDomain → ZMod (p ^ n)}
    (hE : Uniform2 (pair2 E₁ E₂)) {v : OnePoint (ZMod p)} {L L' : SampleDomain → ZMod (p ^ n)} (hF : IsAdaptedProjectiveBasis E₁ E₂ v L L') :
    pairedCone S n b e E₁ E₂ v = layeredDigitSum S n b L ⊞₂ layeredDigitSum S n e L' := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : ∀ (c : ℕ → ℝ → ℝ≥0) (F : SampleDomain → ZMod (p ^ 0)), layeredDigitSum S 0 c F = 0 := by
      intro c F
      simp [layeredDigitSum, coneSum]
    simp only [pairedCone, component2, h0]
  obtain ⟨g, hg, rfl, rfl, u, hu⟩ := hF
  obtain ⟨α, β, γ, δ, hL, hL', hCoeffCond⟩ := exists_unimodular_form_change g hg E₁ E₂ v
  set X := projectiveForm E₁ E₂ v with hXDef5
  set Y := projectiveCompanion E₁ E₂ v with hYDef
  have hXY : Uniform2 (pair2 X Y) := (nondegenerate_shear hE v).1
  haveI : Fact (1 < p ^ n) := ⟨Nat.one_lt_pow hn.ne' (Fact.out : p.Prime).one_lt⟩
  obtain ⟨ω₁, hω₁⟩ := exists_of_nondegenerate_pair hXY 1 0
  obtain ⟨firstWitness, secondWitness⟩ := exists_of_nondegenerate_pair hXY 0 1
  have hα : IsUnit α := by
    apply isUnit_of_digit_ne_zero
    have h := hu ω₁
    rw [hL ω₁, hω₁.1, hω₁.2] at h
    simp only [mul_one, mul_zero, add_zero] at h
    rw [h, slot_compression_zero_eq_val_cast2 (1 : ZMod (p ^ n)), ZMod.val_one]
    simp
  obtain ⟨k, hk⟩ : ∃ k : ZMod (p ^ n), β = (p : ZMod (p ^ n)) * k := by
    apply exists_mul_p_of_digit_zero
    have h := hu firstWitness
    rw [hL firstWitness, secondWitness.1, secondWitness.2] at h
    simp only [mul_one, mul_zero, zero_add] at h
    rw [h, slot_compression_zero_eq_val_cast2 (0 : ZMod (p ^ n)), ZMod.val_zero]
    simp
  have hInvMulAlpha : ((hα.unit⁻¹ : (ZMod (p ^ n))ˣ) : ZMod (p ^ n)) * α = 1 := hα.val_inv_mul
  have h1 : ∀ m, ∀ μ ∈ admissibleInterval p, b (m + ((1 : Fin 2) : ℕ)) μ ≤ e m μ := fun m μ hμ => by
    simpa using (hint m μ hμ).2
  have s1 := layeredDigitSum_shear_invariant S hb he 1 h1 hα.unit k hXY
  have hAlphaComboEq : (fun ω => (hα.unit : ZMod (p ^ n)) * X ω + (p : ZMod (p ^ n)) ^ ((1 : Fin 2) : ℕ) * k * Y ω) =
      ratio_scalar_descends (g 0) ![E₁, E₂] := by
    funext ω
    rw [hL ω, hk]
    simp only [IsUnit.unit_spec, Fin.val_one, pow_one]
  rw [hAlphaComboEq] at s1
  have hYPairNondeg : Uniform2 (pair2 Y (ratio_scalar_descends (g 0) ![E₁, E₂])) := by
    refine Uniform2.of_same_fibres hXY fun ω ω' => ?_
    simp only [pair2, Prod.mk.injEq, hL]
    constructor
    · rintro ⟨hx, hy⟩
      exact ⟨hy, by rw [hx, hy]⟩
    · rintro ⟨hy, hx⟩
      refine ⟨?_, hy⟩
      have h2 : α * X ω = α * X ω' := by
        rw [hy] at hx
        linear_combination hx
      have h3 := congrArg (fun t => ((hα.unit⁻¹ : (ZMod (p ^ n))ˣ) : ZMod (p ^ n)) * t) h2
      simpa [← mul_assoc, hInvMulAlpha] using h3
  have hScaledDetUnit : IsUnit (((hα.unit⁻¹ : (ZMod (p ^ n))ˣ) : ZMod (p ^ n)) * (α * δ - β * γ)) :=
    (Units.isUnit _).mul hCoeffCond
  have h0 : ∀ m, ∀ μ ∈ admissibleInterval p, e (m + ((0 : Fin 2) : ℕ)) μ ≤ b m μ := fun m μ hμ => by
    simpa using (hint m μ hμ).1
  have s2 := layeredDigitSum_shear_invariant S he hb 0 h0 hScaledDetUnit.unit (γ * ((hα.unit⁻¹ : (ZMod (p ^ n))ˣ) : ZMod (p ^ n))) hYPairNondeg
  have hYComboEq : (fun ω => (hScaledDetUnit.unit : ZMod (p ^ n)) * Y ω + (p : ZMod (p ^ n)) ^ ((0 : Fin 2) : ℕ) *
      (γ * ((hα.unit⁻¹ : (ZMod (p ^ n))ˣ) : ZMod (p ^ n))) * ratio_scalar_descends (g 0) ![E₁, E₂] ω) = ratio_scalar_descends (g 1) ![E₁, E₂] := by
    funext ω
    simp only [IsUnit.unit_spec, Fin.val_zero, pow_zero, one_mul, hL ω, hL' ω]
    linear_combination (δ * Y ω + γ * X ω) * hInvMulAlpha
  rw [hYComboEq] at s2
  show layeredDigitSum S n b X ⊞₂ layeredDigitSum S n e Y = _
  rw [← s1, box_comm, ← s2, box_comm]

end ZeroEstimates.Cone
