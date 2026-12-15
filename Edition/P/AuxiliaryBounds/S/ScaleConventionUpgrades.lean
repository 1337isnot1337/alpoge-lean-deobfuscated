/- Reading edition
Builds vanishing weight data from rational approximant families under scale bounds, proves
an elementary power inequality, and defines two upgraded scale conventions with cubed or
doubled T and checked axioms.
-/

module
public import P.AuxiliaryBounds.W.WeightedApproximantFamilies
public import P.AuxiliaryBounds.A.ApproximantFamilyMonotonicity
public import P.AuxiliaryBounds.W.WideScaleParameterEstimates

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace ZeroEstimates.Field.Quantitative2.ScaleUpgrade
open AuxiliaryTheory MetricCone AuxiliaryTheory.PrimeCoordinates ZeroEstimates.Field ZeroEstimates.WideScaleEstimates

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem exists_vanishing_weights_of_approximants (w : Setup2 L) (sc : InfiniteDepthScaling) {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q]
    {a : ℕ → ℝ → ℝ≥0} {R B e τ ε : ℝ} (ζ : w.RationalApproximantFamily sc.ω β q sc.n a R B e τ ε) (hR : R ≤ sc.G) (hB : B ≤ sc.G)
    (he : e ≤ sc.e) (hτ : sc.τ ≤ τ) (hε : ε ≤ sc.e) (hBounds2 : w.Support2 sc.ω) (hs : IsDecreasingProfile sc.n a)
    (hl : ∀ m μ, a m μ ≤ 1) (hsupp : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < sc.lo)
    (hCardBound16 : 10 * (Fintype.card w.D : ℝ) * sc.Y ^ sc.n ≤ sc.τ * q) (hLogBound28 : (Fintype.card w.D : ℝ) * Real.log q ≤ sc.T) :
    ∃ J : w.VanishingWeights sc β q a, J.Y = ζ.Y := by
  obtain ⟨ζ', h⟩ := ζ.mono w hR hB he hτ hε
  exact ⟨⟨ζ', hBounds2, hs, hl, hsupp, hCardBound16, hLogBound28⟩, h⟩

theorem mul_pow_le_mul_pow_add_two {d Y B : ℝ} {k : ℕ} (hd : 1 ≤ d) (hY : 0 ≤ Y) (hB : 1 ≤ B) :
    Y * B ^ k ≤ d * Y * B ^ (k + 2) := by
  have h1 : B ^ k ≤ B ^ (k + 2) := pow_le_pow_right₀ hB (by omega)
  have h2 : 0 ≤ Y * B ^ (k + 2) := mul_nonneg hY (pow_nonneg (by linarith) _)
  calc Y * B ^ k ≤ Y * B ^ (k + 2) := mul_le_mul_of_nonneg_left h1 hY
    _ ≤ d * (Y * B ^ (k + 2)) := le_mul_of_one_le_left h2 hd
    _ = d * Y * B ^ (k + 2) := by ring

def cubedScaleConventions (sc : InfiniteDepthScaling) (g : ExtendedGridPoint) (cS ch : ℕ) (hβ : 1 ≤ g.β)
    (hΛ : ((g.β * sc.T) ^ (2 * ch + 3 * cS + 40) / (sc.T ^ (3 * cS + 3))⁻¹) ^ 20 ≤ sc.ω.Λ) : InfiniteDepthScaling where
  ω := sc.ω
  n := sc.n
  T := sc.T ^ 3
  e := (sc.T ^ (3 * cS + 3))⁻¹
  τ := (sc.T ^ (4 * (3 * cS + 30) + 4))⁻¹
  G := (g.β * sc.T) ^ (2 * ch + 3 * cS + 40)
  lo := sc.lo
  Y := sc.Y
  bounded2 := sc.bounded2
  one_le_n := sc.one_le_n
  depthBound2 := sc.depthBound2.trans (self_le_cube sc.hundred_le_T)
  hundred_le_T := (sc.hundred_le_T).trans (self_le_cube sc.hundred_le_T)
  threshold_le_half := by
    have := (two_mul_and_cube_le_scaled_pow sc.hundred_le_T hβ (2 * ch + 3 * cS + 37)).2
    rwa [show 2 * ch + 3 * cS + 37 + 3 = 2 * ch + 3 * cS + 40 by ring] at this
  tPowInvPos := inv_pos.2 (pow_pos (by linarith [sc.hundred_le_T]) _)
  power_bound := inv_pow_le_inv_cube sc.hundred_le_T cS
  eps_pos := inv_pos.2 (pow_pos (by linarith [sc.hundred_le_T]) _)
  tLe := inv_pow_le_scaled_inv_fourth sc.hundred_le_T cS
  card_le2 := hΛ

def doubledScaleConventions (sc : InfiniteDepthScaling) (g : ExtendedGridPoint) (cS ch : ℕ) (hβ : 1 ≤ g.β)
    (hΛ : (max sc.G ((g.β * sc.T) ^ (2 * ch + 3 * cS + 40)) / (sc.T ^ 30)⁻¹) ^ 20 ≤ sc.ω.Λ) : InfiniteDepthScaling where
  ω := sc.ω
  n := sc.n
  T := 2 * sc.T
  e := (sc.T ^ 30)⁻¹
  τ := min sc.τ (sc.T ^ (12 * cS + 130))⁻¹
  G := max sc.G ((g.β * sc.T) ^ (2 * ch + 3 * cS + 40))
  lo := sc.lo
  Y := sc.Y
  bounded2 := sc.bounded2
  one_le_n := sc.one_le_n
  depthBound2 := sc.depthBound2.trans (by linarith [sc.hundred_le_T])
  hundred_le_T := by linarith [sc.hundred_le_T]
  threshold_le_half := by
    have := (two_mul_and_cube_le_scaled_pow sc.hundred_le_T hβ (2 * ch + 3 * cS + 37)).1
    rw [show 2 * ch + 3 * cS + 37 + 3 = 2 * ch + 3 * cS + 40 by ring] at this
    exact this.trans (le_max_right _ _)
  tPowInvPos := inv_pos.2 (pow_pos (by linarith [sc.hundred_le_T]) _)
  power_bound := (inv_pow_thirty_and_fourth_bounds sc.hundred_le_T cS).1
  eps_pos := lt_min sc.eps_pos (inv_pos.2 (pow_pos (by linarith [sc.hundred_le_T]) _))
  tLe := (min_le_right _ _).trans (inv_pow_thirty_and_fourth_bounds sc.hundred_le_T cS).2
  card_le2 := hΛ

end ZeroEstimates.Field.Quantitative2.ScaleUpgrade
