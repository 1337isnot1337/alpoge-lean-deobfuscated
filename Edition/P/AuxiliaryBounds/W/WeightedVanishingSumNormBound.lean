/- Reading edition
Bounds the norm of two combined weighted vanishing sums and a mixed row term by ten times
the maximum weight times √(|σ|z).
-/

module
public import P.AuxiliaryBounds.D.DigitRealizationNormBounds
public import P.AuxiliaryBounds.I.IndependentPartitionMixtures
public import P.AuxiliaryBounds.N.NondegenerateReductionAndConeDistance
public import P.AuxiliaryBounds.U.UnitIntervalModelEstimates

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory MetricCone AuxiliaryTheory.PrimeCoordinates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : Setup2 L} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {component2 : L ≃ₐ[ℚ] L} {σ : Type} [Fintype σ] [DecidableEq σ]
  {S : σ → RectangleRepresentation g} {hi : σ → ℝ} {q : σ → ℕ} [∀ α, NeZero (q α)] {J : ∀ α, w.VanishingWeights sc component2 (q α) (S α).toBoundedStep}
  {p : Place2 L} {s : σ → ℝ} {cS : ℕ}

theorem weighted_sums_mix_rows_norm_le (ST : FactorizationScaleData w sc g component2 S hi q J p s cS)
    (hImported4 : ∀ α, (S α).ImportedBelow (hi α)) (hf : ∀ α i, (S α).f i ≤ sc.n) (hP : ((p.1.P : ℕ) : ℝ) ≤ sc.T)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T) (hs : ∀ α, s α = 0 ∨ g.β / sc.T ≤ s α ∧ s α ≤ g.β * sc.T)
    {s₀ : ℝ≥0} (hs₀ : ∀ α, s α ≤ s₀) (hSZeroLe2 : (s₀ : ℝ) ≤ g.β * sc.T) {z : ℝ}
    (hq : ∀ α, (Fintype.card w.D : ℝ) * Real.log (q α) ≤ z) (hz : z ≤ sc.T)
    (U : ∀ α, SampleDomain → ResidueVector w.D (ST.hU2 α)) (hU : Uniform2 fun ω α => U α ω)
    (Y : ∀ α, SampleDomain → ResidueVector w.D (ST.D α * ST.h ^ 2)) (hY : Uniform2 fun ω α => Y α ω)
    (Z : SampleDomain → ∀ α, ResidueVector w.D (q α)) (hDataZ : Uniform2 Z) :
    norm2 ((w.weightedVanishingSum ST.frameData5 (fun α => (s α).toNNReal) U ⊞₂ w.weightedVanishingSum ST.excluded (fun α => (s α).toNNReal) Y) ⊞₂
            mixRows w.W (fun α ω => Z ω α) (fun α => (s α).toNNReal)) ≤
      10 * s₀ * √(Fintype.card σ * z) := by
  obtain ⟨h1, h2⟩ := norm_weightedVanishing_pair_le ST hImported4 hf hP hσ hs hs₀ hSZeroLe2 hq hz U hU Y hY
  set s' : σ → ℝ≥0 := fun α => (s α).toNNReal with hSPrimeDef
  have hs' : ∀ α, (s' α : ℝ) ≤ s₀ := fun α => by
    exact_mod_cast Real.toNNReal_le_iff_le_coe.2 (hs₀ α)
  have hZ' : Uniform2 fun ω α => (fun α ω => Z ω α) α ω := hDataZ
  obtain ⟨hCoordSpec, hI⟩ := nondegenerate_family_iff.mp hZ'
  have hL : ∀ α, Loc (fun ω => Z ω α) := fun α => (hCoordSpec α).1
  have hK : ∃ a : L, a ≠ 0 ∧ a ≠ 1 := ⟨2, two_ne_zero, by
    intro h
    have h2 : ((2 : ℕ) : L) = ((1 : ℕ) : L) := by exact_mod_cast h
    exact absurd (Nat.cast_injective h2) (by norm_num)⟩
  have hSquareLeCardZ : norm2 (mixRows w.W (fun α ω => Z ω α) s') ^ 2 ≤ (s₀ : ℝ) ^ 2 * (Fintype.card σ * z) := by
    rw [← inner_self, gram_mixed_rows w.W hK hI hL s' s']
    calc ∑ α, (s' α : ℝ) * s' α * H (fun ω => Z ω α) ≤ ∑ _α : σ, (s₀ : ℝ) * s₀ * z := by
          refine Finset.sum_le_sum fun α _ => ?_
          have hH : H (fun ω => Z ω α) = (Fintype.card w.D : ℝ) * Real.log (q α) := by
            rw [(hCoordSpec α).H, Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow]
          have hEntropyNonneg : 0 ≤ H (fun ω => Z ω α) := by
            rw [hH]; exact mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
          have hss : (s' α : ℝ) * s' α ≤ s₀ * s₀ :=
            mul_le_mul (hs' α) (hs' α) (s' α).2 s₀.2
          exact mul_le_mul hss (hH ▸ hq α) hEntropyNonneg (mul_nonneg s₀.2 s₀.2)
      _ = (s₀ : ℝ) ^ 2 * (Fintype.card σ * z) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have hm : norm2 (mixRows w.W (fun α ω => Z ω α) s') ≤ s₀ * √(Fintype.card σ * z) := by
    calc norm2 (mixRows w.W (fun α ω => Z ω α) s')
        = √(norm2 (mixRows w.W (fun α ω => Z ω α) s') ^ 2) := (Real.sqrt_sq (normOf_nonneg _)).symm
      _ ≤ √((s₀ : ℝ) ^ 2 * (Fintype.card σ * z)) := Real.sqrt_le_sqrt hSquareLeCardZ
      _ = s₀ * √(Fintype.card σ * z) := by
          rw [Real.sqrt_mul (sq_nonneg _)]
          congr 1
          exact Real.sqrt_sq s₀.2
  have hSqrtTwoCardZLe : √(2 * Fintype.card σ * z) ≤ 2 * √(Fintype.card σ * z) := by
    rw [mul_assoc, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have : √(2 : ℝ) ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    exact mul_le_mul_of_nonneg_right this (Real.sqrt_nonneg _)
  have hR : 0 ≤ (s₀ : ℝ) * √(Fintype.card σ * z) := mul_nonneg s₀.2 (Real.sqrt_nonneg _)
  have hScaledSqrtTwoCardZLe : (s₀ : ℝ) * √(2 * Fintype.card σ * z) ≤ 2 * (s₀ * √(Fintype.card σ * z)) := by
    calc (s₀ : ℝ) * √(2 * Fintype.card σ * z) ≤ s₀ * (2 * √(Fintype.card σ * z)) :=
          mul_le_mul_of_nonneg_left hSqrtTwoCardZLe s₀.2
      _ = 2 * (s₀ * √(Fintype.card σ * z)) := by ring
  calc _ ≤ norm2 (w.weightedVanishingSum ST.frameData5 s' U ⊞₂ w.weightedVanishingSum ST.excluded s' Y) + norm2 (mixRows w.W (fun α ω => Z ω α) s') :=
        AuxiliaryTheory.PrimeCoordinates.Branch2.norm_box_le_add _ _
    _ ≤ (norm2 (w.weightedVanishingSum ST.frameData5 s' U) + norm2 (w.weightedVanishingSum ST.excluded s' Y)) + norm2 (mixRows w.W (fun α ω => Z ω α) s') := by
        gcongr; exact AuxiliaryTheory.PrimeCoordinates.Branch2.norm_box_le_add _ _
    _ ≤ 10 * s₀ * √(Fintype.card σ * z) := by linarith

end ZeroEstimates.Field.Quantitative2
