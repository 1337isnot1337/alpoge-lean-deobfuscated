/- Reading edition
Bounds the Gram pairing of a weighted vanishing sum with a signed digit expansion from
below using total profile weights and a scale-dependent error.
-/

module
public import P.AuxiliaryBounds.D.DigitRealizationNormBounds
public import P.AuxiliaryBounds.V.VanishingWeightApproximantEstimates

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

theorem gram_signed_digits_ge_neg_weight_sum (ST : FactorizationScaleData w sc g component2 S hi q J p s cS)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T) (hs : ∀ α, s α = 0 ∨ g.β / sc.T ≤ s α ∧ s α ≤ g.β * sc.T)
    {s₀ : ℝ≥0} (hs₀ : ∀ α, s α ≤ s₀) {z : ℝ} (hq : ∀ α, (Fintype.card w.D : ℝ) * Real.log (q α) ≤ z)
    (hz : z ≤ sc.T) (Y' : ∀ α, SampleDomain → ResidueVector w.D (ST.D α * ST.h ^ 2)) (hY' : ∀ α, Uniform2 (Y' α))
    (W : SampleDomain → ∀ α, ResidueVector w.D (ST.h * ST.D α)) (B : SignedDigitExpansion) (hB : B.Is W) :
    -(∑ α, s α * totalWeight5 sc.n (scaledTowerProfile g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) 1) +
        Fintype.card σ * s₀ * (400 * ST.scale10.e * sc.T ^ 2)) ≤
      pairing2 (w.weightedVanishingSum ST.excluded (fun α => (s α).toNNReal) Y') (B.neg2 w.W) := by
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hs0 : ∀ α, 0 ≤ s α := fun α => (hs α).elim (fun h => h.ge)
    (fun h => le_trans (div_nonneg g.beta_pos.le (by linarith)) h.1)
  have hs' : ∀ α, (s α).toNNReal ≤ s₀ := fun α => Real.toNNReal_le_iff_le_coe.2 (hs₀ α)
  have hc : w.supportedSet ≤ ST.scale10.T := by
    have hPowTenLeTCube : w.supportedSet ^ 10 ≤ sc.T ^ 3 := ST.hParamsEq2.2.2.2.2 ▸ ST.hGood6.2.2.2
    rw [ST.hFieldsEq.2.2.2.2]
    by_contra hlt
    push_neg at hlt
    have hTwoTNonneg : (0 : ℝ) ≤ 2 * sc.T := by linarith
    have hlt' : (2 * sc.T) ^ 10 < w.supportedSet ^ 10 := pow_lt_pow_left₀ hlt hTwoTNonneg (by norm_num)
    have h1 : sc.T ^ 3 ≤ sc.T ^ 10 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have h2 : sc.T ^ 10 ≤ (2 * sc.T) ^ 10 := pow_le_pow_left₀ (by linarith) (by linarith) 10
    linarith
  have hk : Setoid.ker W = B.coord3 := hB
  have htop : B.top w.W = partitionValue w.W W := by
    rw [SignedDigitExpansion.top, partitionValue, hk]
  have hOneLeTPowProduct : (1 : ℝ) ≤ sc.T ^ 3 * sc.T ^ 41 :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) (one_le_pow₀ (by linarith))
  have hfac : ∀ α, (Fintype.card w.D : ℝ) * Real.log ((ST.h : ℝ) * ST.D α) ≤ sc.T := by
    intro α
    have hpos : (0 : ℝ) < (ST.h : ℝ) * ST.D α := by
      have h1 : (0 : ℝ) < ST.h := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne ST.h)
      have h2 : (0 : ℝ) < ST.D α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (ST.D α))
      positivity
    have hle : (ST.h : ℝ) * ST.D α ≤ q α :=
      calc (ST.h : ℝ) * ST.D α = (ST.h * ST.D α) * 1 := by ring
        _ ≤ (ST.h * ST.D α) * (sc.T ^ 3 * sc.T ^ 41) := by gcongr
        _ = sc.T ^ 3 * ST.h * ST.D α * sc.T ^ 41 := by ring
        _ ≤ q α := ST.hScaledDLeQ2 α
    have hLogLe := Real.log_le_log hpos hle
    have hd : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
    exact (mul_le_mul_of_nonneg_left hLogLe hd).trans ((hq α).trans hz)
  have hcard : Real.log (Fintype.card (∀ α, ResidueVector w.D (ST.h * ST.D α))) ≤ Fintype.card σ * sc.T := by
    rw [Fintype.card_pi]
    simp only [Fintype.card_fun, ZMod.card, Nat.cast_prod, Nat.cast_pow, Nat.cast_mul]
    rw [Real.log_prod]
    · calc ∑ α, Real.log (((ST.h : ℝ) * ST.D α) ^ Fintype.card w.D)
            = ∑ α, (Fintype.card w.D : ℝ) * Real.log ((ST.h : ℝ) * ST.D α) := by
              refine Finset.sum_congr rfl fun α _ => ?_
              rw [Real.log_pow]
        _ ≤ ∑ _α : σ, sc.T := Finset.sum_le_sum fun α _ => hfac α
        _ = Fintype.card σ * sc.T := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    · intro α _
      exact pow_ne_zero _ (mul_ne_zero (by exact_mod_cast NeZero.ne ST.h) (by exact_mod_cast NeZero.ne (ST.D α)))
  have hTopNormSqLeTSq : norm2 (B.top w.W) ^ 2 ≤ ST.scale10.T ^ 2 := by
    rw [htop, normFromZero_partitionElement_sq hB.compare_of_coordinate_dependence, ST.hFieldsEq.2.2.2.2]
    calc _ ≤ Real.log (Fintype.card (∀ α, ResidueVector w.D (ST.h * ST.D α))) := entropy_le_log_card hB.compare_of_coordinate_dependence
      _ ≤ Fintype.card σ * sc.T := hcard
      _ ≤ sc.T * sc.T := by gcongr
      _ ≤ (2 * sc.T) ^ 2 := by nlinarith
  have key := w.weighted_sum_gram_lower_bound ST.excluded hc hs' Y' hY' B hTopNormSqLeTSq
  have hsum : ∑ α, (((s α).toNNReal : ℝ≥0) : ℝ) * totalWeight5 ST.scale10.n
        (scaledTowerProfile g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) 1) =
      ∑ α, s α * totalWeight5 sc.n (scaledTowerProfile g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) 1) := by
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Real.coe_toNNReal _ (hs0 α), ST.hFieldsEq.2.1]
  have hCardScaledEq : (Fintype.card σ : ℝ) * s₀ * (100 * ST.scale10.e * ST.scale10.T ^ 2) =
      Fintype.card σ * s₀ * (400 * ST.scale10.e * sc.T ^ 2) := by
    rw [ST.hFieldsEq.2.2.2.2]; ring
  rw [hsum, hCardScaledEq] at key
  linarith

end ZeroEstimates.Field.Quantitative2
