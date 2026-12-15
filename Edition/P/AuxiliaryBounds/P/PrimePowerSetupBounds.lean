/- Reading edition
Records basic numerical bounds for a prime-power setup. These include sc.Tᶜ ≤ Γ and the
residue prime power lying between one and the cardinality bound, with a doubling estimate.
-/

module
public import P.AuxiliaryBounds.S.SphereCapSwapSetup
public import P.AuxiliaryBounds.R.ResidueRepresentativesAndFrobenius
public import P.AuxiliaryBounds.P.PrimeReductionAndWeightedBounds

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ZeroEstimates.Field.Quantitative2.LowerBound.PrimePowerSetupBounds

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone LocalModels ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 ZeroEstimates.Field.Quantitative2.LowerBound ZeroEstimates.Field.Quantitative2.LowerBound.TwoCoordinateReindexing

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : Setup2 L} {c cF : ℕ} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {cardBound : ℝ} {σ : L ≃ₐ[ℚ] L} {p : Place2 L} {κ : Type}
  [Fintype κ] [DecidableEq κ]

theorem gamma_lower_bound_and_prime_bounds (K : PrimePowerSetup w c cF sc g cardBound σ p κ) :
    sc.T ^ c ≤ (K.Γ : ℝ) ∧ 1 ≤ residuePrimePower p ∧ residuePrimePower p ≤ cardBound ∧ 2 * residuePrimePower p ≤ (underlyingPrime p : ℝ) ^ residueDegree3 p := by
  have hApply := K.hGood14
  have hTPowLeBeta : sc.T ^ c ≤ g.β := hApply.1.2.2.2.1
  have hOneLeCard : (1 : ℝ) ≤ cardBound := by linarith [K.cardBound_ge_hundred]
  have hT : (1 : ℝ) ≤ sc.T := by rw [K.T_eq]; exact one_le_pow₀ hOneLeCard
  have hβ : (1 : ℝ) ≤ g.β := (one_le_pow₀ hT).trans hTPowLeBeta
  have hOneLeBetaMul : (1 : ℝ) ≤ g.β * cardBound := one_le_mul_of_one_le_of_one_le hβ hOneLeCard
  have h1 : g.β ≤ g.β * cardBound := le_mul_of_one_le_right (by linarith) hOneLeCard
  have h2 : g.β * cardBound ≤ (g.β * cardBound) ^ 3 := le_self_pow₀ hOneLeBetaMul (by norm_num)
  have hP2 : (2 : ℝ) ≤ (underlyingPrime p : ℝ) := by exact_mod_cast p.1.P.2.two_le
  have hP1 : (1 : ℝ) ≤ (underlyingPrime p : ℝ) := by linarith
  obtain ⟨-, hf1, hfd⟩ := absNorm_eq_pow_and_degree_bounds p
  have hOneLeExponent : 1 ≤ residueDegree3 p := hf1
  have hExponentLeCard : residueDegree3 p ≤ Fintype.card w.D := by rw [Setup2.card_index_eq_finrank2]; exact hfd
  have hQf : residuePrimePower p ≤ (underlyingPrime p : ℝ) ^ residueDegree3 p := pow_le_pow_right₀ hP1 (Nat.sub_le _ _)
  have hPowLeCardPow : (underlyingPrime p : ℝ) ^ residueDegree3 p ≤ (underlyingPrime p : ℝ) ^ Fintype.card w.D := pow_le_pow_right₀ hP1 hExponentLeCard
  refine ⟨hTPowLeBeta.trans (h1.trans (h2.trans K.cube_le_gamma)), one_le_pow₀ hP1, hQf.trans (hPowLeCardPow.trans K.prime_pow_card_le), ?_⟩
  have hsplit : (underlyingPrime p : ℝ) ^ residueDegree3 p = residuePrimePower p * (underlyingPrime p : ℝ) := by
    unfold residuePrimePower
    rw [← pow_succ, Nat.sub_add_cancel hOneLeExponent]
  rw [hsplit, mul_comm]
  have hPredPowNonneg : (0 : ℝ) ≤ residuePrimePower p := by linarith [one_le_pow₀ (n := residueDegree3 p - 1) hP1, show residuePrimePower p = (underlyingPrime p : ℝ) ^ (residueDegree3 p - 1) from rfl]
  exact mul_le_mul_of_nonneg_left hP2 hPredPowNonneg

end ZeroEstimates.Field.Quantitative2.LowerBound.PrimePowerSetupBounds
