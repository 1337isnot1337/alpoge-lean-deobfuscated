/- Reading edition
Lower-bounds the Gram pairing between a weighted family of modular realizations and a
negated signed-digit expansion by minus the weighted profile sum and a scale-dependent
error term.
-/

module

public import P.ZeroEstimates.F.FactorizedApproximantNormBounds
public import P.ZeroEstimates.C.CombinedApproximantStabilityAndGramBounds
public import P.ZeroEstimates.I.IndependentDigitFamiliesAndEntropy

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace ZeroEstimates
open AuxiliaryTheory MetricCone AuxiliaryTheory.PrimeCoordinates ConeTheory

variable {w : Setup2} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {σ : Type} [Fintype σ] [DecidableEq σ] {S : σ → RectangleRepresentation g}
  {hi : σ → ℝ} {q : σ → ℕ} [∀ α, NeZero (q α)] {J : ∀ α, w.VanishingWeights sc (q α) (S α).toBoundedStep} {P : Nat.Primes}
  {s : σ → ℝ} {cS : ℕ}

theorem lower_bound_gram_weighted_neg (ST : FactorizationScaleData w sc g S hi q J P s cS)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T) (hs : ∀ α, s α = 0 ∨ g.β / sc.T ≤ s α ∧ s α ≤ g.β * sc.T)
    {s₀ : ℝ≥0} (hs₀ : ∀ α, s α ≤ s₀) {z : ℝ} (hq : ∀ α, Real.log (q α) ≤ z) (hz : z ≤ sc.T)
    (Y' : ∀ α, SampleDomain → ZMod (ST.D α * ST.h ^ 2)) (hY' : ∀ α, Uniform2 (Y' α))
    (W : SampleDomain → ∀ α, ZMod (ST.h * ST.D α)) (B : SignedDigitExpansion) (hB : B.Is W) :
    -(∑ α, s α * totalWeight5 sc.n (scaledTowerProfile g (S α) (hi α) (s α) P (s α) 1) +
        Fintype.card σ * s₀ * (400 * ST.scale10.e * sc.T ^ 2)) ≤
      pairing2 (w.weightedVanishingSum ST.excluded (fun α => (s α).toNNReal) Y') (B.neg2 w.A.toEquivariantModel) := by
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hs0 : ∀ α, 0 ≤ s α := fun α => (hs α).elim (fun h => h.ge)
    (fun h => le_trans (div_nonneg g.betaPos.le (by linarith)) h.1)
  have hs' : ∀ α, (s α).toNNReal ≤ s₀ := fun α => Real.toNNReal_le_iff_le_coe.2 (hs₀ α)
  have hk : Setoid.ker W = B.coord3 := hB
  have htop : B.top w.A.toEquivariantModel = partitionValue w.A.toEquivariantModel W := by
    rw [SignedDigitExpansion.top, partitionValue, hk]
  have hP1 : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast P.2.one_lt.le
  have hOneLePMulTPow : (1 : ℝ) ≤ (P : ℝ) * sc.T ^ 41 := one_le_mul_of_one_le_of_one_le hP1 (one_le_pow₀ (by linarith))
  have hfac : ∀ α, Real.log ((ST.h : ℝ) * ST.D α) ≤ sc.T := by
    intro α
    have hpos : (0 : ℝ) < (ST.h : ℝ) * ST.D α := by
      have h1 : (0 : ℝ) < ST.h := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne ST.h)
      have h2 : (0 : ℝ) < ST.D α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (ST.D α))
      positivity
    have hle : (ST.h : ℝ) * ST.D α ≤ q α :=
      calc (ST.h : ℝ) * ST.D α = (ST.h * ST.D α) * 1 := by ring
        _ ≤ (ST.h * ST.D α) * ((P : ℝ) * sc.T ^ 41) := by gcongr
        _ = (P : ℝ) * ST.h * ST.D α * sc.T ^ 41 := by ring
        _ ≤ q α := ST.hScaledDLeQ α
    exact (Real.log_le_log hpos hle).trans ((hq α).trans hz)
  have hcard : Real.log (Fintype.card (∀ α, ZMod (ST.h * ST.D α))) ≤ Fintype.card σ * sc.T := by
    rw [Fintype.card_pi]
    simp only [ZMod.card, Nat.cast_prod, Nat.cast_mul]
    rw [Real.log_prod]
    · calc ∑ α, Real.log ((ST.h : ℝ) * ST.D α) ≤ ∑ _α : σ, sc.T := Finset.sum_le_sum fun α _ => hfac α
        _ = Fintype.card σ * sc.T := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    · intro α _
      exact mul_ne_zero (by exact_mod_cast NeZero.ne ST.h) (by exact_mod_cast NeZero.ne (ST.D α))
  have hTopNormSqLeTSq : norm2 (B.top w.A.toEquivariantModel) ^ 2 ≤ ST.scale10.T ^ 2 := by
    rw [htop, normFromZero_partitionElement_sq hB.compare_of_coordinate_dependence, ST.hFieldsEq.2.2.2.2]
    calc _ ≤ Real.log (Fintype.card (∀ α, ZMod (ST.h * ST.D α))) := entropy_le_log_card hB.compare_of_coordinate_dependence
      _ ≤ Fintype.card σ * sc.T := hcard
      _ ≤ sc.T * sc.T := by gcongr
      _ ≤ (2 * sc.T) ^ 2 := by nlinarith
  have key := w.gram_weighted_neg_lower_bound ST.excluded hs' Y' hY' B hTopNormSqLeTSq
  have hsum : ∑ α, (((s α).toNNReal : ℝ≥0) : ℝ) * totalWeight5 ST.scale10.n (scaledTowerProfile g (S α) (hi α) (s α) P (s α) 1) =
      ∑ α, s α * totalWeight5 sc.n (scaledTowerProfile g (S α) (hi α) (s α) P (s α) 1) := by
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Real.coe_toNNReal _ (hs0 α), ST.hFieldsEq.2.1]
  have hCardScaledEq : (Fintype.card σ : ℝ) * s₀ * (100 * ST.scale10.e * ST.scale10.T ^ 2) =
      Fintype.card σ * s₀ * (400 * ST.scale10.e * sc.T ^ 2) := by
    rw [ST.hFieldsEq.2.2.2.2]; ring
  rw [hsum, hCardScaledEq] at key
  linarith

end ZeroEstimates
