/- Reading edition
Proves that a state dominating the dyadically split profiles also yields, with unchanged
output, a state dominating the refined profiles with error 2δ plus a small term.
-/

module

public import P.Zeta.D.DyadicGridProfileLayers
public import P.Zeta.P.PathApproximationStability
public import P.Zeta.D.DominationUnderSmallerWeights
public import P.Zeta.C.CloseProfileLocalExpansion
public import P.Zeta.D.DyadicLayerWeightAndEnergyBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SieveParams.IntegralDifferentialLift

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility

theorem dyadic_refinement_transfer : ∃ c : ℕ, ∀ {h₀ : ℕ} {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] {P : σ → WeightSystem} {q : σ × Fin (2 ^ h₀) → ℕ} [∀ x, NeZero (q x)]
    {D R o ε S S₁ deltaR : ℝ},
    PrimePowerApproximation.isAdmissible2 sc → sc.e ≤ (sc.T ^ c)⁻¹ → HasUniformWeightApproximations w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, (P α).withinBounds m k₀ k₁) → 0 < h → 0 < η → k₀ ≤ k₁ →
    (∀ x, zc ≤ Real.log (q x)) → (∀ x, Real.log (q x) ≤ z) → 1 ≤ z →
    2 ^ h₀ * (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) → TransferCertificate.ApproxRegime S S₁ deltaR → R ≤ S₁ / 2 →
    2 ^ h₀ * (Fintype.card σ : ℝ) * z ≤ S₁ → D ≤ S / 10 ^ 10 → (∀ x, Real.log (q x) + 30 * Real.log sc.T ≤ U) →
    lo + (c + 30) * Real.log sc.T ≤ U → zc ≤ lo → 1 ≤ Fintype.card σ → U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    U ≤ sc.T ^ (1 / 1000 : ℝ) →
    ∀ s : HasLocalProductExpansion w sc h η (dyadicLayers h₀ P) q D R o ε,
      ∃ s' : HasLocalProductExpansion w sc h η (binaryDyadicLayers h₀ P) q D R o (ε + Real.sqrt (m * ((k₁ - k₀ : ℤ) * η) / 2 ^ h₀) + o₁ sc),
        s'.y = s.y ∧ ∀ δ : ℝ, PrimePowerApproximation.UniformStackApproximation sc (boundedStepFamily h η (dyadicLayers h₀ P)) s.y lo U δ →
          PrimePowerApproximation.UniformStackApproximation sc (boundedStepFamily h η (binaryDyadicLayers h₀ P)) s'.y lo (U - 5 * Real.log sc.T) (2 * δ + PrimePowerApproximation.thirdOrderTolerance sc) := by
  obtain ⟨c, hc⟩ := local_expansion_of_close_profiles
  refine ⟨c, ?_⟩
  intro h₀ w sc h η m k₀ k₁ lo U zc z σ _ _ P q _ D R o ε S S₁ deltaR hT he hS hP hh hη hk hkSpec hz hzAux hcard
    hRadius hR hS₁ hD hLogQBound10 hlo hLogSumLe3 hCardPos9 hUnitNondegenerate hU s
  have hCardEq : (Fintype.card (σ × Fin (2 ^ h₀)) : ℝ) = 2 ^ h₀ * (Fintype.card σ : ℝ) := by
    simp [Fintype.card_prod, Fintype.card_fin, mul_comm]
  have hk' : (0 : ℝ) ≤ ((k₁ - k₀ : ℤ) : ℝ) := by exact_mod_cast sub_nonneg.mpr hk
  have hX : (0 : ℝ) ≤ m * ((k₁ - k₀ : ℤ) * η) := by positivity
  have hsum : ∑ x : σ × Fin (2 ^ h₀),
      PrimePowerApproximation.energyDistanceSq2 sc.n (boundedStepFamily h η (dyadicLayers h₀ P) x) (boundedStepFamily h η (binaryDyadicLayers h₀ P) x) ≤
        (Fintype.card (σ × Fin (2 ^ h₀)) : ℝ) * Real.sqrt (m * ((k₁ - k₀ : ℤ) * η) / 2 ^ h₀) ^ 2 := by
    rw [Real.sq_sqrt (by positivity), hCardEq, Fintype.sum_prod_type]
    calc _ ≤ ∑ _α : σ, (m * ((k₁ - k₀ : ℤ) * η) : ℝ) :=
          Finset.sum_le_sum fun α _ => sum_dyadic_rounding_energy_le sc.n h₀ hP hh hη hk α
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        field_simp
  have hCardPos : 1 ≤ Fintype.card (σ × Fin (2 ^ h₀)) := by
    rw [Fintype.card_prod, Fintype.card_fin]; exact Nat.mul_pos hCardPos9 (Nat.two_pow_pos _)
  obtain ⟨s', hs'⟩ := hc (binaryDyadicLayers h₀ P) (Real.sqrt (m * ((k₁ - k₀ : ℤ) * η) / 2 ^ h₀)) hT he hS
    (dyadicLayers_withinBounds h₀ hP) hkSpec hz hzAux (by rw [hCardEq]; exact hcard) hRadius hR (by rw [hCardEq]; exact hS₁) hD hLogQBound10
    hlo hLogSumLe3 hCardPos hUnitNondegenerate (Real.sqrt_nonneg _) (binaryDyadicLayers_withinBounds h₀ hP) hsum s
  refine ⟨s', hs', fun δ hδ => ?_⟩
  rw [hs']
  have hLogTNonneg : 0 ≤ Real.log sc.T := Real.log_nonneg (le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)) hT.1)
  refine PrimePowerApproximation.dominates_mono_weights hT ?_ ?_ hU s.y ?_ hδ
  · rw [hCardEq]
    have h0 : (0 : ℝ) ≤ 2 ^ h₀ * (Fintype.card σ : ℝ) := by positivity
    exact le_trans (le_mul_of_one_le_right h0 hzAux) hcard
  · intro x j μ
    simp only [boundedStepFamily, WeightSystem.toBoundedStep]
    split_ifs
    · exact binaryDyadicLayers_le_dyadicLayers h₀ P x j _
    · exact le_rfl
  · intro Q _ _ hQ x
    exact ⟨(hS _ (dyadicLayers_withinBounds h₀ hP x)).1 (Q x) (hQ x).1 (by linarith [(hQ x).2]),
      (hS _ (binaryDyadicLayers_withinBounds h₀ hP x)).1 (Q x) (hQ x).1 (by linarith [(hQ x).2])⟩

end ZetaTheory.SieveParams.IntegralDifferentialLift
