/- Reading edition
Bounds normalized truncation distances for scaled graded families and sums of partition
elements, and controls the resulting scalar errors and box cardinalities.
-/

module

public import P.Zeta.O.OppositeCellStability
public import P.Zeta.R.ReweightedShearedBoxFamily
public import P.Zeta.R.ReweightedFamilyShiftEstimate
public import P.Zeta.P.ProfileEnergyBounds
public import P.Zeta.O.OppositeCellNormAndGramBounds
public import P.Zeta.T.TruncationAndFibreTransferEstimates
import P.ZeroEstimates.R.RationalApproximationOfLatticeVectors

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.IsAdmissibleZeta.ScaledTruncationBounds

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.IsAdmissibleZeta

theorem scaled_truncation_error_le {k K a ε σ' T e₀ M Θ c hxPolar fiberNorm δ₁ sM D : ℝ}
    (hk : 1 ≤ k) (hK0 : 0 ≤ K) (hK : K ≤ k + 1) (ha0 : 0 ≤ a) (haLeT : a ≤ T) (ha : a ≤ 2 * (sM * Θ))
    (hA1 : sM * Θ ≤ M * Θ ^ 2) (hA2 : sM * Θ ≤ sM * Θ ^ 2) (hMThetaSqNonneg : 0 ≤ M * Θ ^ 2) (hsMThetaSqNonneg : 0 ≤ sM * Θ ^ 2)
    (hc : 200 ≤ c) (hε0 : 0 ≤ ε) (hkAux4 : ε ≤ 1) (hσ : 1 ≤ σ') (hT : 100 ≤ T) (he₀ : 0 ≤ e₀)
    (hD0 : 0 ≤ D) (hDLeT2 : D ≤ T) (hnx : hxPolar ≤ a + ε) (hδ : δ₁ = 1 + D * σ' * ε)
    (hGenericFiberNormLe : fiberNorm ≤ K * δ₁ + 3 * k * σ' * T) :
    hxPolar * (K * (δ₁ + 4) + 10 * K) + a * (K * (e₀ + 2)) + (fiberNorm + (K * (δ₁ + 4) + 10 * K)) * ε ≤
      c * Θ ^ 2 * (M * k + (k + 1) * e₀ * sM) / 2 + k * σ' * (3 * T ^ 2 * ε) := by
  subst hδ
  have hkNonneg : 0 ≤ k := by linarith
  have hSigmaPrimeNonneg : 0 ≤ σ' := by linarith
  have hTNonneg : 0 ≤ T := by linarith
  have hP : 0 ≤ k * σ' * ε := by positivity
  have hK2 : K ≤ 2 * k := by linarith
  have hW : 0 ≤ K * (1 + D * σ' * ε + 4) + 10 * K := by positivity
  have hProductLeAddEpsMul : hxPolar * (K * (1 + D * σ' * ε + 4) + 10 * K) ≤ (a + ε) * (K * (1 + D * σ' * ε + 4) + 10 * K) :=
    mul_le_mul_of_nonneg_right hnx hW
  have g1 : K * D * a ≤ 2 * k * T * T :=
    mul_le_mul (mul_le_mul hK2 hDLeT2 hD0 (by positivity)) haLeT ha0 (by positivity)
  have f1 : K * D * a * (σ' * ε) ≤ 2 * k * T * T * (σ' * ε) := mul_le_mul_of_nonneg_right g1 (by positivity)
  have g2 : K * D ≤ 2 * k * T := mul_le_mul hK2 hDLeT2 hD0 (by positivity)
  have hKDSigmaEpsBound : K * D * (σ' * ε) ≤ 2 * k * T * (σ' * ε) := mul_le_mul_of_nonneg_right g2 (by positivity)
  have f2 : K * D * (σ' * ε) * ε ≤ K * D * (σ' * ε) :=
    mul_le_of_le_one_right (by positivity) hkAux4
  have hKEpsBound : K * ε ≤ 2 * k * σ' * ε := by
    have := mul_le_mul hK2 hσ (by norm_num) (by positivity)
    nlinarith
  have hKABound : K * a ≤ 2 * k * (2 * (sM * Θ)) := mul_le_mul hK2 ha ha0 (by positivity)
  have hKEZeroABound : K * e₀ * a ≤ (k + 1) * e₀ * (2 * (sM * Θ)) :=
    mul_le_mul (mul_le_mul_of_nonneg_right hK he₀) ha ha0 (by positivity)
  have hKThetaProductBound : k * (sM * Θ) ≤ k * (M * Θ ^ 2) := mul_le_mul_of_nonneg_left hA1 hkNonneg
  have hSuccEZeroThetaBound : (k + 1) * e₀ * (sM * Θ) ≤ (k + 1) * e₀ * (sM * Θ ^ 2) :=
    mul_le_mul_of_nonneg_left hA2 (by positivity)
  have hScaledKThetaSqLe : 200 * (k * (M * Θ ^ 2)) ≤ c * (k * (M * Θ ^ 2)) :=
    mul_le_mul_of_nonneg_right hc (by positivity)
  have hScaledSuccThetaSqLe : 200 * ((k + 1) * e₀ * (sM * Θ ^ 2)) ≤ c * ((k + 1) * e₀ * (sM * Θ ^ 2)) :=
    mul_le_mul_of_nonneg_right hc (by positivity)
  have hSigmaEpsLinearLeSq : k * σ' * ε * (9 * T + 62) ≤ k * σ' * ε * T ^ 2 :=
    mul_le_mul_of_nonneg_left (by nlinarith) hP
  have hEpsProductBound : fiberNorm * ε ≤ (K * (1 + D * σ' * ε) + 3 * k * σ' * T) * ε := mul_le_mul_of_nonneg_right hGenericFiberNormLe hε0
  have hKDSigmaEpsSqBound : K * D * (σ' * ε) * ε ≤ 2 * k * T * (σ' * ε) := f2.trans hKDSigmaEpsBound
  have hX1 : 0 ≤ k * (M * Θ ^ 2) := mul_nonneg hkNonneg hMThetaSqNonneg
  have hX2 : 0 ≤ (k + 1) * e₀ * (sM * Θ ^ 2) := by positivity
  linarith [hProductLeAddEpsMul, f1, hKEpsBound, hKABound, hKEZeroABound, hKThetaProductBound, hSuccEZeroThetaBound, hScaledKThetaSqLe, hScaledSuccThetaSqLe, hSigmaEpsLinearLeSq, hEpsProductBound, hKDSigmaEpsSqBound]

theorem dist_smul_family_normalize_trunc_le {w : ZeroEstimates.Setup2} {Γ : Type} [Fintype Γ] (y : StructuralData w Γ) {t : ℝ≥0} (ht : 1 ≤ t) {R : ℕ} {o : ℝ}
    (hy : TransferCertificate.HasUniformBoundedApproximation y ((R : ℝ) / t) o) (X : SampleDomain → Γ) (hX : Uniform2 X) :
    dist (t • y.Y X) (LocalModels.normalizeTrunc R (t • y.Y X)) ≤ 2 * (t * o) + 1 := by
  obtain ⟨u, hu, hd⟩ := hy X hX
  have hScalarCondition : t ≠ 0 := (lt_of_lt_of_le one_pos ht).ne'
  have hTCastPos : (0 : ℝ) < t := lt_of_lt_of_le one_pos (by exact_mod_cast ht)
  have hu' : IsBoundedBy (t • u) (R : ℝ) := by
    have := NormEstimates.isBoundedBy_smul_of_ne_zero hu hScalarCondition
    rwa [mul_div_cancel₀ _ hTCastPos.ne'] at this
  have hd' : dist (t • y.Y X) (t • u) ≤ t * o := by
    rw [MetricCone.dist_smul_smul, dist_comm]
    exact mul_le_mul_of_nonneg_left hd hTCastPos.le
  have h1 := NormEstimates.dist_truncate_le_twice_dist (x := t • y.Y X) hu'
  have h2 := NormEstimates.dist_normalizeTrunc_le_dist_add_one R (t • y.Y X)
  linarith

theorem dist_trunc_scaled_partition_sum_le {w : ZeroEstimates.Setup2} {Γ₁ Γ₂ : Type} {X₁ : SampleDomain → Γ₁} {X₂ : SampleDomain → Γ₂} (h1 : Loc X₁) (h2 : Loc X₂)
    {T δ : ℝ} (hT : 1 ≤ T) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hn1 : norm2 (partitionValue w.A.toEquivariantModel X₁) ≤ T)
    (hn2 : norm2 (partitionValue w.A.toEquivariantModel X₂) ≤ T) (t : ℝ≥0) {R : ℕ}
    (hR : (t : ℝ) * (2 * (20 * T * (1 + Real.log (T / δ)))) ≤ R) :
    dist (LocalModels.normalizeTrunc R (t • partitionValue w.A.toEquivariantModel X₁ ⊞₂ t • partitionValue w.A.toEquivariantModel X₂))
      (t • partitionValue w.A.toEquivariantModel X₁ ⊞₂ t • partitionValue w.A.toEquivariantModel X₂) ≤ 4 * t * δ + 1 := by
  have hHXOneLeTSq : H X₁ ≤ T ^ 2 := by
    rw [← normFromZero_partitionElement_sq (W := w.A.toEquivariantModel) h1]
    exact pow_le_pow_left₀ (normOf_nonneg _) hn1 2
  have hHXTwoLeTSq : H X₂ ≤ T ^ 2 := by
    rw [← normFromZero_partitionElement_sq (W := w.A.toEquivariantModel) h2]
    exact pow_le_pow_left₀ (normOf_nonneg _) hn2 2
  obtain ⟨y₁, hy₁, hd₁, -⟩ := exists_rat_near_partition w.additionLawsExistIff h1 hT hδ hδ1 hHXOneLeTSq
  obtain ⟨y₂, hy₂, hd₂, -⟩ := exists_rat_near_partition w.additionLawsExistIff h2 hT hδ hδ1 hHXTwoLeTSq
  set x := t • partitionValue w.A.toEquivariantModel X₁ ⊞₂ t • partitionValue w.A.toEquivariantModel X₂ with hx
  have hScalarCondition : (0 : ℝ) ≤ t := t.2
  have hu : IsBoundedBy (t • y₁ ⊞₂ t • y₂) ((R : ℕ) : ℝ) :=
    ((hy₁.range.smul t).box (hy₂.range.smul t)).mono (by linarith)
  have hd : dist x (t • y₁ ⊞₂ t • y₂) ≤ 2 * t * δ := by
    have e := MetricCone.dist_box_eq_of_compatible (t • partitionValue w.A.toEquivariantModel X₁) (t • partitionValue w.A.toEquivariantModel X₂) (t • y₁) (t • y₂)
    rw [MetricCone.dist_smul_smul, MetricCone.dist_smul_smul, dist_comm (partitionValue w.A.toEquivariantModel X₁), dist_comm (partitionValue w.A.toEquivariantModel X₂)] at e
    have e1 := mul_le_mul_of_nonneg_left hd₁ hScalarCondition
    have e2 := mul_le_mul_of_nonneg_left hd₂ hScalarCondition
    linarith
  have h3 := NormEstimates.dist_truncate_le_twice_dist (x := x) hu
  have h4 := NormEstimates.dist_normalizeTrunc_le_dist_add_one R x
  rw [dist_comm]
  linarith

theorem log_card_box_le {σ : Type} [Fintype σ] [DecidableEq σ] {N : σ → ℕ} [∀ α, NeZero (N α)] {T : ℝ}
    (hT : 0 ≤ T) (hM : (Fintype.card σ : ℝ) ≤ T) (hN : ∀ α, Real.log (N α) ≤ T / 100) :
    Real.log (Fintype.card (Box N)) ≤ T ^ 2 := by
  have hcard : ((Fintype.card (Box N) : ℕ) : ℝ) = ∏ α, (N α : ℝ) := by
    simp only [WeightedStepFiberCompatibility.Box, Fintype.card_pi, ZMod.card]
    push_cast
    rfl
  rw [hcard, Real.log_prod (fun α _ => by exact_mod_cast NeZero.ne (N α))]
  have hsum : ∑ α, Real.log (N α) ≤ Fintype.card σ * (T / 100) := by
    have := Finset.sum_le_sum fun α (_ : α ∈ Finset.univ) => hN α
    simpa [Finset.sum_const, nsmul_eq_mul] using this
  nlinarith

end ZetaTheory.IsAdmissibleZeta.ScaledTruncationBounds
