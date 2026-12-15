/- Reading edition
Combines partition norm bounds, orthogonality of independent contributions, and band
energy estimates to bound the squared norm of a scaled gathered profile.
-/

module

public import P.Zeta.R.RefinedSetupPiecesAndOutputs
public import P.Zeta.C.CellBlockCombinatorics
public import P.Zeta.G.GatheredProfileGeometry
public import P.Zeta.F.FlatBoxSumMetricIdentities
public import P.ZeroEstimates.L.LogarithmicEnergyOfGridProfiles

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ZetaTheory.WeightedNormEstimates2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem partition_norm_sq_le_log_card {K : Type} [Field K] (W : EquivariantModel K) {Γ Δ : Type} [Fintype Γ] {V : SampleDomain → Γ} (hV : Uniform2 V)
    {Z : SampleDomain → Δ} (hDataZ : determinedBy Z V) : norm2 (partitionValue W Z) ^ 2 ≤ Real.log (Fintype.card Γ) := by
  rw [normFromZero_partitionElement_sq (hV.1.of_determined hDataZ)]
  exact (entropy_le_of_measurable hV.1 hDataZ).trans_eq hV.H

theorem norm_finset_box_sum_sq_eq_sum_sq (w : ZeroEstimates.Field.Quantitative2.Setup2 L) {ι : Type} [Fintype ι] [DecidableEq ι] {Γ : ι → Type}
    [∀ i, Fintype (Γ i)] {X : ∀ i, SampleDomain → Γ i} (hX : Uniform2 (fun o i => X i o)) (y : ι → w.W.M.F)
    (hy : ∀ i, InFixedPolar (y i)) (hf : ∀ i, Invariant2 (X i) (y i)) :
    norm2 (coneSum Finset.univ y) ^ 2 = ∑ i, norm2 (y i) ^ 2 := by
  have h := ZetaTheory.RealizationSystem.gram_finset_box_sum hX y y hy hy hf hf
  simpa only [inner_self] using h

theorem fixed_smul (w : ZeroEstimates.Field.Quantitative2.Setup2 L) {Δ : Type} {Z : SampleDomain → Δ} {x : w.W.M.F} (hx : Invariant2 Z x) (c : ℝ≥0) :
    Invariant2 Z (c • x) := by
  intro g hg
  rw [smul_comm, hx g hg]

theorem scaled_crossEnergy_self_le {g : ExtendedGridPoint} {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ht : g.IsBandConstant a) (hm : ∀ k, Measurable (a k))
    (c : ℝ≥0) (h1 : ∀ k μ, c * a k μ ≤ 1) : (c : ℝ) ^ 2 * crossEnergy n a a ≤ n * (g.K * g.η) := by
  have hb : g.IsBandConstant (fun k μ => c * a k μ) :=
    ⟨fun k i hi μ hμ μ' hμ' => by simp only [ht.1 k i hi μ hμ μ' hμ'], fun k μ hμ => by simp [ht.2 k μ hμ]⟩
  have h := selfPairing_le (n := n) hb h1 (fun k => (hm k).const_mul c)
  have he : crossEnergy n (fun k μ => c * a k μ) (fun k μ => c * a k μ) = (c : ℝ) ^ 2 * crossEnergy n a a := by
    unfold crossEnergy
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← integral_const_mul]
    congr 1
    funext μ
    push_cast
    ring
  linarith

theorem scaled_gather_norm_sq_le (E : ZeroDensityData2 L) (hc : 4 ≤ E.depth6) (hZT : E.Z ≤ E.sc.T) {m q : ℕ} [NeZero q] {s : ℝ}
    (hs : 0 < s) {v : ZeroDensityData2.WeightProfile L} (hon : GaloisWeightFamily.On2 E.g m (E.weight3 v)) (hm1 : 1 ≤ m) (hmn : m ≤ E.sc.n)
    (hAv : ∀ τ j k, (E.A : ℝ) * v τ j k ≤ s) (hBetaLe17 : E.g.β ≤ s) (hq : IsAdmissibleExtension E.w E.sc m q)
    {X : SampleDomain → ResidueVector E.w.D q} (hX : Uniform2 X) :
    norm2 (E.A • E.ℛ.evalOrZero (E.weight3 v) q X) ^ 2 ≤
      s ^ 2 * (Fintype.card (L ≃ₐ[ℚ] L) * m * Real.log E.Z + 1) := by
  have hWeightCondition : ShiftChainCondition E.w E.sc E.depth6 E.B m (E.weight3 v) := ⟨hm1, hmn, E.g, E.width_params_exist, E.hAdmit, hon⟩
  have h1 := ZetaTheory.RealizationSystem.abs_gram_gather_sub_profile_gram_le E.ℛ (by omega) (by omega) hWeightCondition hWeightCondition hq hX
  rw [inner_self] at h1
  have hAbsUpper := (abs_le.mp h1).2
  have hZPos : (0 : ℝ) < E.Z := by linarith [E.hundred_le]
  have hOneLeT : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.hundred_le_T
  have hANonneg : (0 : ℝ) ≤ E.A := (E.A).2
  have hKEtaLeLogZ : (E.g.K : ℝ) * E.g.η ≤ Real.log E.Z := (Real.le_log_iff_exp_le hZPos).2 E.scaled_bound_le
  have hASqWeightBound : (E.A : ℝ) ^ 2 * totalCrossEnergy m (E.weight3 v) (E.weight3 v) ≤
      s ^ 2 * (Fintype.card (L ≃ₐ[ℚ] L) * m * Real.log E.Z) := by
    unfold totalCrossEnergy
    rw [Finset.mul_sum]
    have hτ : ∀ τ : L ≃ₐ[ℚ] L, (E.A : ℝ) ^ 2 * crossEnergy m (E.weight3 v τ) (E.weight3 v τ) ≤
        s ^ 2 * (m * Real.log E.Z) := by
      intro τ
      set c : ℝ≥0 := E.A / s.toNNReal with hcEq
      have hCastCEq : (c : ℝ) = E.A / s := by
        rw [hcEq, NNReal.coe_div, Real.coe_toNNReal _ hs.le]
      have hle : ∀ k μ, c * E.weight3 v τ k μ ≤ 1 := by
        intro k μ
        rw [← NNReal.coe_le_coe, NNReal.coe_mul, hCastCEq, NNReal.coe_one, div_mul_eq_mul_div,
          div_le_one hs]
        by_cases hμ : ∃ j < E.index7, μ ∈ E.bandSet j
        · obtain ⟨j, hj, hMuAtJ⟩ := hμ
          rw [ZeroDensityData2.CellBlocks.weight_apply_of_mem_cell E v hj hMuAtJ]
          exact hAv τ j k
        · push_neg at hμ
          rw [ZeroDensityData2.CellBlocks.weight_eq_zero_of_not_mem E v hμ]
          simp [hs.le]
      have hg := scaled_crossEnergy_self_le (n := m) (hon τ).2.1 (hon τ).1.1 c hle
      rw [hCastCEq, div_pow] at hg
      have hSSqPos : (0 : ℝ) < s ^ 2 := by positivity
      have hMKEtaLeMLogZ : (m : ℝ) * (E.g.K * E.g.η) ≤ m * Real.log E.Z :=
        mul_le_mul_of_nonneg_left hKEtaLeLogZ (Nat.cast_nonneg _)
      have : (E.A : ℝ) ^ 2 * crossEnergy m (E.weight3 v τ) (E.weight3 v τ) ≤ s ^ 2 * (m * (E.g.K * E.g.η)) := by
        have := mul_le_mul_of_nonneg_left hg hSSqPos.le
        rw [div_mul_eq_mul_div, mul_div_assoc', mul_div_cancel_left₀ _ hSSqPos.ne'] at this
        linarith
      linarith [mul_le_mul_of_nonneg_left hMKEtaLeMLogZ hSSqPos.le]
    calc ∑ τ, (E.A : ℝ) ^ 2 * crossEnergy m (E.weight3 v τ) (E.weight3 v τ)
        ≤ ∑ automorphism2 : L ≃ₐ[ℚ] L, s ^ 2 * (m * Real.log E.Z) := Finset.sum_le_sum fun τ _ => hτ τ
      _ = s ^ 2 * (Fintype.card (L ≃ₐ[ℚ] L) * m * Real.log E.Z) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have hASqETSqLeSSq : (E.A : ℝ) ^ 2 * (E.sc.e * E.sc.T ^ 2) ≤ s ^ 2 := by
    have he : E.sc.e ≤ (E.sc.T ^ E.depth6)⁻¹ := E.width_params_exist.1.1.1
    have hBetaNonneg : 0 ≤ E.g.β := E.g.betaPos.le
    have hA : (E.A : ℝ) ≤ E.g.β * E.sc.T := by
      have : (E.A : ℝ) = max (E.g.β * E.Z) 0 := rfl
      rw [this]
      exact max_le (mul_le_mul_of_nonneg_left hZT hBetaNonneg) (by positivity)
    have hTFourLeTPow : E.sc.T ^ 4 ≤ E.sc.T ^ E.depth6 := pow_le_pow_right₀ hOneLeT hc
    have hTPowPos : (0 : ℝ) < E.sc.T ^ E.depth6 := by positivity
    have hETFourLeOne : E.sc.e * E.sc.T ^ 4 ≤ 1 := by
      calc E.sc.e * E.sc.T ^ 4 ≤ (E.sc.T ^ E.depth6)⁻¹ * E.sc.T ^ E.depth6 :=
            mul_le_mul he hTFourLeTPow (by positivity) (inv_nonneg.mpr hTPowPos.le)
        _ = 1 := inv_mul_cancel₀ hTPowPos.ne'
    have he0 : 0 ≤ E.sc.e := E.sc.tPowInvPos.le
    calc (E.A : ℝ) ^ 2 * (E.sc.e * E.sc.T ^ 2) ≤ (E.g.β * E.sc.T) ^ 2 * (E.sc.e * E.sc.T ^ 2) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hANonneg hA 2) (by positivity)
      _ = E.g.β ^ 2 * (E.sc.e * E.sc.T ^ 4) := by ring
      _ ≤ E.g.β ^ 2 * 1 := mul_le_mul_of_nonneg_left hETFourLeOne (by positivity)
      _ ≤ s ^ 2 := by rw [mul_one]; exact pow_le_pow_left₀ hBetaNonneg hBetaLe17 2
  rw [normOf_smul, mul_pow]
  have hA2 : (0 : ℝ) ≤ (E.A : ℝ) ^ 2 := by positivity
  have := mul_le_mul_of_nonneg_left hAbsUpper hA2
  nlinarith [this, hASqWeightBound, hASqETSqLeSSq]

theorem norm_box_le_add {X : Type*} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] (x y : X) :
    norm2 (x ⊞₂ y) ≤ norm2 x + norm2 y := by
  have h := normOf_box_sq x y
  have hi := (abs_le.mp (abs_inner_le_norm_mul_norm x y)).2
  nlinarith [normOf_nonneg (x ⊞₂ y), normOf_nonneg x, normOf_nonneg y]

end ZetaTheory.WeightedNormEstimates2

end
