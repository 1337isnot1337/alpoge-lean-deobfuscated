/- Reading edition
Uses band approximants and harmonic balance to establish the shifted filtration condition
for the reweighted family at every radius at least G⁵.
-/

module
public import P.Zeta.R.ReweightedShearedBoxFamily
public import P.Zeta.O.OppositeCellStability
public import P.Zeta.B.BalancedStackFilteredShift
public import P.ZeroEstimates.P.PartitionPathApproximationBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.IsAdmissibleZeta.ReweightedFamilyShift

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.IsAdmissibleZeta

theorem reweighted_family_shifted_of_large_rad (hS : BandApproximantExists) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), ScaleConditions2 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl Rest σ : Type} [Fintype Pl] [Fintype Rest] [Fintype σ] [DecidableEq σ] (e : PairDecomposition Pl Rest σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      LevelInductionData c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.VanishingWeights sc (Q α) (st α)) (u : ℤ), (|u| : ℝ) ≤ H → ∀ ρ : ℝ, sc.G ^ 5 ≤ ρ →
      TransferCertificate.HasUniformBoundedApproximation (GradedFamilies2.reweightedShearedFamily e (fun α => (J α).toRationalApproximantFamily.toStructuralData) u N) ρ (sc.T ^ c₁)⁻¹ := by
  refine ⟨c₁ + 4, fun c hc w sc g hBalance hG Pl Rest σ _ _ _ _ e st m l L q₀ N Q _ _ H hHSpec J u hu ρ hρ => ?_⟩
  intro X hX
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hTLeG : sc.T ≤ sc.G := sc.threshold_le_half
  have hOneLeT : (1 : ℝ) ≤ sc.T := by linarith
  have hTPos : (0 : ℝ) < sc.T := by linarith
  have hcard : (Fintype.card σ : ℝ) ≤ sc.T := by
    refine hHSpec.card_le.trans ?_
    calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
      _ = sc.T := Real.rpow_one _
  have hV : Uniform2 fun o => liftAdd (X o).1 (X o).2 := TransferCertificate.nondegenerate_comp_balanced shiftAdd_isBalanced X hX
  have hB : Uniform2 fun o => (X o).1 := TransferCertificate.nondegenerate_comp_balanced TransferCertificate.fst_isBalanced X hX
  set R₀ : ℕ := ⌈(Fintype.card σ : ℝ) * (sc.G + 2)⌉₊ with hRZeroEq
  have hR₀ : (Fintype.card σ : ℝ) * (((1 : ℝ≥0) : ℝ) * sc.G + 2) ≤ R₀ := by
    simpa using Nat.le_ceil ((Fintype.card σ : ℝ) * (sc.G + 2))
  obtain ⟨u₁, hu₁, hd₁⟩ := ZetaTheory.WeightedStepFiberCompatibility.BalancedStackShift.balanced_comap_stack_filtered_shift J (e.shearMatrix u) (e.shear_matrix_balanced u) one_pos hR₀
    _ hV
  set e₂ : ℝ := (sc.T ^ (c₁ + 1))⁻¹ with heTwoDef
  have he₂ : 0 < e₂ := by positivity
  have hETwoLeOne : e₂ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hOneLeT)
  have hHeightLe : AuxiliaryTheory.PrimeCoordinates.H (fun o => (X o).1) ≤ sc.T ^ 2 := by
    rw [Uniform2.H hB, Fintype.card_pi]
    simp only [ZMod.card]
    rw [Nat.cast_prod, Real.log_prod (fun α _ => by exact_mod_cast NeZero.ne (Q α))]
    calc ∑ α, Real.log (Q α) ≤ ∑ _α : σ, sc.T / 100 := Finset.sum_le_sum fun α _ => hHSpec.hLogQLe6 α
      _ = Fintype.card σ * (sc.T / 100) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ sc.T * sc.T := by nlinarith
      _ = sc.T ^ 2 := by ring
  obtain ⟨hUFirst, hu₂, hd₂⟩ := ZeroEstimates.pathApprox_partitionElement w hB.1 hOneLeT he₂ hETwoLeOne hHeightLe
  have hβ : sc.T ^ c ≤ g.β := hBalance.2.2.2.1
  have hOneLeBeta : 1 ≤ g.β := (one_le_pow₀ hOneLeT).trans hβ
  have hTPowLeG : sc.T ^ c ≤ sc.G :=
    (pow_le_pow_left₀ hTPos.le (by nlinarith) c).trans hG
  have hTPowLeGBig : sc.T ^ (c₁ + 4) ≤ sc.G := (pow_le_pow_right₀ hOneLeT (by omega)).trans hTPowLeG
  have hTPowPos : 0 < sc.T ^ (c₁ + 1) := by positivity
  have hTInvLe : sc.T⁻¹ ≤ 1 / 100 := by
    rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hT
  refine ⟨u₁ ⊞₂ hUFirst, ?_, ?_⟩
  · have hGNonneg : 0 ≤ sc.G := by linarith
    have hR0Bound3 : (R₀ : ℝ) ≤ Fintype.card σ * (sc.G + 2) + 1 :=
      (Nat.ceil_lt_add_one (mul_nonneg (Nat.cast_nonneg _) (by linarith))).le
    have hRatioEq : 10 * sc.T ^ 2 / e₂ = 10 * sc.T ^ (c₁ + 3) := by
      rw [heTwoDef, div_inv_eq_mul]; ring
    have hTPowLeGDiv : 10 * sc.T ^ (c₁ + 3) ≤ sc.G / 10 := by
      have : sc.T ^ (c₁ + 4) =     sc.T * sc.T ^ (c₁ + 3) := by ring
      have h0 : 0 ≤ sc.T ^ (c₁     + 3) := by positivity
      nlinarith
    have hCardMulLe : (Fintype.card σ : ℝ) * (sc.G + 2) ≤ sc.G * (sc.G + 2) :=
      mul_le_mul_of_nonneg_right   (hcard.trans hTLeG) (by linarith)
    have hGPowLe : sc.G ^ 2 * 100 ^ 3 ≤ sc.G ^ 5 := by
      have : (100 : ℝ) ^ 3 ≤ sc.G  ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
      have h2 : 0 ≤ sc.G ^ 2 :=    by positivity
      nlinarith
    refine AuxiliaryTheory.PrimeCoordinates.IsBoundedBy.mono (hu₁.box hu₂.range) ?_
    rw [hRatioEq, NNReal.coe_one, div_one]
    nlinarith
  · have hY : (GradedFamilies2.reweightedShearedFamily e (fun α => (J α).toRationalApproximantFamily.toStructuralData) u N).Y X =
        (shearedFamily e (fun α => (J α).toRationalApproximantFamily.toStructuralData) u).Y (fun o => liftAdd (X o).1 (X o).2) ⊞₂
          partitionValue w.A.toEquivariantModel (fun o => (X o).1) := by
      show _ ⊞₂ (1 : ℝ≥0) • _ = _
      rw [one_smul]
      rfl
    rw [hY]
    refine (AuxiliaryTheory.MetricCone.dist_box_eq_of_compatible _ _ _ _).trans ?_
    have hDistLe : dist u₁ ((shearedFamily e (fun α => (J α).toRationalApproximantFamily.toStructuralData) u).Y (fun o => liftAdd (X o).1 (X o).2)) ≤
        Fintype.card σ * sc.e := hd₁
    have hELeInv : sc.e ≤ (sc.T ^ (c₁ + 4))⁻¹ :=
      hBalance.1.1.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ hOneLeT (by omega)))
    have hsplit : (sc.T ^ (c₁ + 4))⁻¹ = (sc.T ^ (c₁ + 1))⁻¹ * sc.T⁻¹ * sc.T⁻¹ * sc.T⁻¹ := by
      rw [show c₁ + 4 = c₁ + 1 + 1 + 1 + 1 by omega, pow_succ, pow_succ, pow_succ, mul_inv, mul_inv, mul_inv]
    have hInvSplit : (sc.T ^ (c₁ + 1))⁻¹ = (sc.T ^ c₁)⁻¹ * sc.T⁻¹ := by rw [pow_succ, mul_inv]
    have hTMulInv : sc.T * sc.T⁻¹ = 1 := mul_inv_cancel₀ hTPos.ne'
    have hA : 0 ≤ (sc.T ^ c₁)⁻¹ := by positivity
    have hTInvNonneg : 0 ≤ sc.T⁻¹ := by positivity
    have h1 : (Fintype.card σ : ℝ) * sc.e ≤ sc.T * (sc.T ^ (c₁ + 4))⁻¹ :=
      mul_le_mul hcard hELeInv sc.tPowInvPos.le hTPos.le
    rw [hsplit, hInvSplit] at h1
    rw [heTwoDef, hInvSplit] at hd₂
    have h3 : sc.T * ((sc.T ^ c₁)⁻¹ * sc.T⁻¹ * sc.T⁻¹ * sc.T⁻¹ * sc.T⁻¹) =
        (sc.T ^ c₁)⁻¹ * sc.T⁻¹ * sc.T⁻¹ * sc.T⁻¹ := by
      rw [show sc.T * ((sc.T ^ c₁)⁻¹ * sc.T⁻¹ * sc.T⁻¹ * sc.T⁻¹ * sc.T⁻¹) =
        (sc.T * sc.T⁻¹) * ((sc.T ^ c₁)⁻¹ * sc.T⁻¹ * sc.T⁻¹ * sc.T⁻¹) by ring, hTMulInv, one_mul]
    rw [h3] at h1
    have hInvMulLe2 : (sc.T ^ c₁)⁻¹ * sc.T⁻¹ ≤ (sc.T ^ c₁)⁻¹ * (1 / 100) := mul_le_mul_of_nonneg_left hTInvLe hA
    have hInvMulLe : (sc.T ^ c₁)⁻¹ * sc.T⁻¹ * sc.T⁻¹ * sc.T⁻¹ ≤ (sc.T ^ c₁)⁻¹ * sc.T⁻¹ := by
      have hInvSqLe : sc.T⁻¹ * sc.T⁻¹ ≤ 1 := by nlinarith
      have : 0 ≤ (sc.T ^ c₁)⁻¹ * sc.T⁻¹ := mul_nonneg hA hTInvNonneg
      calc (sc.T ^ c₁)⁻¹ * sc.T⁻¹ * sc.T⁻¹ * sc.T⁻¹ = ((sc.T ^ c₁)⁻¹ * sc.T⁻¹) * (sc.T⁻¹ * sc.T⁻¹) := by ring
        _ ≤ ((sc.T ^ c₁)⁻¹ * sc.T⁻¹) * 1 := mul_le_mul_of_nonneg_left hInvSqLe this
        _ = _ := mul_one _
    linarith

end ZetaTheory.IsAdmissibleZeta.ReweightedFamilyShift
