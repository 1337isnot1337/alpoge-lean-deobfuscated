/- Reading edition
Proves that boundedness scales under scalar multiplication and that weighted stacked
families pulled back along balanced maps are filtered shifted, then assembles a filtered
bound for combined families.
-/

module

public import P.Zeta.F.FilterModuliAndGradedFamilies
public import P.Zeta.P.ProjectiveNodeLevels
public import P.ZeroEstimates.M.ModularCouplingsAndConeDistanceFormula
public import P.PrimeCoordinates.B.BoxAverageEnergyTransfer
public import P.PrimeCoordinates.F.FiltrationBoundsAndGaussianTruncation
public import P.PrimeCoordinates.R.RepresentsWithOppositeAlgebra

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Filter.FilteredShiftedBounds

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.Filter

private theorem isBoundedBy_smul {w : ZeroEstimates.Setup2} {u : w.A.M.F} {R : ℝ} (hu : IsBoundedBy u R) (t : ℝ≥0) :
    IsBoundedBy (t • u) (t * R) := by
  rcases eq_or_ne t 0 with ht | ht
  · subst ht
    rw [MetricCone.zero_smul2, NNReal.coe_zero, zero_mul]
    exact EventMeasure.isBoundedBy_zero
  · have hTPos2 : (0 : ℝ) < t := lt_of_le_of_ne t.2 (by exact_mod_cast ht.symm)
    obtain ⟨h1, h2⟩ := hu
    refine ⟨?_, fun a ha => ?_⟩
    · rw [Filtration2.smul_step_of_ne_zero ht, neg_div, mul_div_cancel_left₀ _ hTPos2.ne']
      exact h1
    · rw [Filtration2.smul_step_of_ne_zero ht]
      apply h2
      rw [gt_iff_lt, lt_div_iff₀ hTPos2, mul_comm]
      exact ha

private theorem filteredShifted_comap_stack {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {σ Γ : Type} [Fintype σ] [DecidableEq σ]
    [Fintype Γ] {Q : σ → ℕ} [∀ α, NeZero (Q α)] {st : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.VanishingWeights sc (Q α) (st α))
    (wt : σ → ℝ≥0) (M : ℝ≥0) (hwt : ∀ α, wt α ≤ M) (c : ℝ≥0) (g : Γ → ∀ α, ZMod (Q α)) (hg : isBalancedMap g) :
    TransferCertificate.HasUniformBoundedApproximation (StructuralData.smul c (TransferCertificate.comap2 g hg (StructuralData.stack fun α => StructuralData.smul (wt α) (J α).toRationalApproximantFamily.toStructuralData)))
      (c * (Fintype.card σ * M * sc.G)) (c * (Fintype.card σ * M * sc.e)) := by
  intro X hX
  have hG : 0 ≤ sc.G := by linarith [sc.hundred_le_T, sc.threshold_le_half]
  have hCompNondeg : Uniform2 fun o => g (X o) := TransferCertificate.nondegenerate_comp_balanced hg X hX
  have hCoordNondegGX : ∀ α, Uniform2 fun o => g (X o) α := ZeroEstimates.nondegenerate_component3 (X := fun α o => g (X o) α) hCompNondeg
  choose u hu hd using fun α => (J α).toRationalApproximantFamily.approx _ (hCoordNondegGX α)
  refine ⟨c • coneSum Finset.univ (fun α => wt α • u α), ?_, ?_⟩
  · have hWeightedBoxSum : IsBoundedBy (coneSum Finset.univ (fun α => wt α • u α)) (∑ α : σ, (wt α : ℝ) * sc.G) :=
      relation_finset_box_sum (r := fun x a => IsBoundedBy x a) EventMeasure.isBoundedBy_zero
        (fun x a y b hx hy => hx.box hy) (fun α _ => isBoundedBy_smul (hu α).range (wt α))
    have hsum : (∑ α : σ, (wt α : ℝ) * sc.G) ≤ Fintype.card σ * M * sc.G := by
      calc (∑ α : σ, (wt α : ℝ) * sc.G) ≤ ∑ _α : σ, (M : ℝ) * sc.G :=
            Finset.sum_le_sum fun α _ => mul_le_mul_of_nonneg_right (by exact_mod_cast hwt α) hG
        _ = Fintype.card σ * M * sc.G := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    have hWeightedSumNonneg : 0 ≤ (∑ α : σ, (wt α : ℝ) * sc.G) :=
      Finset.sum_nonneg fun α _ => mul_nonneg (wt α).2 hG
    refine (isBoundedBy_smul hWeightedBoxSum c).mono ?_
    exact mul_le_mul_of_nonneg_left hsum c.2
  · change dist (c • coneSum Finset.univ (fun α => wt α • u α))
      (c • coneSum Finset.univ (fun α => wt α • (J α).Y fun o => g (X o) α)) ≤ _
    rw [MetricCone.dist_smul_smul2]
    refine mul_le_mul_of_nonneg_left ?_ c.2
    calc dist (coneSum Finset.univ (fun α => wt α • u α)) (coneSum Finset.univ (fun α => wt α • (J α).Y fun o => g (X o) α))
        ≤ ∑ α : σ, dist (wt α • u α) (wt α • (J α).Y fun o => g (X o) α) := dist_finset_box_sum_le_sum_dist _ _ _
      _ = ∑ α : σ, (wt α : ℝ) * dist (u α) ((J α).Y fun o => g (X o) α) := by
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [MetricCone.dist_smul_smul2]
      _ ≤ ∑ _α : σ, (M : ℝ) * sc.e := Finset.sum_le_sum fun α _ =>
          mul_le_mul (by exact_mod_cast hwt α) (hd α) dist_nonneg M.2
      _ = Fintype.card σ * M * sc.e := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring


theorem exists_filtered_shifted_family : ∃ c : ℕ, ∀ (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), ScaleBounds7 c sc g →
    ∀ Θ : ℝ, 100 ≤ Θ → Θ ^ c ≤ sc.T →
    ∀ κ m : ℕ, 1 ≤ m → (m : ℝ) ≤ Θ → (κ : ℝ) ≤ Θ →
    ∀ (ϖ : ℝ≥0) (R : ℕ), sc.T ≤ ϖ → (ϖ : ℝ) * sc.G ^ 2 ≤ R →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)] (a : ℕ → ℝ → ℝ≥0) (J : ∀ i, w.VanishingWeights sc (Q i) a) (v : IntegralProjectivePoint),
      TransferCertificate.HasUniformBoundedApproximation (StructuralData.smul (nodeWeight v) (placeModFamily (κ := κ) J v)) (R / ϖ) (PrimePowerApproximation.lowDigitSum sc 2) := by
  refine ⟨4, ?_⟩
  intro w sc g hE Θ hΘ hThetaLeT κ m hm hMLeTheta hKappaLe ϖ R hTLeWeight hR Q _ a J v
  have hT : 100 ≤ sc.T := sc.hundred_le_T
  have hTLeG : sc.T ≤ sc.G := sc.threshold_le_half
  have he : sc.e ≤ (sc.T ^ 4)⁻¹ := hE.width_params_exist.1.1
  have he0 : 0 < sc.e := sc.tPowInvPos
  set K : ℝ := 4 * ((κ * (m + 1) : ℕ) * (m : ℝ)) with hK
  have hKLeT : K ≤ sc.T := by
    have hm1 : ((m + 1 : ℕ) : ℝ) ≤ 2 * Θ := by push_cast; linarith
    have hKappaNonneg : (0 : ℝ) ≤ κ := Nat.cast_nonneg _
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    have h1 : K ≤ 4 * (Θ * (2 * Θ) * Θ) := by
      rw [hK]; push_cast
      have := mul_le_mul hKappaLe (by push_cast at hm1; exact hm1) (by positivity) (by linarith)
      have := mul_le_mul this hMLeTheta hm0 (by positivity)
      nlinarith
    have h2 : 4 * (Θ * (2 * Θ) * Θ) ≤ Θ ^ 4 := by
      have h3 : 0 ≤ Θ ^ 3 := by positivity
      calc 4 * (Θ * (2 * Θ) * Θ) = Θ ^ 3 * 8 := by ring
        _ ≤ Θ ^ 3 * Θ := mul_le_mul_of_nonneg_left (by linarith) h3
        _ = Θ ^ 4 := by ring
    linarith
  have hValLeFour : (nodeWeight v : ℝ) ≤ 4 := by cases v <;> norm_num [nodeWeight]
  have hWeightNonneg : (0 : ℝ) ≤ nodeWeight v := (nodeWeight v).2
  have hwt : ∀ α : CoordIndex2 κ m, (m : ℝ≥0) - (α.2 : ℕ) ≤ (m : ℝ≥0) := fun α => tsub_le_self
  have hcard : (Fintype.card (CoordIndex2 κ m) : ℝ) = ((κ * (m + 1) : ℕ) : ℝ) := by
    simp [CoordIndex2, Fintype.card_prod, Fintype.card_fin]
  have key : TransferCertificate.HasUniformBoundedApproximation (StructuralData.smul (nodeWeight v) (placeModFamily (κ := κ) J v))
      (nodeWeight v * (Fintype.card (CoordIndex2 κ m) * (m : ℝ≥0) * sc.G)) (nodeWeight v * (Fintype.card (CoordIndex2 κ m) * (m : ℝ≥0) * sc.e)) := by
    cases v with
    | none =>
      exact filteredShifted_comap_stack (Γ := ResidueBox (κ := κ) Q) (fun α : CoordIndex2 κ m => J (Fin.rev α.2)) _ _ hwt _ revModVector
        (is_balanced_map_of_bijective revModVector_bijective)
    | some b =>
      exact filteredShifted_comap_stack (Γ := ResidueBox (κ := κ) Q) (fun α : CoordIndex2 κ m => J α.2) _ _ hwt _ (binomialShift b)
        (is_balanced_map_of_bijective (binomial_shear_bijective b))
  have hVarpiPos : (0 : ℝ) < ϖ := by linarith
  have hGNonneg : 0 ≤ sc.G := by linarith
  have hR' : nodeWeight v * (Fintype.card (CoordIndex2 κ m) * (m : ℝ≥0) * sc.G) ≤ (R : ℝ) / ϖ := by
    rw [hcard, le_div_iff₀ hVarpiPos]
    have h1 : (nodeWeight v : ℝ) * (((κ * (m + 1) : ℕ) : ℝ) * ((m : ℝ≥0) : ℝ) * sc.G) ≤ K * sc.G := by
      rw [hK]; push_cast
      have : (0:ℝ) ≤ (κ : ℝ) * (m + 1) * m * sc.G := by positivity
      nlinarith
    have h2 : K * sc.G ≤ sc.G * sc.G := mul_le_mul_of_nonneg_right (hKLeT.trans hTLeG) hGNonneg
    have h3 : sc.G * sc.G * ϖ ≤ R := by nlinarith
    have h4 : 0 ≤ (nodeWeight v : ℝ) * (((κ * (m + 1) : ℕ) : ℝ) * ((m : ℝ≥0) : ℝ) * sc.G) := by positivity
    nlinarith
  have hWeightedErrorLeDigitSum : nodeWeight v * (Fintype.card (CoordIndex2 κ m) * (m : ℝ≥0) * sc.e) ≤ PrimePowerApproximation.lowDigitSum sc 2 := by
    rw [hcard]
    have h1 : (nodeWeight v : ℝ) * (((κ * (m + 1) : ℕ) : ℝ) * ((m : ℝ≥0) : ℝ) * sc.e) ≤ K * sc.e := by
      rw [hK]; push_cast
      have : (0:ℝ) ≤ (κ : ℝ) * (m + 1) * m * sc.e := by positivity
      nlinarith
    have hTPos : 0 < sc.T := by linarith
    have h2 : K * sc.e ≤ sc.T * (sc.T ^ 4)⁻¹ :=
      mul_le_mul hKLeT he he0.le hTPos.le
    have h3 : sc.T * (sc.T ^ 4)⁻¹ = sc.T ^ (-(3 : ℝ)) := by
      rw [Real.rpow_neg hTPos.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      field_simp
    have h4 : sc.T ^ (-(3 : ℝ)) ≤ PrimePowerApproximation.lowDigitSum sc 2 := by
      unfold PrimePowerApproximation.lowDigitSum
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    linarith
  intro X hX
  obtain ⟨u, hu, hd⟩ := key X hX
  exact ⟨u, hu.mono hR', hd.trans hWeightedErrorLeDigitSum⟩

end ZetaTheory.Filter.FilteredShiftedBounds
