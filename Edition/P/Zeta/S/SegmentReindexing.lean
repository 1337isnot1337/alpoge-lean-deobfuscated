/- Reading edition
Defines a reindexing equivalence for segment outputs and proves weight bounds for shifted
weight systems, including nonnegativity, exp(topIndex·η) ≤ 2, and a summation identity for
thresholded families.
-/

module
public import P.Zeta.W.WideProfileSupportAndWeightIdentities
public import P.Zeta.S.SegmentOutputIndexing
public import P.Zeta.S.ShiftedProfileStageDefinitions
public import P.Zeta.S.ShiftedWeightStageConstruction
public import P.Zeta.S.SharedIntervalParameterMonotonicity
public import P.Zeta.D.DyadicLayerWeightAndEnergyBounds
public import P.Zeta.E.ExponentialStepWeightIdentities

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SieveParams.Sieve.SegmentReindex

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.SieveParams.IntegralDifferentialLift ZetaTheory.SieveParams.towerOutputBound

variable {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}

def segmentReindexEquiv (β : ℝ) (r h₀ N₂ : ℕ) (Φ : Type) :
    (Fin (IndexSize.segmentCount β r h₀) × (Φ × Fin N₂)) × Fin (r + 1) ≃ (GridParameters Φ β r × Fin N₂) × Fin (2 ^ h₀) where
  toFun a := ((((a.1.2.1, Fin.rev a.2), (IndexSize.segmentIndexEquiv β r h₀ a.1.1).1), a.1.2.2), (IndexSize.segmentIndexEquiv β r h₀ a.1.1).2)
  invFun x := (((IndexSize.segmentIndexEquiv β r h₀).symm (x.1.1.2, x.2), (x.1.1.1.1, x.1.2)), Fin.rev x.1.1.1.2)
  left_inv a := by
    obtain ⟨⟨t, φ, n⟩, s⟩ := a
    simp
  right_inv x := by
    obtain ⟨⟨⟨⟨φ, i⟩, l⟩, n⟩, lv⟩ := x
    simp

theorem threshold_shifted_unit_eq (hN : ParameterSet h η β r k₀) {h₀ N₂ : ℕ}
    (a : (Fin (IndexSize.segmentCount β r h₀) × (Φ × Fin N₂)) × Fin (r + 1)) :
    binaryDyadicLayers h₀ (fun p : GridParameters Φ β r × Fin N₂ => shiftedUnitFamily (β := β) h η p.1) (segmentReindexEquiv β r h₀ N₂ Φ a) =
      MatrixExpBound.shiftedWeightSystem r (fun t : Fin (IndexSize.segmentCount β r h₀) × (Φ × Fin N₂) => IndexSize.segmentOutput η β r h₀ t.1) a := by
  obtain ⟨⟨t, φ, n⟩, s⟩ := a
  show binaryDyadicLayers h₀ (shiftedUnitFamily (Φ := Φ) (β := β) (r := r) h η)
      (((φ, Fin.rev s), (IndexSize.segmentIndexEquiv β r h₀ t).1), (IndexSize.segmentIndexEquiv β r h₀ t).2) = _
  rw [binary_wide_unit_profile_formula hN φ (Fin.rev s) (IndexSize.segmentIndexEquiv β r h₀ t).1 (IndexSize.segmentIndexEquiv β r h₀ t).2]
  unfold MatrixExpBound.shiftedWeightSystem MatrixExpBound.shiftedProfile3 IndexSize.segmentOutput
  congr 1
  funext k
  have hs := s.isLt
  simp only [Prod.mk.eta, Fin.val_rev]
  omega

theorem exp_topScaleIndex_mul_le_two {η : ℝ} (hη : 0 < η) (hEtaLe : η ≤ 1 / 20) :
    Real.exp ((MatrixExpBound.topScaleIndex η : ℝ) * η) ≤ 2 := by
  have h1 : ((MatrixExpBound.topScaleIndex η : ℤ) : ℝ) < Real.log 1.8 / η + 1 := by
    unfold MatrixExpBound.topScaleIndex
    exact Int.ceil_lt_add_one _
  have h2 : (MatrixExpBound.topScaleIndex η : ℝ) * η < Real.log 1.8 + η := by
    have := mul_lt_mul_of_pos_right h1 hη
    rwa [add_mul, div_mul_cancel₀ _ hη.ne', one_mul] at this
  have h3 : Real.exp η < 1 / (1 - η) := Real.exp_bound_div_one_sub_of_interval' hη (by linarith)
  have h4 : 1 / (1 - η) ≤ 20 / 19 := by
    rw [div_le_iff₀ (by linarith : (0 : ℝ) < 1 - η)]
    linarith
  have h5 : Real.exp ((MatrixExpBound.topScaleIndex η : ℝ) * η) ≤ 1.8 * Real.exp η := by
    calc Real.exp ((MatrixExpBound.topScaleIndex η : ℝ) * η) ≤ Real.exp (Real.log 1.8 + η) := Real.exp_le_exp.2 h2.le
      _ = 1.8 * Real.exp η := by rw [Real.exp_add, Real.exp_log (by norm_num)]
  have hConstEq : (1.8 : ℝ) = 9 / 5 := by norm_num
  rw [hConstEq] at h5
  linarith

theorem exp_step_diff_nonneg {η : ℝ} (hη : 0 < η) (k : ℤ) : 0 ≤ Real.exp ((k + 1) * η) - Real.exp (k * η) :=
  sub_nonneg.2 (Real.exp_le_exp.2 (by linarith))

theorem wt_nonneg3 (P : WeightSystem) {η : ℝ} (hη : 0 < η) (m : ℕ) (k₁ : ℤ) : 0 ≤ WeightSystem.wt P η m 0 k₁ :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun k _ => mul_nonneg (P _ k).2 (exp_step_diff_nonneg hη k)

theorem wt_top_le_of_le_one {P : WeightSystem} (hP : ∀ j k, P j k ≤ 1) {η : ℝ} (hη : 0 < η) (hEtaLe : η ≤ 1 / 20) (m : ℕ) :
    WeightSystem.wt P η m 0 (MatrixExpBound.topScaleIndex η) ≤ m := by
  have hK : (0 : ℤ) ≤ MatrixExpBound.topScaleIndex η := by
    unfold MatrixExpBound.topScaleIndex
    exact Int.ceil_nonneg (div_nonneg (Real.log_nonneg (by norm_num)) hη.le)
  have h1 : WeightSystem.wt P η m 0 (MatrixExpBound.topScaleIndex η) ≤ ∑ _j ∈ Finset.range m, ∑ k ∈ Finset.Ico (0 : ℤ) (MatrixExpBound.topScaleIndex η),
      (Real.exp ((k + 1) * η) - Real.exp (k * η)) := by
    unfold WeightSystem.wt
    refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
    have h' : (P j k : ℝ) ≤ 1 := by exact_mod_cast hP j k
    exact mul_le_of_le_one_left (exp_step_diff_nonneg hη k) h'
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, GridApproximation.degree_add_sum_filtration_defect_le.ProjectionDecomposition.sum_exp_increments_telescope η _ hK] at h1
  have h2 := exp_topScaleIndex_mul_le_two hη hEtaLe
  nlinarith [mul_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
    (by linarith : (0 : ℝ) ≤ 2 - Real.exp ((MatrixExpBound.topScaleIndex η : ℝ) * η))]

theorem expansion_of_reindexed (hN : ParameterSet h η β r k₀) {h₀ N₂ e : ℕ} {D R o ε : ℝ}
    (s : HasLocalProductExpansion w sc h η (binaryDyadicLayers h₀ fun p : GridParameters Φ β r × Fin N₂ => shiftedUnitFamily (β := β) h η p.1) (fun _ => 2 ^ e) D R o ε) :
    Nonempty (HasLocalProductExpansion w sc h η (MatrixExpBound.shiftedWeightSystem r fun t : Fin (IndexSize.segmentCount β r h₀) × (Φ × Fin N₂) => IndexSize.segmentOutput η β r h₀ t.1)
      (fun _ => 2 ^ e) D R o ε) := by
  obtain ⟨s', -⟩ := reindex_expansion_with_dominance (segmentReindexEquiv β r h₀ N₂ Φ) s
  obtain ⟨s'', -⟩ := HasLocalProductExpansion.congr_weights_preserving_y (funext fun a => threshold_shifted_unit_eq hN a) s'
  exact ⟨s''⟩

theorem shiftedWeight_bounds (hN : ParameterSet h η β r k₀) {h₀ N₂ : ℕ} (α : (Fin (IndexSize.segmentCount β r h₀) × (Φ × Fin N₂)) × Fin (r + 1)) :
    (MatrixExpBound.shiftedWeightSystem r (fun t : Fin (IndexSize.segmentCount β r h₀) × (Φ × Fin N₂) => IndexSize.segmentOutput η β r h₀ t.1) α).withinBounds r 0
        (MatrixExpBound.topScaleIndex η) ∧
      0 ≤ WeightSystem.wt (MatrixExpBound.shiftedWeightSystem r (fun t : Fin (IndexSize.segmentCount β r h₀) × (Φ × Fin N₂) => IndexSize.segmentOutput η β r h₀ t.1) α) η r 0
        (MatrixExpBound.topScaleIndex η) ∧
      WeightSystem.wt (MatrixExpBound.shiftedWeightSystem r (fun t : Fin (IndexSize.segmentCount β r h₀) × (Φ × Fin N₂) => IndexSize.segmentOutput η β r h₀ t.1) α) η r 0
        (MatrixExpBound.topScaleIndex η) ≤ r := by
  have hη := hN.etaPos
  have hEtaLe : η ≤ 1 / 20 := by
    have := hN.etaLe
    have := hN.beta_le_one_twentieth
    linarith
  have hWithinBounds2 : (MatrixExpBound.shiftedWeightSystem r (fun t : Fin (IndexSize.segmentCount β r h₀) × (Φ × Fin N₂) => IndexSize.segmentOutput η β r h₀ t.1) α).withinBounds r 0
      (MatrixExpBound.topScaleIndex η) := by
    have h := binaryDyadicLayers_withinBounds h₀ (P := fun p : GridParameters Φ β r × Fin N₂ => shiftedUnitFamily (β := β) h η p.1)
      (fun p => wide_unit_profile_withinBounds hN p.1) (segmentReindexEquiv β r h₀ N₂ Φ α)
    rwa [threshold_shifted_unit_eq hN α] at h
  exact ⟨hWithinBounds2, wt_nonneg3 _ hη r _, wt_top_le_of_le_one hWithinBounds2.2.1 hη hEtaLe r⟩

theorem two_pow_mul_sum_wt_eq (hN : ParameterSet h η β r k₀) {h₀ N₂ : ℕ} :
    (2 : ℝ) ^ h₀ * ∑ p : GridParameters Φ β r × Fin N₂, WeightSystem.wt (shiftedUnitFamily (β := β) h η p.1) η r 0 (MatrixExpBound.topScaleIndex η) ≤
      ∑ α : (Fin (IndexSize.segmentCount β r h₀) × (Φ × Fin N₂)) × Fin (r + 1),
          WeightSystem.wt (MatrixExpBound.shiftedWeightSystem r (fun t : Fin (IndexSize.segmentCount β r h₀) × (Φ × Fin N₂) => IndexSize.segmentOutput η β r h₀ t.1) α) η r 0
            (MatrixExpBound.topScaleIndex η) +
        r * Fintype.card (GridParameters Φ β r × Fin N₂) := by
  have hη := hN.etaPos
  have hEtaLe : η ≤ 1 / 20 := by
    have := hN.etaLe
    have := hN.beta_le_one_twentieth
    linarith
  have hK : (0 : ℤ) ≤ MatrixExpBound.topScaleIndex η := by
    unfold MatrixExpBound.topScaleIndex
    exact Int.ceil_nonneg (div_nonneg (Real.log_nonneg (by norm_num)) hη.le)
  have hE := exp_topScaleIndex_mul_le_two hη hEtaLe
  have hWithinBounds : ∀ p : GridParameters Φ β r × Fin N₂, (shiftedUnitFamily (β := β) h η p.1).withinBounds r 0 (MatrixExpBound.topScaleIndex η) :=
    fun p => wide_unit_profile_withinBounds hN p.1
  have hP1 : ∀ p : GridParameters Φ β r × Fin N₂, ∀ j k, shiftedUnitFamily (β := β) h η p.1 j k ≤ 1 := fun p => (hWithinBounds p).2.1
  have hWeightLe : ∀ p : GridParameters Φ β r × Fin N₂, (2 : ℝ) ^ h₀ * WeightSystem.wt (shiftedUnitFamily (β := β) h η p.1) η r 0 (MatrixExpBound.topScaleIndex η) ≤
      ∑ l : Fin (2 ^ h₀), WeightSystem.wt (binaryDyadicLayers h₀ (fun p : GridParameters Φ β r × Fin N₂ => shiftedUnitFamily (β := β) h η p.1) (p, l)) η r 0
        (MatrixExpBound.topScaleIndex η) + r := by
    intro p
    have h1 := sum_dyadicLayers_wt_eq h₀ (m := r) (k₀ := 0) (k₁ := MatrixExpBound.topScaleIndex η)
      (P := fun p : GridParameters Φ β r × Fin N₂ => shiftedUnitFamily (β := β) h η p.1) hP1 η p
    have h2 := dyadic_weight_rounding_loss_le h₀ (P := fun p : GridParameters Φ β r × Fin N₂ => shiftedUnitFamily (β := β) h η p.1)
      hWithinBounds hη.le hK p
    simp only [Int.cast_zero, zero_mul, Real.exp_zero] at h2
    try dsimp only at h1 h2
    have h3 := mul_le_mul_of_nonneg_left (by linarith : Real.exp ((MatrixExpBound.topScaleIndex η : ℝ) * η) - 1 ≤ 1)
      (Nat.cast_nonneg r : (0 : ℝ) ≤ r)
    linarith
  have hsum := Finset.sum_le_sum fun p (_ : p ∈ Finset.univ) => hWeightLe p
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  have e1 : ∑ x : (GridParameters Φ β r × Fin N₂) × Fin (2 ^ h₀),
        WeightSystem.wt (binaryDyadicLayers h₀ (fun p : GridParameters Φ β r × Fin N₂ => shiftedUnitFamily (β := β) h η p.1) x) η r 0 (MatrixExpBound.topScaleIndex η) =
      ∑ p : GridParameters Φ β r × Fin N₂, ∑ l : Fin (2 ^ h₀),
        WeightSystem.wt (binaryDyadicLayers h₀ (fun p : GridParameters Φ β r × Fin N₂ => shiftedUnitFamily (β := β) h η p.1) (p, l)) η r 0 (MatrixExpBound.topScaleIndex η) :=
    Fintype.sum_prod_type _
  have e2 : ∑ a : (Fin (IndexSize.segmentCount β r h₀) × (Φ × Fin N₂)) × Fin (r + 1),
        WeightSystem.wt (binaryDyadicLayers h₀ (fun p : GridParameters Φ β r × Fin N₂ => shiftedUnitFamily (β := β) h η p.1) (segmentReindexEquiv β r h₀ N₂ Φ a)) η r 0
          (MatrixExpBound.topScaleIndex η) =
      ∑ x : (GridParameters Φ β r × Fin N₂) × Fin (2 ^ h₀),
        WeightSystem.wt (binaryDyadicLayers h₀ (fun p : GridParameters Φ β r × Fin N₂ => shiftedUnitFamily (β := β) h η p.1) x) η r 0 (MatrixExpBound.topScaleIndex η) :=
    Equiv.sum_comp (segmentReindexEquiv β r h₀ N₂ Φ)
      (fun x => WeightSystem.wt (binaryDyadicLayers h₀ (fun p : GridParameters Φ β r × Fin N₂ => shiftedUnitFamily (β := β) h η p.1) x) η r 0 (MatrixExpBound.topScaleIndex η))
  have hSumEq : ∑ a : (Fin (IndexSize.segmentCount β r h₀) × (Φ × Fin N₂)) × Fin (r + 1),
        WeightSystem.wt (binaryDyadicLayers h₀ (fun p : GridParameters Φ β r × Fin N₂ => shiftedUnitFamily (β := β) h η p.1) (segmentReindexEquiv β r h₀ N₂ Φ a)) η r 0
          (MatrixExpBound.topScaleIndex η) =
      ∑ a : (Fin (IndexSize.segmentCount β r h₀) × (Φ × Fin N₂)) × Fin (r + 1),
        WeightSystem.wt (MatrixExpBound.shiftedWeightSystem r (fun t : Fin (IndexSize.segmentCount β r h₀) × (Φ × Fin N₂) => IndexSize.segmentOutput η β r h₀ t.1) a) η r 0
          (MatrixExpBound.topScaleIndex η) :=
    Finset.sum_congr rfl fun a _ => by rw [threshold_shifted_unit_eq hN a]
  linarith

end ZetaTheory.SieveParams.Sieve.SegmentReindex
