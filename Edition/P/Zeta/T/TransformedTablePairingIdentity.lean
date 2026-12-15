/- Reading edition
Uses logarithmic integrability and cancellation of the centered coefficients to express
the transformed table’s self-pairing as three times the mixed pairing minus a correction.
-/

module

public import P.Zeta.L.LinearAndTiltedStageWeights

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

open scoped NNReal BigOperators
open MeasureTheory

noncomputable section

namespace ZetaTheory.GridApproximation.BinomialConeFamilies

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone ZetaTheory.ProjectiveLineShells

variable {p : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
private theorem ae_mem_ico_log_measure : ∀ᵐ μ ∂(logMeasure p), μ ∈ Set.Ico (1 : ℝ) p := by
  unfold logMeasure
  exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ico)

private theorem integrable_cut_out_weight_mul {f g : ℝ → ℝ≥0} (hf : Measurable f) (hg : Measurable g)
    (hfB : ∃ B : ℝ≥0, ∀ μ ∈ Set.Ico (1 : ℝ) p, f μ ≤ B) (hgB : ∃ B : ℝ≥0, ∀ μ ∈ Set.Ico (1 : ℝ) p, g μ ≤ B) :
    Integrable (fun μ => (ZeroEstimates.cut2 p f μ : ℝ) * (ZeroEstimates.cut2 p g μ : ℝ)) (logMeasure p) := by
  obtain ⟨boundF, hBf⟩ := hfB
  obtain ⟨boundG, hBg⟩ := hgB
  have hCutFMeasurable : Measurable (ZeroEstimates.cut2 p f) := hf.indicator ZeroEstimates.Cone.measurableSet_admissibleWindow
  have hCutGMeasurable : Measurable (ZeroEstimates.cut2 p g) := hg.indicator ZeroEstimates.Cone.measurableSet_admissibleWindow
  refine Integrable.of_bound (hCutFMeasurable.coe_nnreal_real.mul hCutGMeasurable.coe_nnreal_real).aestronglyMeasurable
    ((boundF : ℝ) * boundG) ?_
  filter_upwards [ae_mem_ico_log_measure (p := p)] with μ hμ
  have h1 : ZeroEstimates.cut2 p f μ ≤ boundF := by
    unfold ZeroEstimates.cut2
    exact (Set.indicator_le_self _ _ μ).trans (hBf μ hμ)
  have h2 : ZeroEstimates.cut2 p g μ ≤ boundG := by
    unfold ZeroEstimates.cut2
    exact (Set.indicator_le_self _ _ μ).trans (hBg μ hμ)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact_mod_cast mul_le_mul' h1 h2

private theorem sum_rho_eq_zero2 (r : ℕ) : ∑ i : Fin (r + 1), ProjectiveLineShells.rho2 r i = 0 := by
  have h2 : (∑ i : Fin (r + 1), ((i : ℕ) : ℝ)) * 2 = ((r : ℝ) + 1) * r := by
    rw [Fin.sum_univ_eq_sum_range (fun i => (i : ℝ)) (r + 1)]
    have h := Finset.sum_range_id_mul_two (r + 1)
    rw [Nat.add_sub_cancel] at h
    have h' := congrArg (Nat.cast : ℕ → ℝ) h
    push_cast at h'
    linarith
  simp only [ProjectiveLineShells.rho2, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  linarith

theorem three_mixed_sub_correction_eq_self {n r : ℕ} {a : ℝ≥0} (ha : 0 < a) {b c : ℕ → ℝ → ℝ≥0}
    (hb : ZeroEstimates.IsDecreasingProfile n b) (hc : ZeroEstimates.IsDecreasingProfile n c) (hb01 : ∀ j μ, b j μ = 0 ∨ b j μ = 1)
    (hbs : ∀ j μ, b j μ ≠ 0 → μ ∈ admissibleWindow p ∧ (a : ℝ) ≤ μ ∧ μ ≤ 1.4 * a) :
    3 * tableGram p n (a • linearStageWeights r b c) ((3 * a) • tiltedStageWeights r a b c) - rhoWeightedEnergy p n ((3 * a) • tiltedStageWeights r a b c) =
      tableGram p n ((3 * a) • tiltedStageWeights r a b c) ((3 * a) • tiltedStageWeights r a b c) := by
  set K := a • linearStageWeights r b c with hK
  set SpecialPointAlgebraicity := (3 * a) • tiltedStageWeights r a b c with hWeightDef2
  obtain ⟨hB2, ⟨boundB, hBoundB⟩, -, -⟩ := hb
  obtain ⟨hC, ⟨boundC, hBc⟩, -, -⟩ := hc
  set t : Fin (r + 1) → ℝ → ℝ≥0 := fun i μ => ((r : ℝ) / 2 + (1 - 2 * μ / (3 * a)) * ProjectiveLineShells.rho2 r i).toNNReal with ht
  have hKDefPrime : ∀ i j μ, K i j μ = a * (((r - (i : ℕ) : ℕ) : ℝ≥0) * b j μ + c j μ) := fun _ _ _ => rfl
  have hLDef2 : ∀ i j μ, SpecialPointAlgebraicity i j μ = 3 * a * (c j μ + t i μ * b j μ) := fun _ _ _ => rfl
  have tm : ∀ i, Continuous (t i) := fun i => by simp only [ht]; fun_prop
  have hTBoundedOnIco : ∀ i, ∃ B : ℝ≥0, ∀ μ ∈ Set.Ico (1 : ℝ) p, t i μ ≤ B := fun i => by
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := (p : ℝ))).bddAbove_image (tm i).continuousOn
    exact ⟨B, fun μ hμ => hB ⟨μ, Set.Ico_subset_Icc_self hμ, rfl⟩⟩
  have hKMeasurable : ∀ i j, Measurable (K i j) := fun i j => by
    have e : K i j = fun μ => a * (((r - (i : ℕ) : ℕ) : ℝ≥0) * b j μ + c j μ) := funext (hKDefPrime i j)
    rw [e]
    exact measurable_const.mul ((measurable_const.mul (hB2 j)).add (hC j))
  have hKBoundedOnIco : ∀ i j, ∃ B : ℝ≥0, ∀ μ ∈ Set.Ico (1 : ℝ) p, K i j μ ≤ B := fun i j =>
    ⟨a * (((r - (i : ℕ) : ℕ) : ℝ≥0) * boundB + boundC), fun μ _ => by
      rw [hKDefPrime]
      gcongr
      · exact hBoundB j μ
      · exact hBc j μ⟩
  have hMeas5 : ∀ i j, Measurable (SpecialPointAlgebraicity i j) := fun i j => by
    have e : SpecialPointAlgebraicity i j = fun μ => 3 * a * (c j μ + t i μ * b j μ) := funext (hLDef2 i j)
    rw [e]
    exact measurable_const.mul ((hC j).add ((tm i).measurable.mul (hB2 j)))
  have hBdd2 : ∀ i j, ∃ B : ℝ≥0, ∀ μ ∈ Set.Ico (1 : ℝ) p, SpecialPointAlgebraicity i j μ ≤ B := fun i j => by
    obtain ⟨tBound, hBt⟩ := hTBoundedOnIco i
    exact ⟨3 * a * (boundC + tBound * boundB), fun μ hμ => by
      rw [hLDef2]
      gcongr
      · exact hBc j μ
      · exact hBt μ hμ
      · exact hBoundB j μ⟩
  have hToNNRealMeasurable : Measurable fun μ : ℝ => μ.toNNReal := measurable_real_toNNReal
  have hToNNRealBoundedOnIco : ∃ B : ℝ≥0, ∀ μ ∈ Set.Ico (1 : ℝ) p, (fun μ : ℝ => μ.toNNReal) μ ≤ B :=
    ⟨(p : ℝ).toNNReal, fun μ hμ => Real.toNNReal_le_toNNReal hμ.2.le⟩
  have hIntMul : ∀ i j, Integrable (fun μ => (ZeroEstimates.cut2 p (K i j) μ : ℝ) * (ZeroEstimates.cut2 p (SpecialPointAlgebraicity i j) μ : ℝ)) (logMeasure p) :=
    fun i j => integrable_cut_out_weight_mul (hKMeasurable i j) (hMeas5 i j) (hKBoundedOnIco i j) (hBdd2 i j)
  have hIntMulPrime : ∀ i j, Integrable (fun μ => (ZeroEstimates.cut2 p (SpecialPointAlgebraicity i j) μ : ℝ) *
      (ZeroEstimates.cut2 p (fun μ : ℝ => μ.toNNReal) μ : ℝ)) (logMeasure p) :=
    fun i j => integrable_cut_out_weight_mul (hMeas5 i j) hToNNRealMeasurable (hBdd2 i j) hToNNRealBoundedOnIco
  have hIntSq : ∀ i j, Integrable (fun μ => (ZeroEstimates.cut2 p (SpecialPointAlgebraicity i j) μ : ℝ) * (ZeroEstimates.cut2 p (SpecialPointAlgebraicity i j) μ : ℝ)) (logMeasure p) :=
    fun i j => integrable_cut_out_weight_mul (hMeas5 i j) (hMeas5 i j) (hBdd2 i j) (hBdd2 i j)
  have hCutOutSum : ∀ j μ, ∑ i : Fin (r + 1), (3 * ((ZeroEstimates.cut2 p (K i j) μ : ℝ) * (ZeroEstimates.cut2 p (SpecialPointAlgebraicity i j) μ : ℝ)) -
      2 * (ProjectiveLineShells.rho2 r i * ((ZeroEstimates.cut2 p (SpecialPointAlgebraicity i j) μ : ℝ) * (ZeroEstimates.cut2 p (fun μ : ℝ => μ.toNNReal) μ : ℝ)))) =
      ∑ i : Fin (r + 1), (ZeroEstimates.cut2 p (SpecialPointAlgebraicity i j) μ : ℝ) * (ZeroEstimates.cut2 p (SpecialPointAlgebraicity i j) μ : ℝ) := by
    intro j μ
    by_cases hm : μ ∈ admissibleWindow p
    swap
    · simp [ZeroEstimates.cut2, Set.indicator_of_notMem hm]
    simp only [ZeroEstimates.cut2, Set.indicator_of_mem hm]
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
    rcases hb01 j μ with h0 | h1
    · rw [Finset.sum_congr rfl (g := fun i => (-(6 * (a : ℝ) * (c j μ : ℝ) * ((μ.toNNReal : ℝ≥0) : ℝ))) * ProjectiveLineShells.rho2 r i)
        (fun i _ => by
          simp only [hKDefPrime, hLDef2, h0, NNReal.coe_mul, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_ofNat,
            NNReal.coe_zero]
          ring), ← Finset.mul_sum, sum_rho_eq_zero2, mul_zero]
    · obtain ⟨-, hBsLeft, hBsRight⟩ := hbs j μ (by rw [h1]; exact one_ne_zero)
      have ha' : (0 : ℝ) < a := NNReal.coe_pos.2 ha
      have hμ0 : 0 ≤ μ := ha'.le.trans hBsLeft
      refine Finset.sum_eq_zero fun i _ => ?_
      have hi : (i : ℕ) ≤ r := Nat.lt_succ_iff.1 i.2
      have hic : ((i : ℕ) : ℝ) ≤ r := by exact_mod_cast hi
      have hICastNonneg : (0 : ℝ) ≤ ((i : ℕ) : ℝ) := Nat.cast_nonneg _
      have hRhoLower : -((r : ℝ) / 2) ≤ ProjectiveLineShells.rho2 r i := by simp only [ProjectiveLineShells.rho2]; linarith
      have hCoeffNonneg : 0 ≤ 1 - 2 * μ / (3 * a) := by
        rw [sub_nonneg, div_le_one (by positivity)]
        linarith
      have hOneSubFracLeOne : 1 - 2 * μ / (3 * a) ≤ 1 := by
        have : 0 ≤ 2 * μ / (3 * a) := by positivity
        linarith
      have hnn : 0 ≤ (r : ℝ) / 2 + (1 - 2 * μ / (3 * a)) * ProjectiveLineShells.rho2 r i := by
        nlinarith [mul_nonneg hCoeffNonneg (show 0 ≤ ProjectiveLineShells.rho2 r i + (r : ℝ) / 2 by linarith),
          mul_nonneg (sub_nonneg.2 hOneSubFracLeOne) (show (0 : ℝ) ≤ r by positivity)]
      have hk : 3 * (a : ℝ) * (1 - 2 * μ / (3 * a)) = 3 * a - 2 * μ := by
        field_simp
      simp only [hKDefPrime, hLDef2, ht, h1, NNReal.coe_mul, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_ofNat,
        NNReal.coe_one, Real.coe_toNNReal _ hnn, Real.coe_toNNReal _ hμ0, Nat.cast_sub hi]
      simp only [ProjectiveLineShells.rho2] at hk ⊢
      linear_combination (-(3 * (a : ℝ) * ((c j μ : ℝ) + ((r : ℝ) / 2 + (1 - 2 * μ / (3 * a)) *
        ((r : ℝ) / 2 - ((i : ℕ) : ℝ))) * 1)) * ((r : ℝ) / 2 - ((i : ℕ) : ℝ))) * hk
  have hL : 3 * tableGram p n K SpecialPointAlgebraicity - rhoWeightedEnergy p n SpecialPointAlgebraicity = ∑ j ∈ Finset.range n, ∫ μ, ∑ i : Fin (r + 1),
      (3 * ((ZeroEstimates.cut2 p (K i j) μ : ℝ) * (ZeroEstimates.cut2 p (SpecialPointAlgebraicity i j) μ : ℝ)) -
      2 * (ProjectiveLineShells.rho2 r i * ((ZeroEstimates.cut2 p (SpecialPointAlgebraicity i j) μ : ℝ) * (ZeroEstimates.cut2 p (fun μ : ℝ => μ.toNNReal) μ : ℝ)))) ∂logMeasure p := by
    have e : ∀ j, ∫ μ, ∑ i : Fin (r + 1),
        (3 * ((ZeroEstimates.cut2 p (K i j) μ : ℝ) * (ZeroEstimates.cut2 p (SpecialPointAlgebraicity i j) μ : ℝ)) -
        2 * (ProjectiveLineShells.rho2 r i * ((ZeroEstimates.cut2 p (SpecialPointAlgebraicity i j) μ : ℝ) * (ZeroEstimates.cut2 p (fun μ : ℝ => μ.toNNReal) μ : ℝ)))) ∂logMeasure p =
        ∑ i : Fin (r + 1), (3 * logInner p (ZeroEstimates.cut2 p (K i j)) (ZeroEstimates.cut2 p (SpecialPointAlgebraicity i j)) -
          2 * (ProjectiveLineShells.rho2 r i * logInner p (ZeroEstimates.cut2 p (SpecialPointAlgebraicity i j)) (ZeroEstimates.cut2 p fun μ : ℝ => μ.toNNReal))) := fun j => by
      rw [integral_finsetSum]
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [integral_sub ((hIntMul i j).const_mul 3) (((hIntMulPrime i j).const_mul (ProjectiveLineShells.rho2 r i)).const_mul 2),
          integral_const_mul, integral_const_mul, integral_const_mul]
        rfl
      · intro i _
        exact ((hIntMul i j).const_mul 3).sub (((hIntMulPrime i j).const_mul (ProjectiveLineShells.rho2 r i)).const_mul 2)
    rw [Finset.sum_congr rfl fun j _ => e j, Finset.sum_comm]
    unfold tableGram rhoWeightedEnergy ZeroEstimates.Cone.blockMinGram
    simp only [Finset.sum_sub_distrib, Finset.mul_sum]
  have hR : tableGram p n SpecialPointAlgebraicity SpecialPointAlgebraicity = ∑ j ∈ Finset.range n, ∫ μ, ∑ i : Fin (r + 1),
      (ZeroEstimates.cut2 p (SpecialPointAlgebraicity i j) μ : ℝ) * (ZeroEstimates.cut2 p (SpecialPointAlgebraicity i j) μ : ℝ) ∂logMeasure p := by
    have e : ∀ j, ∫ μ, ∑ i : Fin (r + 1), (ZeroEstimates.cut2 p (SpecialPointAlgebraicity i j) μ : ℝ) * (ZeroEstimates.cut2 p (SpecialPointAlgebraicity i j) μ : ℝ) ∂logMeasure p =
        ∑ i : Fin (r + 1), logInner p (ZeroEstimates.cut2 p (SpecialPointAlgebraicity i j)) (ZeroEstimates.cut2 p (SpecialPointAlgebraicity i j)) := fun j => by
      rw [integral_finsetSum]
      · rfl
      · intro i _
        exact hIntSq i j
    rw [Finset.sum_congr rfl fun j _ => e j, Finset.sum_comm]
    rfl
  rw [hL, hR]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact integral_congr_ae (Filter.Eventually.of_forall fun μ => hCutOutSum j μ)

end ZetaTheory.GridApproximation.BinomialConeFamilies
