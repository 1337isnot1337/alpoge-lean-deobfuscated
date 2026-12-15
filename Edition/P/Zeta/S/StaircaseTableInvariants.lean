/- Reading edition
Evaluates logarithmic integrals, masses and Gram minima of glued indicator profiles and
uses closed forms for power sums to compute the invariants of staircase tables.
-/

module

public import P.Zeta.V.ValuationCompatibleWeights
public import P.ZeroEstimates.S.SplitProfileNormCalculations
public import P.ZeroEstimates.C.ConePairingsAndReductionDistanceTransfer

@[expose] public section

open MeasureTheory Polynomial
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Filter.ValuationCompatibleWeights

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.WeightedSupport2 ZetaTheory.Filter ZetaTheory.Filter.TransportedFamily

theorem integral_logMeasure_eq_set {p : ℕ} [Fact p.Prime] (hW : ZeroEstimates.StandardWindowConventions) {U : Set ℝ} (hAdmissibleSub : U ⊆ admissibleWindow p)
    {g : ℝ → ℝ} (hg : ∀ μ, μ ∉ U → g μ = 0) : ∫ μ, g μ ∂logMeasure p = ∫ μ in U, g μ / μ := by
  have hIoo : ∀ μ ∈ U, 1 < μ ∧ μ < p := fun μ hμ => ZeroEstimates.Cone.mem_window_bounds hW (hAdmissibleSub hμ)
  rw [ZeroEstimates.integral_logMeasure_eq (fun μ hμ => hIoo μ (by by_contra h; exact hμ (hg μ h)))]
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    (fun μ hμ => show (0 : ℝ) < μ by linarith [(hIoo μ hμ).1]) (fun μ hμ => ?_)
  rw [hg μ hμ.2, zero_div]

theorem logInner_cut_indicator_right {p : ℕ} [Fact p.Prime] (hW : ZeroEstimates.StandardWindowConventions) {U : Set ℝ} (hU : MeasurableSet U)
    (hAdmissibleSub : U ⊆ admissibleWindow p) (f : ℝ → ℝ≥0) :
    logInner p (ZeroEstimates.cut2 p f) (ZeroEstimates.cut2 p (U.indicator 1)) = ∫ μ in U, (f μ : ℝ) / μ := by
  unfold logInner
  rw [integral_logMeasure_eq_set hW hAdmissibleSub (g := fun μ => (ZeroEstimates.cut2 p f μ : ℝ) * ZeroEstimates.cut2 p (U.indicator 1) μ)
    (fun μ hμ => by simp [ZeroEstimates.cut2, hμ])]
  refine setIntegral_congr_fun hU (fun μ hμ => ?_)
  simp [ZeroEstimates.cut2, hμ, hAdmissibleSub hμ]

theorem logInner_cut_indicator_left {p : ℕ} [Fact p.Prime] (hW : ZeroEstimates.StandardWindowConventions) {U : Set ℝ} (hU : MeasurableSet U)
    (hAdmissibleSub : U ⊆ admissibleWindow p) (f : ℝ → ℝ≥0) :
    logInner p (ZeroEstimates.cut2 p (U.indicator 1)) (ZeroEstimates.cut2 p f) = ∫ μ in U, (f μ : ℝ) / μ := by
  unfold logInner
  rw [integral_logMeasure_eq_set hW hAdmissibleSub (g := fun μ => (ZeroEstimates.cut2 p (U.indicator 1) μ : ℝ) * ZeroEstimates.cut2 p f μ)
    (fun μ hμ => by simp [ZeroEstimates.cut2, hμ])]
  refine setIntegral_congr_fun hU (fun μ hμ => ?_)
  simp [ZeroEstimates.cut2, hμ, hAdmissibleSub hμ]

theorem logIntegral_cut_indicator {p : ℕ} [Fact p.Prime] (hW : ZeroEstimates.StandardWindowConventions) {U : Set ℝ} (hU : MeasurableSet U)
    (hAdmissibleSub : U ⊆ admissibleWindow p) : logIntegral p (ZeroEstimates.cut2 p (U.indicator 1)) = ∫ μ in U, 1 / μ := by
  unfold logIntegral
  rw [integral_logMeasure_eq_set hW hAdmissibleSub (g := fun μ => (ZeroEstimates.cut2 p (U.indicator 1) μ : ℝ))
    (fun μ hμ => by simp [ZeroEstimates.cut2, hμ])]
  refine setIntegral_congr_fun hU (fun μ hμ => ?_)
  simp [ZeroEstimates.cut2, hμ, hAdmissibleSub hμ]

theorem sum_ite_lt_eq {m n : ℕ} (h : m ≤ n) (c : ℝ) :
    ∑ j ∈ Finset.range n, (if j < m then c else 0) = m * c := by
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have hf : (Finset.range n).filter (fun j => j < m) = Finset.range m := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [hf, Finset.card_range]

theorem sum_quadratic_eq (r : ℕ) (a b c : ℝ) :
    ∑ i ∈ Finset.range (r + 1), (a + b * i + c * (i : ℝ) ^ 2) =
      a * (r + 1) + b * (r * (r + 1) / 2) + c * (r * (r + 1) * (2 * r + 1) / 6) := by
  induction r with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

theorem formAlgebra_eq (r : ℕ) : (tetrahedralNumber r : ℝ) = r * (r + 1) * (r + 2) / 6 := by
  have e1 : (r + 1) * r = (r + 1).choose 2 * 2 := by
    have := Nat.add_one_mul_choose_eq r 1
    rwa [Nat.choose_one_right] at this
  have e2 : (r + 2) * (r + 1).choose 2 = (r + 2).choose 3 * 3 := Nat.add_one_mul_choose_eq (r + 1) 2
  have hTwiceChooseTwo : ((r : ℝ) + 1) * r = ((r + 1).choose 2 : ℝ) * 2 := by exact_mod_cast e1
  have hThreeTimesChooseThree : ((r : ℝ) + 2) * ((r + 1).choose 2 : ℝ) = ((r + 2).choose 3 : ℝ) * 3 := by exact_mod_cast e2
  have hChooseTwoEq : ((r + 1).choose 2 : ℝ) = ((r : ℝ) + 1) * r / 2 := by linarith
  rw [hChooseTwoEq] at hThreeTimesChooseThree
  unfold tetrahedralNumber
  linarith

theorem blockMinGram_glue {p : ℕ} [Fact p.Prime] (hW : ZeroEstimates.StandardWindowConventions) {U : Set ℝ} (hU : MeasurableSet U)
    (hAdmissibleSub : U ⊆ admissibleWindow p) {r n m k : ℕ} (hm : m ≤ r) (hmn : m ≤ n) (γ : ℝ → ℝ≥0) :
    ZeroEstimates.Cone.blockMinGram p n (k • ZeroEstimates.Cone.prefixProfile r γ) (ZeroEstimates.glue2 m U) =
      m * (k * ∫ μ in U, (γ μ : ℝ) / μ) := by
  unfold ZeroEstimates.Cone.blockMinGram
  rw [← sum_ite_lt_eq hmn]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  by_cases hj : j < m
  · have hJLtR : j < r := lt_of_lt_of_le hj hm
    rw [if_pos hj]
    simp only [ZeroEstimates.glue2, if_pos hj, Pi.smul_apply, ZeroEstimates.Cone.prefixProfile, if_pos hJLtR]
    rw [logInner_cut_indicator_right hW hU hAdmissibleSub, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun μ => ?_)
    simp [nsmul_eq_mul, mul_div_assoc]
  · rw [if_neg hj]
    simp [ZeroEstimates.glue2, if_neg hj, logInner, ZeroEstimates.cut2]

theorem mass_glue {p : ℕ} [Fact p.Prime] (hW : ZeroEstimates.StandardWindowConventions) {U : Set ℝ} (hU : MeasurableSet U)
    (hAdmissibleSub : U ⊆ admissibleWindow p) {n m : ℕ} (hmn : m ≤ n) :
    ZeroEstimates.Cone.mass2 p n (ZeroEstimates.glue2 m U) = m * ∫ μ in U, 1 / μ := by
  unfold ZeroEstimates.Cone.mass2
  rw [← sum_ite_lt_eq hmn]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  by_cases hj : j < m
  · rw [if_pos hj]
    simp only [ZeroEstimates.glue2, if_pos hj]
    exact logIntegral_cut_indicator hW hU hAdmissibleSub
  · rw [if_neg hj]
    simp [ZeroEstimates.glue2, if_neg hj, logIntegral, ZeroEstimates.cut2]

theorem sum_logInner_glue {p : ℕ} [Fact p.Prime] (hW : ZeroEstimates.StandardWindowConventions) {U : Set ℝ} (hU : MeasurableSet U)
    (hAdmissibleSub : U ⊆ admissibleWindow p) {n m : ℕ} (hmn : m ≤ n) :
    ∑ j ∈ Finset.range n, logInner p (ZeroEstimates.cut2 p (ZeroEstimates.glue2 m U j)) (ZeroEstimates.cut2 p fun μ => μ.toNNReal) =
      m * ∫ μ in U, μ / μ := by
  rw [← sum_ite_lt_eq hmn]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  by_cases hj : j < m
  · rw [if_pos hj]
    simp only [ZeroEstimates.glue2, if_pos hj]
    rw [logInner_cut_indicator_left hW hU hAdmissibleSub]
    refine setIntegral_congr_fun hU (fun μ hμ => ?_)
    have hμ0 : (0 : ℝ) < μ := by linarith [(ZeroEstimates.Cone.mem_window_bounds hW (hAdmissibleSub hμ)).1]
    simp only [Real.coe_toNNReal _ hμ0.le]
  · rw [if_neg hj]
    simp [ZeroEstimates.glue2, if_neg hj, logInner, ZeroEstimates.cut2]

theorem glue_mono {U : Set ℝ} {m m' j j' : ℕ} (h : j < m → j' < m') (μ : ℝ) :
    ZeroEstimates.glue2 m U j μ ≤ ZeroEstimates.glue2 m' U j' μ := by
  unfold ZeroEstimates.glue2
  by_cases h1 : j < m
  · rw [if_pos h1, if_pos (h h1)]
  · rw [if_neg h1]
    exact zero_le

theorem staircase_table_invariants (hW : ZeroEstimates.StandardWindowConventions) {p : ℕ} [Fact p.Prime] {r n : ℕ} (hrn : r ≤ n) {U : Set ℝ} (hU : MeasurableSet U)
    (hAdmissibleSub : U ⊆ admissibleWindow p) {γ : ℝ → ℝ≥0} (hγ : Measurable γ) :
    tableGram p n (descendingProfileFamily r r γ) (staircaseTable r U) =
        ((r : ℝ) * ((r : ℝ) * (r + 1) / 2) + tetrahedralNumber r) / 2 * ∫ μ in U, (γ μ : ℝ) / μ ∧
      tableGramRev p n (descendingProfileFamily r r γ) (staircaseTable r U) =
        ((r : ℝ) * ((r : ℝ) * (r + 1) / 2) - tetrahedralNumber r) / 2 * ∫ μ in U, (γ μ : ℝ) / μ ∧
      rhoWeightedEnergy p n (staircaseTable r U) = (tetrahedralNumber r : ℝ) * ∫ μ in U, μ / μ ∧
      hCellDim p n (staircaseTable r U) = (r : ℝ) * (r + 1) / 2 * ∫ μ in U, 1 / μ ∧
      IsDecreasingTable n (staircaseTable r U) ∧ isInterlaced p (staircaseTable r U) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold tableGram
    have hi : ∀ i : Fin (r + 1), ZeroEstimates.Cone.blockMinGram p n (descendingProfileFamily r r γ i) (staircaseTable r U i) =
        ((r - (i : ℕ) : ℕ) : ℝ) * (((r - (i : ℕ) : ℕ) : ℝ) * ∫ μ in U, (γ μ : ℝ) / μ) := fun i =>
      blockMinGram_glue hW hU hAdmissibleSub (Nat.sub_le _ _) (le_trans (Nat.sub_le _ _) hrn) γ
    rw [Finset.sum_congr rfl (fun i _ => hi i)]
    rw [Fin.sum_univ_eq_sum_range
      (fun i : ℕ => ((r - i : ℕ) : ℝ) * (((r - i : ℕ) : ℝ) * ∫ μ in U, (γ μ : ℝ) / μ)) (r + 1)]
    rw [Finset.sum_congr rfl (fun (i : ℕ) hi => show ((r - i : ℕ) : ℝ) * (((r - i : ℕ) : ℝ) * ∫ μ in U, (γ μ : ℝ) / μ) =
        ((r : ℝ) ^ 2 + (-2 * r) * i + 1 * (i : ℝ) ^ 2) * ∫ μ in U, (γ μ : ℝ) / μ by
      rw [Nat.cast_sub (by have := Finset.mem_range.mp hi; omega)]; ring)]
    rw [← Finset.sum_mul, sum_quadratic_eq, formAlgebra_eq]
    ring
  · unfold tableGramRev tableGram
    have hi : ∀ i : Fin (r + 1), ZeroEstimates.Cone.blockMinGram p n (descendingProfileFamily r r γ i) ((staircaseTable r U ∘ Fin.rev) i) =
        ((i : ℕ) : ℝ) * (((r - (i : ℕ) : ℕ) : ℝ) * ∫ μ in U, (γ μ : ℝ) / μ) := by
      intro i
      have hlt := i.isLt
      have hSubRevEq : r - ((Fin.rev i : Fin (r + 1)) : ℕ) = i := by rw [Fin.val_rev]; omega
      rw [Function.comp_apply]
      unfold staircaseTable
      rw [hSubRevEq]
      exact blockMinGram_glue hW hU hAdmissibleSub (by omega) (by omega) γ
    rw [Finset.sum_congr rfl (fun i _ => hi i)]
    rw [Fin.sum_univ_eq_sum_range
      (fun i : ℕ => (i : ℝ) * (((r - i : ℕ) : ℝ) * ∫ μ in U, (γ μ : ℝ) / μ)) (r + 1)]
    rw [Finset.sum_congr rfl (fun (i : ℕ) hi => show (i : ℝ) * (((r - i : ℕ) : ℝ) * ∫ μ in U, (γ μ : ℝ) / μ) =
        (0 + (r : ℝ) * i + (-1) * (i : ℝ) ^ 2) * ∫ μ in U, (γ μ : ℝ) / μ by
      rw [Nat.cast_sub (by have := Finset.mem_range.mp hi; omega)]; ring)]
    rw [← Finset.sum_mul, sum_quadratic_eq, formAlgebra_eq]
    ring
  · unfold rhoWeightedEnergy
    have hi : ∀ i : Fin (r + 1), rho2 r i * ∑ j ∈ Finset.range n,
        logInner p (ZeroEstimates.cut2 p (staircaseTable r U i j)) (ZeroEstimates.cut2 p fun μ => μ.toNNReal) =
        ((r : ℝ) / 2 - ((i : ℕ) : ℝ)) * (((r - (i : ℕ) : ℕ) : ℝ) * ∫ μ in U, μ / μ) := fun i =>
      congrArg (rho2 r i * ·) (sum_logInner_glue hW hU hAdmissibleSub (le_trans (Nat.sub_le _ _) hrn))
    rw [Finset.sum_congr rfl (fun i _ => hi i)]
    rw [Fin.sum_univ_eq_sum_range
      (fun i : ℕ => ((r : ℝ) / 2 - (i : ℝ)) * (((r - i : ℕ) : ℝ) * ∫ μ in U, μ / μ)) (r + 1)]
    rw [Finset.sum_congr rfl (fun (i : ℕ) hi => show ((r : ℝ) / 2 - (i : ℝ)) * (((r - i : ℕ) : ℝ) * ∫ μ in U, μ / μ) =
        ((r : ℝ) ^ 2 / 2 + (-3 * r / 2) * i + 1 * (i : ℝ) ^ 2) * ∫ μ in U, μ / μ by
      rw [Nat.cast_sub (by have := Finset.mem_range.mp hi; omega)]; ring)]
    rw [← Finset.sum_mul, sum_quadratic_eq, formAlgebra_eq]
    ring
  · unfold hCellDim
    have hi : ∀ i : Fin (r + 1), ZeroEstimates.Cone.mass2 p n (staircaseTable r U i) =
        ((r - (i : ℕ) : ℕ) : ℝ) * ∫ μ in U, 1 / μ := fun i =>
      mass_glue hW hU hAdmissibleSub (le_trans (Nat.sub_le _ _) hrn)
    rw [Finset.sum_congr rfl (fun i _ => hi i)]
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => ((r - i : ℕ) : ℝ) * ∫ μ in U, 1 / μ) (r + 1)]
    rw [Finset.sum_congr rfl (fun (i : ℕ) hi => show ((r - i : ℕ) : ℝ) * ∫ μ in U, 1 / μ =
        ((r : ℝ) + (-1) * i + 0 * (i : ℝ) ^ 2) * ∫ μ in U, 1 / μ by
      rw [Nat.cast_sub (by have := Finset.mem_range.mp hi; omega)]; ring)]
    rw [← Finset.sum_mul, sum_quadratic_eq]
    ring
  · exact fun i => is_decreasing_profile_glue (le_trans (Nat.sub_le _ _) hrn) hU
  · refine ⟨fun i j μ _ => ?_, fun i j μ _ => ?_⟩
    · exact glue_mono (fun h => by simp only [Fin.val_succ, Fin.coe_castSucc] at h ⊢; omega) μ
    · exact glue_mono (fun h => by simp only [Fin.val_succ, Fin.coe_castSucc] at h ⊢; omega) μ

end ZetaTheory.Filter.ValuationCompatibleWeights
