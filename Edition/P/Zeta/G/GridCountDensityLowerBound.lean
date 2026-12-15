/- Reading edition
Bounds grid counts by r, locates their support in a short window, and establishes that
averaged counts over a window of shifts have density at least a constant times β0⁴r.
-/

module

public import P.Zeta.S.SegmentOutputIndexing
public import P.Zeta.S.SelectedThresholdProfileConcentration
public import P.Zeta.W.WeightProfileSupportBounds
public import P.Zeta.S.ScaledWindowWeightBounds

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SieveParams.IndexSize

open ZeroEstimates ZetaTheory.MatrixExpBound ZetaTheory.SieveParams.towerOutputBound ZetaTheory.ScaledWindowWeights

open Classical

theorem gridCount_le (η β : ℝ) (r h₀ : ℕ) (t : Fin (segmentCount β r h₀)) (k : ℤ) : segmentOutput η β r h₀ t k ≤ r :=
  threshold_count_le_rank η β r h₀ _ k

theorem window_of_count_ne_zero {η β : ℝ} {r h₀ : ℕ} {x : Fin (segmentDegree β r + 1) × Fin (2 ^ h₀)} {k : ℤ}
    (hk : thresholdCount η β r h₀ x k ≠ 0) : isPeakWindow 1 η β k := by
  by_contra hI
  apply hk
  unfold thresholdCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro ν _
  simp [shiftedSegmentWeights, hI]

private lemma log_ratio_le_three_mul {β : ℝ} (hβ : 0 ≤ β) (hβ' : β ≤ 1 / 500) :
    Real.log (7 / 5 * (1 + β)) - Real.log (7 / 5 * (1 - β)) ≤ 3 * β := by
  rw [Real.log_mul (by norm_num) (by linarith), Real.log_mul (by norm_num) (by linarith)]
  have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + β by linarith)
  have h2 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 1 - β by linarith)
  have h3 : (1 - β)⁻¹ ≤ 1 + 2 * β := by
    rw [inv_eq_one_div, div_le_iff₀ (by linarith)]
    nlinarith
  linarith

theorem unitIntervalModel_gridCount {η β : ℝ} {r h₀ : ℕ} (hη : 0 < η) (hβ : 0 ≤ β) (hβ' : β ≤ 1 / 500) :
    UnitIntervalModel η (segmentOutput η β r h₀) := by
  intro t k hKMem
  obtain ⟨hk, -, he, -⟩ := peakWindow_index_bounds one_pos hη (by linarith) (window_of_count_ne_zero (x := segmentIndexEquiv β r h₀ t) hKMem)
  exact ⟨hk.le, he.trans (by norm_num)⟩

theorem count_support_window {η β β₀ : ℝ} {r h₀ : ℕ} (hη : 0 < η) (hβ : 0 ≤ β) (hβ₀ : 3 * β ≤ β₀) (hβ' : β ≤ 1 / 500)
    (t : Fin (segmentCount β r h₀)) (k : ℤ) (hk : segmentOutput η β r h₀ t k ≠ 0) :
    0 ≤ k - lowerShellIndex η β ∧ (k - lowerShellIndex η β + 1) * η ≤ β₀ := by
  have hI := window_of_count_ne_zero (x := segmentIndexEquiv β r h₀ t) hk
  simp only [isPeakWindow, scaledHeight2, gridRightEndpoint, one_mul, mul_one] at hI
  obtain ⟨h1, h2⟩ := hI
  have hP : (0 : ℝ) < 7 / 5 * (1 - β) := by nlinarith
  have hLogLowerLeKEta : Real.log (7 / 5 * (1 - β)) ≤ k * η := (Real.log_le_iff_le_exp hP).2 h1
  have hOneLe29 : ((k : ℝ) + 1) * η ≤ Real.log (7 / 5 * (1 + β)) :=
    (Real.le_log_iff_exp_le (by nlinarith)).2 h2
  have hLogLe44 : Real.log (7 / 5 * (1 - β)) ≤ lowerShellIndex η β * η := by
    have := Int.le_ceil (Real.log (7 / 5 * (1 - β)) / η)
    rw [div_le_iff₀ hη] at this
    exact this
  have hle : lowerShellIndex η β ≤ k := by
    unfold lowerShellIndex
    exact Int.ceil_le.2 ((div_le_iff₀ hη).2 hLogLowerLeKEta)
  have hBetaAux := log_ratio_le_three_mul hβ hβ'
  refine ⟨by omega, ?_⟩
  nlinarith

theorem startIndex_nonneg {η β : ℝ} (hη : 0 < η) (hβ' : β ≤ 1 / 500) : 0 ≤ lowerShellIndex η β := by
  unfold lowerShellIndex
  exact Int.ceil_nonneg (div_nonneg (Real.log_nonneg (by linarith)) hη.le)

theorem abs_startIndex_mul_le_one {η β : ℝ} (hη : 0 < η) (eta_le_one_div_fifty : η ≤ 1 / 100) (hβ : 0 ≤ β) (hβ' : β ≤ 1 / 500) :
    |(lowerShellIndex η β : ℝ) * η| ≤ 1 := by
  have h0 := startIndex_nonneg hη hβ'
  have hIndexCastNonneg : (0 : ℝ) ≤ lowerShellIndex η β := by exact_mod_cast h0
  have hc := Int.ceil_lt_add_one (Real.log (7 / 5 * (1 - β)) / η)
  have hc' : (lowerShellIndex η β : ℝ) * η < Real.log (7 / 5 * (1 - β)) + η := by
    have := mul_lt_mul_of_pos_right hc hη
    rw [add_mul, div_mul_cancel₀ _ hη.ne', one_mul] at this
    exact this
  have hl := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 7 / 5 * (1 - β) by nlinarith)
  rw [abs_le]
  constructor <;> nlinarith

private lemma card_filter_le_floor_ge (n : ℕ) {y : ℝ} (hy0 : 0 ≤ y) (hy : y < n) :
    ((⌊y⌋₊ + 1 : ℕ) : ℝ) ≤ ((Finset.univ.filter fun l : Fin n => ((l : ℕ) : ℝ) ≤ y).card : ℝ) := by
  have hfl : ⌊y⌋₊ < n := by
    have : (⌊y⌋₊ : ℝ) < n := (Nat.floor_le hy0).trans_lt hy
    exact_mod_cast this
  have hle : ⌊y⌋₊ + 1 ≤ n := hfl
  have key := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin (⌊y⌋₊ + 1))))
    (t := Finset.univ.filter fun l : Fin n => ((l : ℕ) : ℝ) ≤ y) (Fin.castLE hle)
    (fun i _ => by
      refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩)
      have hi : (i : ℕ) ≤ ⌊y⌋₊ := Nat.lt_succ_iff.1 i.isLt
      simp only [Fin.val_castLE]
      exact (Nat.cast_le.2 hi).trans (Nat.floor_le hy0))
    (Fin.castLE_injective hle).injOn
  simp only [Finset.card_univ, Fintype.card_fin] at key
  exact_mod_cast key

private lemma segment_weight_lower_bound {η β : ℝ} {r h₀ : ℕ} (hN : ParameterSet 1 η β r 0) (x : Fin (segmentDegree β r + 1) × Fin (2 ^ h₀))
    (hl : ((x.1 : ℕ) : ℝ) ≤ β * segmentDegree β r / 20) (hWitness : ((x.2 : ℕ) : ℝ) + 1 ≤ β * 2 ^ h₀ / 70) {k : ℤ}
    (hk : 7 / 5 * (1 - β / 20) ≤ Real.exp (k * η))
    (hk' : Real.exp ((k + 1) * η) ≤ 7 / 5 * (1 + β / 20)) :
    β * r / 20 ≤ (thresholdCount η β r h₀ x k : ℝ) := by
  have hβ := hN.betaPos
  have hβ' := hN.beta_le_one_twentieth
  have hr : (1 : ℝ) ≤ r := by exact_mod_cast hN.one_le_r
  have hy0 : 0 ≤ β * r / 20 := by positivity
  have hylt : β * r / 20 < r := by nlinarith
  have hfl : ⌊β * r / 20⌋₊ < r := by
    have : (⌊β * r / 20⌋₊ : ℝ) < r := (Nat.floor_le hy0).trans_lt hylt
    exact_mod_cast this
  have hcard : ⌊β * r / 20⌋₊ + 1 ≤ thresholdCount η β r h₀ x k := by
    unfold thresholdCount
    rw [← Finset.card_range (⌊β * r / 20⌋₊ + 1)]
    apply Finset.card_le_card
    intro ν hν
    rw [Finset.mem_range] at hν
    have hNuLeBetaRDivTwenty : (ν : ℝ) ≤ β * r / 20 := (Nat.cast_le.2 (Nat.lt_succ_iff.1 hν)).trans (Nat.floor_le hy0)
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, ?_⟩
    have hNuEstimate := unitSupport_lower_bound (k := k) (l := (x.1 : ℕ)) (ν := ν) hN hNuLeBetaRDivTwenty hl
      (by unfold scaledHeight2; linarith) (by unfold gridRightEndpoint scaledHeight2; linarith)
    rw [← NNReal.coe_le_coe]
    push_cast
    have h2 : (0 : ℝ) ≤ 2 ^ h₀ := by positivity
    nlinarith
  have h1 : β * r / 20 < (⌊β * r / 20⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  have h2 : ((⌊β * r / 20⌋₊ + 1 : ℕ) : ℝ) ≤ (thresholdCount η β r h₀ x k : ℝ) := by exact_mod_cast hcard
  push_cast at h2
  linarith

private lemma average_count_lower_bound {η β : ℝ} {r h₀ : ℕ} (hN : ParameterSet 1 η β r 0) (hh : 2 ≤ β * 2 ^ h₀ / 70) {k : ℤ}
    (hk : 7 / 5 * (1 - β / 20) ≤ Real.exp (k * η))
    (hk' : Real.exp ((k + 1) * η) ≤ 7 / 5 * (1 + β / 20)) :
    β ^ 3 * r / 112000 ≤ (∑ t, (segmentOutput η β r h₀ t k : ℝ)) / segmentCount β r h₀ := by
  have hβ := hN.betaPos
  have hβ' := hN.beta_le_one_twentieth
  have hsum : ∑ t, (segmentOutput η β r h₀ t k : ℝ) = ∑ x, (thresholdCount η β r h₀ x k : ℝ) :=
    Equiv.sum_comp (segmentIndexEquiv β r h₀) (fun x => (thresholdCount η β r h₀ x k : ℝ))
  rw [hsum]
  set n := segmentDegree β r with hn
  have hNCastNonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h2 : (0 : ℝ) < 2 ^ h₀ := by positivity
  set A := Finset.univ.filter fun l : Fin (n + 1) => ((l : ℕ) : ℝ) ≤ β * n / 20 with hA
  set B := Finset.univ.filter fun v : Fin (2 ^ h₀) => ((v : ℕ) : ℝ) ≤ β * 2 ^ h₀ / 70 - 1 with hB
  have hSuccEstimate := card_filter_le_floor_ge (n + 1) (y := β * n / 20) (by positivity) (by push_cast; nlinarith)
  have hPowTwoEstimate := card_filter_le_floor_ge (2 ^ h₀) (y := β * 2 ^ h₀ / 70 - 1) (by linarith) (by push_cast; nlinarith)
  rw [← hA] at hSuccEstimate
  rw [← hB] at hPowTwoEstimate
  push_cast at hSuccEstimate hPowTwoEstimate
  have hfA := Nat.lt_floor_add_one (β * n / 20)
  have hFloorNonneg : (0 : ℝ) ≤ ⌊β * n / 20⌋₊ := Nat.cast_nonneg _
  have hfB := Nat.lt_floor_add_one (β * 2 ^ h₀ / 70 - 1)
  have hA' : β * (n + 1) / 40 ≤ (A.card : ℝ) := by nlinarith
  have hB' : β * 2 ^ h₀ / 140 ≤ (B.card : ℝ) := by nlinarith
  have hD : ∀ x ∈ A ×ˢ B, β * r / 20 ≤ (thresholdCount η β r h₀ x k : ℝ) := fun x hx => by
    rw [Finset.mem_product] at hx
    have h1 := (Finset.mem_filter.1 hx.1).2
    have h2 := (Finset.mem_filter.1 hx.2).2
    exact segment_weight_lower_bound hN x h1 (by linarith) hk hk'
  have hS : ((A ×ˢ B).card : ℝ) * (β * r / 20) ≤ ∑ x, (thresholdCount η β r h₀ x k : ℝ) := by
    calc ((A ×ˢ B).card : ℝ) * (β * r / 20) ≤ ∑ x ∈ A ×ˢ B, (thresholdCount η β r h₀ x k : ℝ) := by
          have := Finset.card_nsmul_le_sum (A ×ˢ B) (fun x => (thresholdCount η β r h₀ x k : ℝ)) (β * r / 20) hD
          simpa [nsmul_eq_mul] using this
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.cast_nonneg _)
  rw [Finset.card_product] at hS
  push_cast at hS
  have hN' : (segmentCount β r h₀ : ℝ) = (n + 1) * 2 ^ h₀ := by simp only [segmentCount]; push_cast; ring
  rw [hN', le_div_iff₀ (by positivity)]
  have hr0 : (0 : ℝ) ≤ β * r / 20 := by positivity
  calc β ^ 3 * r / 112000 * ((n + 1) * 2 ^ h₀)
        = (β * (n + 1) / 40) * (β * 2 ^ h₀ / 140) * (β * r / 20) := by ring
    _ ≤ (A.card : ℝ) * (B.card : ℝ) * (β * r / 20) := by gcongr
    _ ≤ _ := hS

theorem exists_density_lower_bound : ∃ c : ℝ, 0 < c ∧ ∀ {η β₀ : ℝ} {r h₀ : ℕ}, 0 < β₀ → β₀ ≤ 1 / 100 → 0 < η →
    η ≤ β₀ ^ 2 / 10 ^ 6 → 10 ^ 6 / β₀ ≤ r → 10 ^ 6 / β₀ ≤ 2 ^ h₀ →
    c * β₀ ^ 4 * r ≤ η * ∑ k ∈ Finset.Ico (lowerShellIndex η (reducedBeta β₀)) (lowerShellIndex η (reducedBeta β₀) + ⌈β₀ / η⌉),
      (∑ t, (segmentOutput η (reducedBeta β₀) r h₀ t k : ℝ)) / segmentCount (reducedBeta β₀) r h₀ := by
  refine ⟨1 / 10 ^ 10, by norm_num, ?_⟩
  intro η β₀ r h₀ h0 h1 hη eta_le_one_div_fifty hr hh
  have hb1 : β₀ / 5 ≤ reducedBeta β₀ := le_min (by linarith) (by linarith)
  have hb2 : 3 * reducedBeta β₀ ≤ β₀ := by
    have := min_le_left (β₀ / 3) (1 / 500)
    unfold reducedBeta
    linarith
  have hBetaLeOneFiveHundredth : reducedBeta β₀ ≤ 1 / 500 := min_le_right _ _
  set β := reducedBeta β₀ with hBetaDef
  have hβ : 0 < β := by linarith
  have hsq : β₀ ^ 2 ≤ β₀ / 100 := by nlinarith
  have hEtaLeBetaDivHundred : η ≤ β / 100 := by linarith
  have hr1 : 1 ≤ r := by
    have : (1 : ℝ) ≤ 10 ^ 6 / β₀ := (one_le_div h0).2 (by linarith)
    exact_mod_cast this.trans hr
  have hN : ParameterSet 1 η β r 0 := ⟨one_pos, hβ, by linarith, hη, hEtaLeBetaDivHundred, hr1, le_rfl⟩
  have hTwoLeScaledBetaPow : 2 ≤ β * 2 ^ h₀ / 70 := by
    have hMillionLeBetaZeroPow : 10 ^ 6 ≤ β₀ * (2 : ℝ) ^ h₀ := by
      rw [div_le_iff₀ h0] at hh
      linarith
    have := mul_le_mul_of_nonneg_right hb1 (show (0 : ℝ) ≤ 2 ^ h₀ by positivity)
    nlinarith
  set x := β / 20 with hx
  have hx0 : 0 < x := by positivity
  have hXLeOneTenThousandth : x ≤ 1 / 10000 := by linarith
  set lowerLog := Real.log (7 / 5 * (1 - x)) with haAux2
  set upperLog := Real.log (7 / 5 * (1 + x)) with hLUpper
  set betaLowerLog := Real.log (7 / 5 * (1 - β)) with hLNonneg5
  set startIndex : ℤ := ⌈lowerLog / η⌉ with hOneLe29
  set m : ℕ := ⌊β / 40 / η⌋₊ with hm
  set baseIndex := lowerShellIndex η β with hLogLe44
  have hLogGap : lowerLog + 3 * β / 40 ≤ upperLog := by
    rw [haAux2, hLUpper, Real.log_mul (by norm_num) (by linarith), Real.log_mul (by norm_num) (by linarith)]
    have e1 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 1 + x by linarith)
    have e2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 - x by linarith)
    have hExpEqPow2 : (1 + x)⁻¹ ≤ 1 - x / 2 := by
      rw [inv_eq_one_div, div_le_iff₀ (by linarith)]
      nlinarith
    linarith
  have hLogLe16 : lowerLog ≤ betaLowerLog + 2 * β := by
    rw [haAux2, hLNonneg5, Real.log_mul (by norm_num) (by linarith), Real.log_mul (by norm_num) (by linarith)]
    have e1 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 1 - β by linarith)
    have e2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 - x by linarith)
    have hExpEqPow2 : (1 - β)⁻¹ ≤ 1 + 2 * β := by
      rw [inv_eq_one_div, div_le_iff₀ (by linarith)]
      nlinarith
    linarith
  have hCeilGe3 : lowerLog ≤ startIndex * η := by
    have := Int.le_ceil (lowerLog / η)
    rwa [div_le_iff₀ hη] at this
  have hCeilLt : (startIndex : ℝ) * η < lowerLog + η := by
    have := mul_lt_mul_of_pos_right (Int.ceil_lt_add_one (lowerLog / η)) hη
    rwa [add_mul, div_mul_cancel₀ _ hη.ne', one_mul] at this
  have hKCeilGe : betaLowerLog ≤ baseIndex * η := by
    have := Int.le_ceil (betaLowerLog / η)
    rwa [div_le_iff₀ hη] at this
  have hMEtaLe : (m : ℝ) * η ≤ β / 40 := (le_div_iff₀ hη).1 (Nat.floor_le (by positivity))
  have hMEtaGe : β / 40 - η ≤ (m : ℝ) * η := by
    have := Nat.sub_one_lt_floor (β / 40 / η)
    have := mul_lt_mul_of_pos_right this hη
    rw [sub_mul, div_mul_cancel₀ _ hη.ne', one_mul] at this
    linarith
  have hKLeExp : baseIndex ≤ startIndex := by
    rw [hLogLe44, hOneLe29]
    unfold lowerShellIndex
    exact Int.ceil_mono ((div_le_div_iff_of_pos_right hη).2
      (Real.log_le_log (by linarith) (by linarith)))
  have hEndIndexLeBaseAddCeil : startIndex + m ≤ baseIndex + ⌈β₀ / η⌉ := by
    have hIndexDiffLeBetaDivEta : ((startIndex + m - baseIndex : ℤ) : ℝ) ≤ β₀ / η := by
      rw [le_div_iff₀ hη]
      push_cast
      rw [sub_mul, add_mul]
      linarith
    have := hIndexDiffLeBetaDivEta.trans (Int.le_ceil (β₀ / η))
    have : startIndex + m - baseIndex ≤ ⌈β₀ / η⌉ := by exact_mod_cast this
    omega
  have hsub : Finset.Ico startIndex (startIndex + m) ⊆ Finset.Ico baseIndex (baseIndex + ⌈β₀ / η⌉) := Finset.Ico_subset_Ico hKLeExp hEndIndexLeBaseAddCeil
  have hT : ∀ k ∈ Finset.Ico startIndex (startIndex + m),
      β ^ 3 * r / 112000 ≤ (∑ t, (segmentOutput η β r h₀ t k : ℝ)) / segmentCount β r h₀ := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    have hStartIndexLeK : (startIndex : ℝ) ≤ k := by exact_mod_cast hk.1
    have hKSuccLeEndIndex : (k : ℝ) + 1 ≤ startIndex + m := by
      have : k + 1 ≤ startIndex + m := hk.2
      exact_mod_cast this
    refine average_count_lower_bound hN hTwoLeScaledBetaPow ?_ ?_
    · refine (Real.log_le_iff_le_exp (by linarith)).1 ?_
      have := mul_le_mul_of_nonneg_right hStartIndexLeK hη.le
      linarith
    · refine (Real.le_log_iff_exp_le (by linarith)).1 ?_
      have := mul_le_mul_of_nonneg_right hKSuccLeEndIndex hη.le
      rw [add_mul] at this
      linarith
  have hS1 := Finset.card_nsmul_le_sum _ _ _ hT
  rw [Int.card_Ico, show startIndex + (m : ℤ) - startIndex = m by ring, Int.toNat_natCast, nsmul_eq_mul] at hS1
  have hS2 := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (f := fun k => (∑ t, (segmentOutput η β r h₀ t k : ℝ)) / segmentCount β r h₀) (fun _ _ _ => by positivity)
  have hS := hS1.trans hS2
  have hB : 0 ≤ β ^ 3 * r / 112000 := by positivity
  have h4 : (β₀ / 5) ^ 4 ≤ β ^ 4 := pow_le_pow_left₀ (by positivity) hb1 4
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hFourthPowerMulR := mul_le_mul_of_nonneg_right h4 hr0
  calc 1 / 10 ^ 10 * β₀ ^ 4 * r ≤ (3 * β / 200) * (β ^ 3 * r / 112000) := by nlinarith
    _ ≤ ((m : ℝ) * η) * (β ^ 3 * r / 112000) := mul_le_mul_of_nonneg_right (by linarith) hB
    _ = η * ((m : ℝ) * (β ^ 3 * r / 112000)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hS hη.le

theorem shrinkBeta_bounds {β₀ : ℝ} (h0 : 0 < β₀) (h1 : β₀ ≤ 1 / 100) :
    β₀ / 5 ≤ reducedBeta β₀ ∧ 3 * reducedBeta β₀ ≤ β₀ ∧ reducedBeta β₀ ≤ 1 / 500 := by
  unfold reducedBeta
  refine ⟨le_min (by linarith) (by linarith), ?_, min_le_right _ _⟩
  have := min_le_left (β₀ / 3) (1 / 500)
  linarith

end ZetaTheory.SieveParams.IndexSize
