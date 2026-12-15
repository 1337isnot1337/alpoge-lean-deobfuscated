/- Reading edition
Bounds the number and total weight of selected subsets, identifies transformed Taylor
coefficients, and uses weighted shift flags to complete the final lifting step.
-/

import P.NumberFields.B.BoundedSlopeProofDependencies

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone NumberField HeightElimination

private theorem house_le_exp_log_house {F : Type} [Field F] [NumberField F] (x : 𝓞 F) :
    house (x : F) ≤ Real.exp (logHouse x) := by
  unfold logHouse
  rw [Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))]
  exact le_max_right _ _

private theorem singleton_frame_of_exists_one {A : LocalExpansionData} {C : Type} (ω : C → A.CoordPolynomial) (h : ∃ b, ω b = 1)
    (P : A.pairConsistencyIndicator) : IsFrameAtPrime P (fun _ : Unit => ω) := by
  obtain ⟨b, hb⟩ := h
  unfold IsFrameAtPrime IsFrame2
  rw [linearIndependent_unique_iff]
  intro h0
  have h1 := congr_fun h0 b
  simp [hb] at h1

private theorem mul_exp_le_exp_sub {a ℓ k r x z J H T Y f h : ℝ}
    (ha : a * Real.exp (ℓ * k) ≤ Real.exp T * h + Real.exp H) (hh : h ≤ Real.exp (Y + f))
    (hY : Y + z + f + T + (4 * r + 3) * x ≤ J) (hHeightLeJ2 : H + z + (4 * r + 3) * x ≤ J) (hx : 1 ≤ x)
    (hk : k ≤ r) :
    a * Real.exp (z + 2 * x) ≤ Real.exp (J - (ℓ + 4 * x) * k) := by
  have e1 : Real.exp T * Real.exp (Y + f) * Real.exp (z + 2 * x) ≤
      Real.exp (J - (4 * r + 1) * x) := by
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have e2 : Real.exp H * Real.exp (z + 2 * x) ≤ Real.exp (J - (4 * r + 1) * x) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have hExpLe : 2 * Real.exp (J - (4 * r + 1) * x) ≤ Real.exp (J - 4 * x * k) := by
    have h2 : (2 : ℝ) ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
    have h3 : Real.exp (J - (4 * r + 1) * x) * Real.exp x ≤ Real.exp (J - 4 * x * k) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith)
    nlinarith [Real.exp_pos (J - (4 * r + 1) * x)]
  have hExpSplit : Real.exp (J - (ℓ + 4 * x) * k) = Real.exp (J - 4 * x * k) * Real.exp (-(ℓ * k)) := by
    rw [← Real.exp_add]
    ring_nf
  have hExpMul : a * Real.exp (z + 2 * x) =
      a * Real.exp (ℓ * k) * Real.exp (z + 2 * x) * Real.exp (-(ℓ * k)) := by
    rw [mul_assoc a, mul_assoc a, mul_comm (Real.exp (ℓ * k)), mul_assoc, ← Real.exp_add]
    simp
  have hT := Real.exp_pos T
  have hz := Real.exp_pos (z + 2 * x)
  rw [hExpMul, hExpSplit]
  gcongr
  calc a * Real.exp (ℓ * k) * Real.exp (z + 2 * x)
      ≤ (Real.exp T * h + Real.exp H) * Real.exp (z + 2 * x) := by gcongr
    _ ≤ (Real.exp T * Real.exp (Y + f) + Real.exp H) * Real.exp (z + 2 * x) := by gcongr
    _ ≤ Real.exp (J - 4 * x * k) := by nlinarith

private theorem card_subsets_card_le_pow_succ (r : ℕ) : ∀ j : ℕ,
    (Finset.univ.filter fun I : Finset (Fin r) => I.card ≤ j).card ≤ (r + 1) ^ j
  | 0 => by
    calc _ ≤ ({∅} : Finset (Finset (Fin r))).card := by
          apply Finset.card_le_card
          intro I hI
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, nonpos_iff_eq_zero,
            Finset.card_eq_zero] at hI
          simp [hI]
      _ = (r + 1) ^ 0 := by simp
  | j + 1 => by
    have hsub : (Finset.univ.filter fun I : Finset (Fin r) => I.card ≤ j + 1) ⊆
        (Finset.univ.filter fun I : Finset (Fin r) => I.card ≤ j) ∪
          Finset.powersetCard (j + 1) Finset.univ := by
      intro I hI
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hI
      rcases Nat.lt_or_ge I.card (j + 1) with h | h
      · apply Finset.mem_union_left
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      · apply Finset.mem_union_right
        exact Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, by omega⟩
    calc _ ≤ _ := Finset.card_le_card hsub
      _ ≤ _ := Finset.card_union_le _ _
      _ ≤ (r + 1) ^ j + r ^ (j + 1) := by
          gcongr
          · exact card_subsets_card_le_pow_succ r j
          · rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
            exact Nat.choose_le_pow _ _
      _ ≤ (r + 1) ^ (j + 1) := by
          calc (r + 1) ^ j + r ^ (j + 1) = (r + 1) ^ j + r * r ^ j := by ring
            _ ≤ (r + 1) ^ j + r * (r + 1) ^ j := by gcongr; omega
            _ = (r + 1) ^ (j + 1) := by ring

private theorem card_nonempty_small_subsets_le (m r : ℕ) : Fintype.card (NonemptySmallSubsets m r) ≤ (r + 1) ^ m := by
  calc Fintype.card (NonemptySmallSubsets m r)
        ≤ (Finset.univ.filter fun I : Finset (Fin r) => I.card ≤ m).card := by
        rw [Fintype.card_subtype]
        apply Finset.card_le_card
        intro I
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        omega
    _ ≤ _ := card_subsets_card_le_pow_succ r m

section Flag
variable {F : Type} [Field F] [NumberField F] {r m : ℕ} {s : Fin r → 𝓞 F} {ℓ H T : ℝ}
  (Φ : WeightedPresentationData s m ℓ H T)

private theorem sum_flag_orders_le : ∑ I : AboveCutIndex Φ, flagRowOrder Φ I ≤ m * (r + 1) ^ m := by
  calc ∑ I : AboveCutIndex Φ, flagRowOrder Φ I ≤ ∑ _I : AboveCutIndex Φ, m :=
        Finset.sum_le_sum fun I _ => Nat.sub_le _ _
    _ = Fintype.card (AboveCutIndex Φ) * m := by simp
    _ ≤ (r + 1) ^ m * m :=
        Nat.mul_le_mul_right _ ((Fintype.card_subtype_le _).trans (card_nonempty_small_subsets_le m r))
    _ = m * (r + 1) ^ m := mul_comm _ _

private theorem flag_weighted_sum_nonneg (z : Finset (Fin r) → ℝ) (hz : ∀ I, 0 ≤ z I) :
    0 ≤ flagRowWeightedCost Φ z :=
  Finset.sum_nonneg fun I _ => mul_nonneg (Nat.cast_nonneg _) (hz _)

private theorem flag_weighted_sum_le (z : Finset (Fin r) → ℝ) {b : ℝ} (hb : 0 ≤ b) (hz : ∀ I, z I ≤ b) :
    flagRowWeightedCost Φ z ≤ ((m * (r + 1) ^ m : ℕ) : ℝ) * b := by
  calc flagRowWeightedCost Φ z ≤ ∑ I : AboveCutIndex Φ, (flagRowOrder Φ I : ℝ) * b :=
        Finset.sum_le_sum fun I _ => mul_le_mul_of_nonneg_left (hz _) (Nat.cast_nonneg _)
    _ = ((∑ I : AboveCutIndex Φ, flagRowOrder Φ I : ℕ) : ℝ) * b := by rw [Nat.cast_sum, Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast sum_flag_orders_le Φ) hb

private theorem flag_row_empty_eq_zero (I : AboveCutIndex Φ) : flagCoefficient Φ I ∅ = 0 := by
  unfold flagCoefficient
  refine Finset.sum_eq_zero fun I' _ => ?_
  have h1 : ¬ I'.1 ⊆ ∅ := by
    intro h
    have h2 := I'.2.1
    rw [Finset.subset_empty.mp h] at h2
    simp at h2
  simp [squarefreeMonomialDerivative, h1]

private theorem flag_row_sum_eq_taylor_coeff (I : AboveCutIndex Φ) (c : Finset (Fin r) → ℤ) :
    ∑ J, flagCoefficient Φ I J * (c J : 𝓞 F) = transformedTaylorCoeff s Φ.g I.1 c := by
  unfold flagCoefficient transformedTaylorCoeff
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun I' _ => Finset.sum_congr rfl fun J _ => ?_
  ring

private theorem swap_outer_orders (j : ℕ) :
    (Sum.elim (Sum.elim (fun _ : Unit => j + 1) (flagRowOrder Φ)) fun _ : Unit => j) ∘
      Equiv.swap (Sum.inl (Sum.inl ()) : (Unit ⊕ AboveCutIndex Φ) ⊕ Unit) (Sum.inr ()) =
      Sum.elim (Sum.elim (fun _ : Unit => j) (flagRowOrder Φ)) fun _ : Unit => j + 1 := by
  funext β
  rcases β with (⟨⟩ | I) | ⟨⟩
  · simp only [Function.comp_apply, Equiv.swap_apply_left, Sum.elim_inl, Sum.elim_inr]
  · rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)]
    rfl
  · simp only [Function.comp_apply, Equiv.swap_apply_right, Sum.elim_inl, Sum.elim_inr]

end Flag

private theorem prime_selection_step2 (hLogHouse2 : LogNormAndHouseBounds) (hBlockBound3 : DecrementOrderLift) {A : LocalExpansionData} {n : ℕ}
    (L : LiftParameters A n) (hU : L.ParameterConditions) {H T : ℝ} (G : WeightedIntegralPresentation A.F n (L.U ^ 13) H T)
    (hbase : L.Base (3 * L.x)) {m : ℕ} (Φ : WeightedPresentationData G.s m G.ℓ H T) {C : Type} [Fintype C]
    [DecidableEq C] (ω : C → A.CoordPolynomial) (z : C → ℝ) (D : ℝ) (c j : ℕ)
    (hcard : 2 ^ G.r + Fintype.card C + 2 ≤ L.N)
    (hEventually17 : ∀ l : Finset (Fin G.r) ⊕ C, L.x ≤ Sum.elim (blockOfSubmodules L.J (G.ℓ + 4 * L.x)) z l)
    (hFlagRowLe : ∀ I, flagRowOrder Φ I ≤ n) (hj : j + 1 ≤ n)
    (hsum : j + ∑ I, flagRowOrder Φ I + (j + 1) + 2 * n ≤ L.U) (hc : c + 7 * j + 10 ≤ L.U)
    (hIndexJ : 6 * ((L.U : ℝ) ^ 15 * L.x) ≤ L.J) (hx : 0 ≤ L.x) (hXLeScaled : L.x ≤ (L.U : ℝ) ^ 15 * L.x)
    (hD : 0 ≤ D - j * (L.J - 5 * L.x)) (hDegLe86 : 4 * D ≤ L.U * L.J)
    (h0 : L.AbcCriteria (Sum.elim (blockOfSubmodules L.J (G.ℓ + 4 * L.x)) z)
      (blockDiagWeights (Sum.elim (fun _ : Unit => squarefreeMonomialDerivative G.s ∅) (flagCoefficient Φ)) fun _ : Unit => ω)
      (Sum.elim (Sum.elim (fun _ : Unit => j) (flagRowOrder Φ)) fun _ : Unit => j + 1) D c) :
    ∀ k ≤ j, L.AbcCriteria (Sum.elim (blockOfSubmodules L.J (G.ℓ + 4 * L.x)) z)
      (blockDiagWeights (Sum.elim (fun _ : Unit => squarefreeMonomialDerivative G.s ∅) (flagCoefficient Φ)) fun _ : Unit => ω)
      (Sum.elim (Sum.elim (fun _ : Unit => j - k) (flagRowOrder Φ)) fun _ : Unit => j + 1)
      (D - k * (L.J - 5 * L.x)) (c + 7 * k) := by
  have hHouseOne2 : logHouse (1 : A.CoordPolynomial) ≤ L.J := by
    have h1 := (hLogHouse2 (1 : A.CoordPolynomial) 1).2.2.2.2.2.2.1 1 0 le_rfl (by simp)
    simp only [Int.cast_one] at h1
    linarith
  have hCardSum8 : Fintype.card (Finset (Fin G.r) ⊕ C) = 2 ^ G.r + Fintype.card C := by
    simp [Fintype.card_sum, Fintype.card_finset]
  have hGapNonneg : 0 ≤ L.J - 5 * L.x := by linarith
  intro k
  induction k with
  | zero =>
    intro _
    simpa using h0
  | succ k ih5 =>
    intro hk
    have hkSuccLe : (k : ℝ) + 1 ≤ j := by exact_mod_cast hk
    have hDiffNonneg : 0 ≤ D - k * (L.J - 5 * L.x) := by
      have h1 := mul_le_mul_of_nonneg_right (show (k : ℝ) ≤ j by linarith) hGapNonneg
      linarith
    have hDiffLe : D - k * (L.J - 5 * L.x) ≤ D := by
      have h1 : 0 ≤ (k : ℝ) * (L.J - 5 * L.x) := mul_nonneg (by positivity) hGapNonneg
      linarith
    have h := hBlockBound3 L hU hbase (Sum.elim (blockOfSubmodules L.J (G.ℓ + 4 * L.x)) z)
      (blockDiagWeights (Sum.elim (fun _ : Unit => squarefreeMonomialDerivative G.s ∅) (flagCoefficient Φ)) fun _ : Unit => ω)
      (Sum.elim (Sum.elim (fun _ : Unit => j - k) (flagRowOrder Φ)) fun _ : Unit => j + 1)
      (.inl (.inl ())) 1 (L.J - 5 * L.x) (D - k * (L.J - 5 * L.x)) (c + 7 * k)
      ⟨by rw [hCardSum8]; omega, hEventually17, by
        rintro ((⟨⟩ | I) | ⟨⟩)
        · simp only [Sum.elim_inl]
          omega
        · simp only [Sum.elim_inl, Sum.elim_inr]
          exact hFlagRowLe I
        · simp only [Sum.elim_inr]
          omega,
        by simp [Fintype.sum_sum_type]; omega, by rw [abs_of_nonneg hDiffNonneg]; linarith, by omega⟩
      (by rw [hCardSum8]; omega) (by simp [Fintype.sum_sum_type]; omega) (by simp; omega)
      one_ne_zero hHouseOne2 (by linarith) (by linarith) (fun N hN => ⟨Pi.single (.inl ∅) N,
        fun l => ?_, fun β => ?_⟩) (ih5 (by omega))
    · have hUpdateEq : Function.update
          (Sum.elim (Sum.elim (fun _ : Unit => j - k) (flagRowOrder Φ)) fun _ : Unit => j + 1)
          (.inl (.inl ()))
          ((Sum.elim (Sum.elim (fun _ : Unit => j - k) (flagRowOrder Φ)) fun _ : Unit => j + 1)
            (.inl (.inl ())) - 1) =
          Sum.elim (Sum.elim (fun _ : Unit => j - (k + 1)) (flagRowOrder Φ)) fun _ : Unit => j + 1
              := by
        funext β
        rcases β with (⟨⟩ | I) | ⟨⟩
        · simp [Function.update] <;> omega
        · simp [Function.update]
        · simp [Function.update]
      rw [hUpdateEq] at h
      convert h using 1
      push_cast
      ring
    · by_cases hl : l = .inl ∅
      · subst hl
        have h1 : |(N : ℝ)| * Real.exp (5 * L.x) ≤ Real.exp (L.J - 5 * L.x) *
            Real.exp (5 * L.x) := by gcongr
        rw [← Real.exp_add, sub_add_cancel] at h1
        simpa [blockOfSubmodules] using h1
      · simp [hl, Real.exp_nonneg]
    · rcases β with (⟨⟩ | I) | ⟨⟩
      · simp [tripleForm, blockDiagWeights, Pi.single_apply, squarefreeMonomialDerivative]
      · simp [tripleForm, blockDiagWeights, Pi.single_apply, flag_row_empty_eq_zero]
      · simp [tripleForm, blockDiagWeights, Pi.single_apply]

private theorem remove_zero_order_row_keep_flag (hMainStep6 : BasicOrderLiftProperties) {A : LocalExpansionData} {n : ℕ} (L : LiftParameters A n)
    (hU : L.ParameterConditions) {H T : ℝ} (G : WeightedIntegralPresentation A.F n (L.U ^ 13) H T) {m : ℕ}
    (Φ : WeightedPresentationData G.s m G.ℓ H T) {C : Type} [Fintype C] [DecidableEq C] (ω : C → A.CoordPolynomial) (z : C → ℝ)
    (D : ℝ) (c j : ℕ)
    (h0 : L.AbcCriteria (Sum.elim (blockOfSubmodules L.J (G.ℓ + 4 * L.x)) z)
      (blockDiagWeights (Sum.elim (fun _ : Unit => squarefreeMonomialDerivative G.s ∅) (flagCoefficient Φ)) fun _ : Unit => ω)
      (Sum.elim (Sum.elim (fun _ : Unit => j - j) (flagRowOrder Φ)) fun _ : Unit => j + 1) D c) :
    L.AbcCriteria (Sum.elim (blockOfSubmodules L.J (G.ℓ + 4 * L.x)) z) (blockDiagWeights (flagCoefficient Φ) fun _ : Unit => ω)
      (Sum.elim (flagRowOrder Φ) fun _ : Unit => j + 1) D c := by
  have h := ((hMainStep6 L hU _ _ _ _ _).2 h0).2.2.2.1 (τ := AboveCutIndex Φ ⊕ Unit)
    (Sum.elim (Sum.inl ∘ Sum.inr) Sum.inr) ?_ ?_
  · convert h using 1
    · funext β l
      rcases β with I | ⟨⟩ <;> rcases l with J | b <;> rfl
    · funext β
      rcases β with I | ⟨⟩ <;> rfl
  · intro a b hab
    rcases a with I | ⟨⟩ <;> rcases b with I' | ⟨⟩ <;> simp_all
  · rintro ((⟨⟩ | I) | ⟨⟩) h
    · simp
    · exact absurd ⟨Sum.inl I, rfl⟩ h
    · exact absurd ⟨Sum.inr (), rfl⟩ h

private theorem four_mul_sub_le_of_le_div_twentyfive {a b c : ℝ} (h1 : a ≤ c / 25) (h2 : 0 ≤ b) (h3 : 0 ≤ c) :
    4 * (a - b) ≤ c := by
  linarith

private theorem four_mul_abs_le_of_le_div_twentyfive {a c : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ c / 25) (h3 : 0 ≤ c) : 4 * |a| ≤ c :=
    by
  rw [abs_of_nonneg h0]
  linarith

private theorem final_lift_parameter_bounds {A : LocalExpansionData} {n : ℕ} (L : LiftParameters A n) (hU : L.ParameterConditions) :
    (100 : ℝ) ≤ L.U ∧ (1 : ℝ) ≤ n ∧ 10 * (n : ℝ) ≤ L.U ∧ (L.U : ℝ) ≤ L.x ∧
      100 * ((L.U : ℝ) ^ 15 * L.x) ≤ L.J ∧ (L.U : ℝ) * L.x ≤ (L.U : ℝ) ^ 15 * L.x := by
  have hUGe : (100 : ℝ) ≤ L.U := by exact_mod_cast hU.sizes2.1
  have hUx : (L.U : ℝ) ≤ L.x := hU.size.2.2.2
  have hx0 : 0 ≤ L.x := by linarith
  have h1 : 100 * (L.U : ℝ) ^ 15 ≤ (L.U : ℝ) ^ 36 := by
    have h2 : (L.U : ℝ) ≤ (L.U : ℝ) ^ 21 := le_self_pow₀ (by linarith) (by norm_num)
    have h3 : (L.U : ℝ) ^ 36 = (L.U : ℝ) ^ 15 * (L.U : ℝ) ^ 21 := by ring
    rw [h3]
    nlinarith [pow_nonneg (show (0 : ℝ) ≤ L.U by linarith) 15]
  have h4 := mul_le_mul_of_nonneg_right h1 hx0
  have h5 : 0 ≤ (L.U : ℝ) ^ 36 * L.H := mul_nonneg (by positivity) (by linarith [hU.size.2.2.1])
  have hOneLePow : (1 : ℝ) ≤ (L.U : ℝ) ^ 15 := one_le_pow₀ (by linarith)
  refine ⟨hUGe, by exact_mod_cast hU.sizes2.2.1, by exact_mod_cast hU.sizes2.2.2, hUx, ?_, ?_⟩
  · nlinarith [hU.size.1]
  · have h7 : (L.U : ℝ) ≤ (L.U : ℝ) ^ 15 := le_self_pow₀ (by linarith) (by norm_num)
    exact mul_le_mul_of_nonneg_right h7 hx0

set_option maxHeartbeats 1000000 in
theorem lift_final_step : chainPrimeSelectionReduction := by
  intro hFlat hLogHouse2 hOrder hMoveBlocks hAnalytic hBlockBound3 hRelation flag_step_estimate hMainStep6 A n L hU H T G c₀ hSizeParams C _ _
    ω z z₀ hBase4 hω hxz hcard hzJ
  obtain ⟨hUGe, hn1, hUpperBound, hUx, hJx, hWitnessSpec⟩ := final_lift_parameter_bounds L hU
  have hx0 : 0 ≤ L.x := by linarith
  have hx1 : 1 ≤ L.x := by linarith
  have hUxNonneg : 0 ≤ (L.U : ℝ) ^ 15 * L.x := mul_nonneg (by positivity) hx0
  have hXLeScaled : L.x ≤ (L.U : ℝ) ^ 15 * L.x := by
    have h1 := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ L.U by linarith) hx0
    linarith
  have hJNonneg : 0 ≤ L.J := by linarith
  have hκ : L.S.κ ≤ 2 / 5 * (L.S.lam : ℝ) ^ 2 := hU.lam.2.2
  have hFourHLeJ : 4 * H ≤ L.J := hSizeParams.size.1
  have hTNonneg : 0 ≤ T := hSizeParams.size.2.1
  have hEightT : 8 * T ≤ L.J := hSizeParams.size.2.2
  have hNPos : 0 < n := hU.sizes2.2.1
  have hHouseNonneg2 : ∀ b, 0 ≤ logHouse (ω b) := fun b => (hLogHouse2 (ω b) 1).1.trans (hLogHouse2 (ω b) 1).2.1
  obtain ⟨b₀, hb₀⟩ := hBase4
  have hz₀ : L.x ≤ z₀ := by linarith [(hxz b₀).1, (hxz b₀).2, hHouseNonneg2 b₀]
  obtain ⟨P, hP⟩ : ∃ P, (G.r + 1) ^ n = P := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, n * (c₀ + 1) * P = M := ⟨_, rfl⟩
  have hP1 : 1 ≤ P := hP ▸ Nat.one_le_pow _ _ (by omega)
  have hNPLe : n * P ≤ M := by
    rw [← hM, mul_right_comm]
    exact Nat.le_mul_of_pos_right _ (by omega)
  have hNLeNP : n ≤ n * P := Nat.le_mul_of_pos_right n hP1
  have hPLe4 : P ≤ n * P := Nat.le_mul_of_pos_left P hNPos
  have hMLeNM : M ≤ n * M := Nat.le_mul_of_pos_left M hNPos
  have hMU : 100 * (n * M) ≤ L.U := by
    calc 100 * (n * M) = 100 * n ^ 2 * (c₀ + 1) * (G.r + 1) ^ n := by rw [← hM, ← hP]; ring
      _ ≤ L.U := hSizeParams.count.2
  have hRLeP : G.r + 1 ≤ P := by
    rw [← hP]
    exact Nat.le_self_pow (by omega) _
  have h35M : 35 * n * (c₀ + 1) * (G.r + 1) ^ n = 35 * M := by rw [← hM, ← hP]; ring
  have h12M : 12 * n * (c₀ + 1) * (G.r + 1) ^ n = 12 * M := by rw [← hM, ← hP]; ring
  have h10NP : 10 * n * (G.r + 1) ^ n = 10 * (n * P) := by rw [← hP]; ring
  have h40NM : 40 * n ^ 2 * (c₀ + 1) * (G.r + 1) ^ n = 40 * (n * M) := by rw [← hM, ← hP]; ring
  have hHundredNPLeU : 100 * ((n * P : ℕ) : ℝ) ≤ L.U := by exact_mod_cast (by omega : 100 * (n * P) ≤ L.U)
  have hNCast : (n : ℝ) ≤ ((n * P : ℕ) : ℝ) := by exact_mod_cast hNLeNP
  have hrx : (4 * (G.r : ℝ) + 3) * L.x ≤ (L.U : ℝ) ^ 15 * L.x := by
    have h1 : 4 * (G.r : ℝ) + 3 ≤ L.U := by exact_mod_cast (by omega : 4 * G.r + 3 ≤ L.U)
    have h2 := mul_le_mul_of_nonneg_right h1 hx0
    linarith
  have hXTermNonneg : 0 ≤ (4 * (G.r : ℝ) + 3) * L.x := mul_nonneg (by positivity) hx0
  have hULarge : 100 * ((G.r : ℝ) + 1) ≤ L.U := by exact_mod_cast (by omega : 100 * (G.r + 1) ≤ L.U)
  have hCardSum8 : Fintype.card (Finset (Fin G.r) ⊕ C) = 2 ^ G.r + Fintype.card C := by
    simp [Fintype.card_sum, Fintype.card_finset]
  have hℓ : 0 ≤ G.ℓ ∧ G.ℓ * G.r ≤ H := G.weight
  have hCardLeR : ∀ I : Finset (Fin G.r), (I.card : ℝ) ≤ G.r := fun I => by
    exact_mod_cast (by simpa using Finset.card_le_univ I)
  have hXLeBlock : ∀ I : Finset (Fin G.r), L.x ≤ blockOfSubmodules L.J (G.ℓ + 4 * L.x) I := by
    intro I
    have a1 := mul_le_mul_of_nonneg_left (hCardLeR I) hℓ.1
    have a2 := mul_le_mul_of_nonneg_left (hCardLeR I) hx0
    unfold blockOfSubmodules
    nlinarith
  have hBlockLe : ∀ I : Finset (Fin G.r), blockOfSubmodules L.J (G.ℓ + 4 * L.x) I ≤ L.J := by
    intro I
    have a1 : 0 ≤ (G.ℓ + 4 * L.x) * I.card := mul_nonneg (by linarith) (by positivity)
    unfold blockOfSubmodules
    linarith
  have hEventually17 : ∀ l : Finset (Fin G.r) ⊕ C, L.x ≤ Sum.elim (blockOfSubmodules L.J (G.ℓ + 4 * L.x)) z l := by
    rintro (I | b)
    exacts [hXLeBlock I, (hxz b).1]
  have hBlockSum : ∀ b, (L.J - z₀ - T - (4 * (G.r : ℝ) + 3) * L.x) + z b + logHouse (ω b) + T + (4 * (G.r : ℝ)
      + 3) * L.x ≤ L.J := by
    intro b
    linarith [(hxz b).2]
  have hHeightLeJ2 : ∀ b, H + z b + (4 * (G.r : ℝ) + 3) * L.x ≤ L.J := by
    intro b
    linarith [(hxz b).2, hHouseNonneg2 b]
  have hUXLe : (L.U : ℝ) ^ 15 * L.x ≤ (L.J - z₀ - T - (4 * (G.r : ℝ) + 3) * L.x) := by linarith
  have hGapLe : (L.J - z₀ - T - (4 * (G.r : ℝ) + 3) * L.x) ≤ 2 * L.J := by linarith
  rw [h35M]
  intro j
  induction j with
  | zero =>
    intro _
    have h0 := (hMainStep6 L hU z (fun _ : Unit => ω) 0 0 0).1 (singleton_frame_of_exists_one ω ⟨b₀, hb₀⟩)
    simp only [Nat.cast_zero, zero_mul]
    exact h0
  | succ j ih =>
    intro hj
    have hj' : j < n := hj
    have hJLeN : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
    have hj0 : (0 : ℝ) ≤ j := by positivity
    have hY := ih (by omega)
    have hX := hRelation L hU G c₀ hSizeParams j hj'
    rw [h12M] at hX
    have hStepMulLe : j * (35 * M) + 35 * M ≤ 35 * (n * M) := by
      calc j * (35 * M) + 35 * M = (j + 1) * (35 * M) := by ring
        _ ≤ n * (35 * M) := Nat.mul_le_mul_right _ hj
        _ = 35 * (n * M) := by ring
    have hFlagSumLe : ∑ I : AboveCutIndex (G.flag j hj'), flagRowOrder (G.flag j hj') I ≤ n * P := by
      refine (sum_flag_orders_le (G.flag j hj')).trans ?_
      rw [← hP]
      exact Nat.mul_le_mul hj (Nat.pow_le_pow_right (by omega) hj)
    have hEachLeN : ∀ I, flagRowOrder (G.flag j hj') I ≤ n := fun I => (Nat.sub_le _ _).trans hj
    have hWeightNonneg5 : 0 ≤ flagRowWeightedCost (G.flag j hj') (blockOfSubmodules L.J (G.ℓ + 4 * L.x)) := flag_weighted_sum_nonneg
        _ _ fun I => hx0.trans (hXLeBlock I)
    have hWeightLe7 : flagRowWeightedCost (G.flag j hj') (blockOfSubmodules L.J (G.ℓ + 4 * L.x)) ≤ ((n * P : ℕ) : ℝ) * L.J
        := by
      refine (flag_weighted_sum_le _ _ hJNonneg hBlockLe).trans (mul_le_mul_of_nonneg_right ?_ hJNonneg)
      rw [← hP]
      exact_mod_cast Nat.mul_le_mul hj (Nat.pow_le_pow_right (by omega) hj)
    have hCostNonneg : 0 ≤ (((j : ℝ) + 1) * L.J + flagRowWeightedCost (G.flag j hj') (blockOfSubmodules L.J (G.ℓ + 4 * L.x))
        + (j : ℝ) * (z₀ + T)) :=
      add_nonneg (add_nonneg (mul_nonneg (by linarith) hJNonneg) hWeightNonneg5) (mul_nonneg hj0 (by linarith))
    have hCostBound2 : (((j : ℝ) + 1) * L.J + flagRowWeightedCost (G.flag j hj') (blockOfSubmodules L.J (G.ℓ + 4 * L.x)) + (j
        : ℝ) * (z₀ + T)) ≤ L.U * L.J / 25 := by
      have a1 := mul_le_mul_of_nonneg_right hJLeN hJNonneg
      have a2 : (j : ℝ) * (z₀ + T) ≤ n * L.J := by
        have h1 := mul_le_mul_of_nonneg_left (show z₀ + T ≤ L.J by linarith) hj0
        have h2 := mul_le_mul_of_nonneg_right (show (j : ℝ) ≤ n by linarith) hJNonneg
        linarith
      have a3 := mul_le_mul_of_nonneg_right hNCast hJNonneg
      have hMulLe := mul_le_mul_of_nonneg_right hHundredNPLeU hJNonneg
      linarith
    have hsum : L.AbcCriteria (Sum.elim (blockOfSubmodules L.J (G.ℓ + 4 * L.x)) z) (blockDiagWeights (Sum.elim (fun _ :
        Unit => squarefreeMonomialDerivative G.s ∅) (flagCoefficient (G.flag j hj'))) fun _ : Unit => ω)
        (Sum.elim (Sum.elim (fun _ : Unit => j + 1) (flagRowOrder (G.flag j hj'))) fun _ : Unit => j)
        (((j : ℝ) + 1) * L.J + flagRowWeightedCost (G.flag j hj') (blockOfSubmodules L.J (G.ℓ + 4 * L.x)) + (j : ℝ) *
            (z₀ + T)) (12 * M + j * (35 * M) + 2) := by
      refine ((hMainStep6 L hU _ _ _ _ _).2 hX).2.2.2.2.2 _ _ _ _ _ ?_ hY
      refine ⟨by rw [hCardSum8]; omega, hEventually17, ?_, ?_, by omega⟩
      · refine ((hOrder L.S (Sum.elim (Sum.elim (fun _ : Unit => j + 1) (flagRowOrder (G.flag j hj')))
          fun _ : Unit => j) ?_).2.1).trans ?_
        · rintro ((⟨⟩ | I) | ⟨⟩)
          · simp only [Sum.elim_inl]
            omega
          · simp only [Sum.elim_inl, Sum.elim_inr]
            exact hEachLeN I
          · simp only [Sum.elim_inr]
            omega
        · have h1 : (∑ α, (Sum.elim (Sum.elim (fun _ : Unit => j + 1) (flagRowOrder (G.flag j hj')))
              (fun _ : Unit => j) α) : ℕ) ≤ L.U := by
            simp [Fintype.sum_sum_type]
            omega
          exact_mod_cast h1
      · have hΛ : 0 ≤ (L.S.lam : ℝ) ^ 2 * L.J := by positivity
        have hcR : ((12 * M + j * (35 * M) + 1 : ℕ) : ℝ) ≤ L.U := by
          exact_mod_cast (by omega : 12 * M + j * (35 * M) + 1 ≤ L.U)
        have hUPos : (0 : ℝ) < L.U := by linarith
        have hl : ((12 * M + j * (35 * M) + 1 : ℕ) : ℝ) * L.transferCost ≤ (L.S.lam : ℝ) ^ 2 * L.J := by
          unfold LiftParameters.transferCost
          calc _ ≤ (L.U : ℝ) * ((L.S.lam : ℝ) ^ 2 * L.J / L.U) :=
                mul_le_mul_of_nonneg_right hcR (div_nonneg hΛ hUPos.le)
            _ = _ := by field_simp
        have hk := mul_le_mul_of_nonneg_right hκ hCostNonneg
        have hk' := mul_le_mul_of_nonneg_left hCostBound2 (show 0 ≤ (L.S.lam : ℝ) ^ 2 by positivity)
        have hMulLeTop := mul_le_mul_of_nonneg_right hUGe hΛ
        unfold LiftParameters.top
        linarith
    have hShiftLe : ((j : ℝ) + 1) * (z₀ + T) + (4 * (G.r : ℝ) + 3 + 5 * j) * L.x ≤ n * L.J := by
      have a1 := mul_le_mul hJLeN (show z₀ + T ≤ L.J / 2 by linarith) (by linarith) (by linarith)
      have a2 : (4 * (G.r : ℝ) + 3 + 5 * j) * L.x ≤ L.J / 2 := by
        have h1 : 4 * (G.r : ℝ) + 3 + 5 * j ≤ L.U := by
          have : 100 * ((G.r : ℝ) + 1) ≤ L.U := hULarge
          linarith
        have := mul_le_mul_of_nonneg_right h1 hx0
        linarith
      have a3 := mul_le_mul_of_nonneg_right hn1 hJNonneg
      linarith
    have hBaseCostLe : 12 * M + j * (35 * M) + 2 + 1 + 7 * j ≤ 40 * (n * M) := by omega
    have hTotalCostLe : 12 * M + j * (35 * M) + 2 + 1 + 7 * j + 10 * (n * P) + 1 ≤
        j * (35 * M) + 35 * M := by omega
    have hCostBound : (((j : ℝ) + 1) * L.J + flagRowWeightedCost (G.flag j hj') (blockOfSubmodules L.J (G.ℓ + 4 * L.x)) + (j
        : ℝ) * (z₀ + T)) - (L.J - z₀ - T - (4 * (G.r : ℝ) + 3) * L.x) - j * (L.J - 5 * L.x) =
        flagRowWeightedCost (G.flag j hj') (blockOfSubmodules L.J (G.ℓ + 4 * L.x)) + (((j : ℝ) + 1) * (z₀ + T) + (4 *
            (G.r : ℝ) + 3 + 5 * j) * L.x) := by ring
    have hShiftNonneg : 0 ≤ ((j : ℝ) + 1) * (z₀ + T) + (4 * (G.r : ℝ) + 3 + 5 * j) * L.x :=
      add_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_nonneg (by positivity) hx0)
    have hs1 : j + ∑ I, flagRowOrder (G.flag j hj') I + (j + 1) + 2 * n ≤ L.U := by omega
    have hULe : 12 * M + j * (35 * M) + 2 + 1 + 7 * j + 10 ≤ L.U := by omega
    have hSixUXLe : 6 * ((L.U : ℝ) ^ 15 * L.x) ≤ L.J := by linarith
    have hCostNonneg2 : 0 ≤ (((j : ℝ) + 1) * L.J + flagRowWeightedCost (G.flag j hj') (blockOfSubmodules L.J (G.ℓ + 4 * L.x))
        + (j : ℝ) * (z₀ + T)) - (L.J - z₀ - T - (4 * (G.r : ℝ) + 3) * L.x) - j * (L.J - 5 * L.x)
        := by
      rw [hCostBound]
      exact add_nonneg hWeightNonneg5 hShiftNonneg
    have hFourTotalLe : 4 * ((((j : ℝ) + 1) * L.J + flagRowWeightedCost (G.flag j hj') (blockOfSubmodules L.J (G.ℓ + 4 *
        L.x)) + (j : ℝ) * (z₀ + T)) - (L.J - z₀ - T - (4 * (G.r : ℝ) + 3) * L.x)) ≤ L.U * L.J :=
      four_mul_sub_le_of_le_div_twentyfive hCostBound2 (hUxNonneg.trans hUXLe) (mul_nonneg (by positivity) hJNonneg)
    have hR1 : Fintype.card (Finset (Fin G.r) ⊕ C) + 1 ≤ L.N := by rw [hCardSum8]; omega
    have hWeightSum : ∑ α, (Sum.elim (Sum.elim (fun _ : Unit => j + 1) (flagRowOrder (G.flag j hj')))
        (fun _ : Unit => j) α) + n ≤ L.U := by
      simp [Fintype.sum_sum_type]
      omega
    have hAbsBound : 4 * |(((j : ℝ) + 1) * L.J + flagRowWeightedCost (G.flag j hj') (blockOfSubmodules L.J (G.ℓ + 4 * L.x))
        + (j : ℝ) * (z₀ + T))| ≤ L.U * L.J :=
      four_mul_abs_le_of_le_div_twentyfive hCostNonneg hCostBound2 (mul_nonneg (by positivity) hJNonneg)
    have hUBound : 12 * M + j * (35 * M) + 2 - 5 + 10 ≤ L.U := by omega
    have hWeightEach : ∀ α, (Sum.elim (Sum.elim (fun _ : Unit => j + 1) (flagRowOrder (G.flag j hj')))
        (fun _ : Unit => j) α) ≤ n := by
      rintro ((⟨⟩ | I) | ⟨⟩)
      · simp only [Sum.elim_inl]
        omega
      · simp only [Sum.elim_inl, Sum.elim_inr]
        exact hEachLeN I
      · simp only [Sum.elim_inr]
        omega
    have hCardLeN : Fintype.card (Finset (Fin G.r)) + Fintype.card C ≤ L.N := by
      simp only [Fintype.card_finset, Fintype.card_fin]
      omega
    have hMoved := hMoveBlocks L hU (blockOfSubmodules L.J (G.ℓ + 4 * L.x)) z (Sum.elim (fun _ : Unit => squarefreeMonomialDerivative G.s
        ∅) (flagCoefficient (G.flag j hj')))
      (fun _ : Unit => ω) (fun _ : Unit => (Sum.inl () : Unit ⊕ AboveCutIndex (G.flag j hj'))) (fun _ :
          Unit => ())
      (L.J - z₀ - T - (4 * (G.r : ℝ) + 3) * L.x) hCardLeN (by
        intro N hN b
        have hfl : HasConstantTaylorJet (j + 1) ((N : A.CoordPolynomial) * ω b) :=
          (hFlat A.CoordPolynomial n).2.2 (j + 1) _ hj ((hFlat A.CoordPolynomial n).2.1 _ _ ((hFlat A.CoordPolynomial n).1 N) (hω b)).2.2
        obtain ⟨c, hcMem, hcFlat, hwt⟩ := (G.flag j hj').flat _ hfl
        refine ⟨c, fun I => ?_, fun α => ?_⟩
        · have hlh : logHouse ((N : A.CoordPolynomial) * ω b) ≤ (L.J - z₀ - T - (4 * (G.r : ℝ) + 3) * L.x) + logHouse (ω b)
            := by
            have h1 := (hLogHouse2 (N : A.CoordPolynomial) (ω b)).2.2.1
            have h2 := (hLogHouse2 (1 : A.CoordPolynomial) 1).2.2.2.2.2.2.1 N _ (hUxNonneg.trans hUXLe) hN
            exact h1.trans (add_le_add h2 le_rfl)
          exact mul_exp_le_exp_sub (hwt I) ((house_le_exp_log_house _).trans (Real.exp_le_exp.mpr hlh)) (hBlockSum b)
            (hHeightLeJ2 b) hx1 (hCardLeR I)
        · rcases α with ⟨⟩ | I
          · have h1 : tripleForm (Sum.elim (fun _ : Unit => squarefreeMonomialDerivative G.s ∅) (flagCoefficient (G.flag j hj')))
              (.inl ()) c =
                (N : A.CoordPolynomial) * ω b := by
              rw [← hcMem]
              exact Finset.sum_congr rfl fun l _ => mul_comm _ _
            rw [h1]
            simp
          · have h1 : tripleForm (Sum.elim (fun _ : Unit => squarefreeMonomialDerivative G.s ∅) (flagCoefficient (G.flag j hj')))
              (.inr I) c = 0 := by
              rw [← hcFlat I.1 I.2]
              exact flag_row_sum_eq_taylor_coeff _ I c
            rw [h1]
            simp)
    have hWeightEq : (Sum.elim (Sum.elim (fun _ : Unit => j + 1) (flagRowOrder (G.flag j hj'))) fun _ :
        Unit => j) (Sum.inr ()) + 1 = (Sum.elim (Sum.elim (fun _ : Unit => j + 1) (flagRowOrder
        (G.flag j hj'))) fun _ : Unit => j) (Sum.inl (Sum.inl ())) := rfl
    have hStepInv : L.HasLabelSymmetry (Sum.elim (blockOfSubmodules L.J (G.ℓ + 4 * L.x)) z) (blockDiagWeights (Sum.elim (fun _ :
        Unit => squarefreeMonomialDerivative G.s ∅) (flagCoefficient (G.flag j hj'))) fun _ : Unit => ω)
        (fun _ : Unit => (Sum.inl (Sum.inl ()) : (Unit ⊕ AboveCutIndex (G.flag j hj')) ⊕ Unit))
        (fun _ : Unit => (Sum.inr () : (Unit ⊕ AboveCutIndex (G.flag j hj')) ⊕ Unit))
        (L.J - z₀ - T - (4 * (G.r : ℝ) + 3) * L.x) := hMoved
    have hAnalyticStep := hAnalytic L hU (Sum.elim (blockOfSubmodules L.J (G.ℓ + 4 * L.x)) z) (blockDiagWeights (Sum.elim (fun _
        : Unit => squarefreeMonomialDerivative G.s ∅) (flagCoefficient (G.flag j hj'))) fun _ : Unit => ω)
      (Sum.elim (Sum.elim (fun _ : Unit => j + 1) (flagRowOrder (G.flag j hj'))) fun _ : Unit => j)
      (.inl (.inl ())) (.inr ()) (L.J - z₀ - T - (4 * (G.r : ℝ) + 3) * L.x) (((j : ℝ) + 1) * L.J +
          flagRowWeightedCost (G.flag j hj') (blockOfSubmodules L.J (G.ℓ + 4 * L.x)) + (j : ℝ) * (z₀ + T)) (12 * M +
          j * (35 * M) + 2)
      ⟨hR1, hEventually17, hWeightEach, hWeightSum, hAbsBound, hUBound⟩
      hWeightEq hStepInv hUXLe hGapLe hsum
    rw [swap_outer_orders (G.flag j hj') j] at hAnalyticStep
    have hFieldEst := prime_selection_step2 hLogHouse2 hBlockBound3 L hU G hSizeParams.base.1 (G.flag j hj') ω z ((((j : ℝ) + 1) *
        L.J + flagRowWeightedCost (G.flag j hj') (blockOfSubmodules L.J (G.ℓ + 4 * L.x)) + (j : ℝ) * (z₀ + T)) - (L.J
        - z₀ - T - (4 * (G.r : ℝ) + 3) * L.x)) ((12 * M + j * (35 * M) + 2) + 1) j
      hcard hEventually17 hEachLeN hj hs1 hULe hSixUXLe hx0 hXLeScaled hCostNonneg2 hFourTotalLe hAnalyticStep j le_rfl
    have hMainStep := remove_zero_order_row_keep_flag hMainStep6 L hU G (G.flag j hj') ω z _ _ j hFieldEst
    have hFlagStep := flag_step_estimate L hU G c₀ hSizeParams j hj' ω z (j + 1) (12 * M + j * (35 * M) + 2 + 1 + 7 * j)
      (((j : ℝ) + 1) * (z₀ + T) + (4 * (G.r : ℝ) + 3 + 5 * j) * L.x) hcard (fun b => (hxz b).1) hj
      (by rw [abs_of_nonneg hShiftNonneg]; exact hShiftLe) (by rw [h40NM]; exact hBaseCostLe) (by
        convert hMainStep using 2
        rw [hCostBound]
        ring)
    clear hMainStep hFieldEst hAnalyticStep hsum hMoved hStepInv hX hY
    rw [h10NP] at hFlagStep
    have hWidthLeUPow : (4 * (G.r : ℝ) + 3 + 5 * j) * L.x ≤ (L.U : ℝ) ^ 30 * L.x := by
      have h1 : (L.U : ℝ) ≤ (L.U : ℝ) ^ 30 := le_self_pow₀ (by linarith) (by norm_num)
      have h2 : 4 * (G.r : ℝ) + 3 + 5 * j ≤ L.U := by linarith
      exact mul_le_mul_of_nonneg_right (h2.trans h1) hx0
    have hsub := ((hMainStep6 L hU _ _ _ _ _).2 hFlagStep).2.1
    refine ((hMainStep6 L hU _ _ _ _ _).2 hsub).1 _ _ ?_ ?_
    · push_cast
      linarith
    · rw [show (j + 1) * (35 * M) = j * (35 * M) + 35 * M by ring]
      exact hTotalCostLe

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
