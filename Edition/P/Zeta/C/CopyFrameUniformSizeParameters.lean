/- Reading edition
Verifies size parameters for five profiles at three moduli, checks height approximation at
depth 2r, and shows that scaling by at most one preserves profile bounds.
-/

module
public import P.Zeta.W.WeightedBoxSumCombinations
public import P.Zeta.F.FixedSiteProfileQuadraticIdentity
public import P.Zeta.S.SliceRestrictionAndDigitInvariance
public import P.Zeta.S.ScaleParameterNumericBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.CopyFrameEstimates.UniformSizeParameters
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

section StepBounds3

variable {E : ZeroDensityData2 L}

theorem one_le_y5 (sc : InfiniteDepthScaling) : 1 ≤ sc.Y := by
  obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have := sc.ω.weightSum3
    rw [h, Finset.sum_empty] at this
    norm_num at this
  have h7 : (7 : ℝ) ≤ (P : ℕ) := by exact_mod_cast sc.ω.primeGe P hP
  linarith [(sc.bounded2 P hP).2]

theorem one_le_upsilon (E : ZeroDensityData2 L) : 1 ≤ E.Υ := Nat.one_le_pow _ _ (Nat.pos_of_ne_zero E.p.1.P.prop.ne_zero)

theorem five_le_z (E : ZeroDensityData2 L) : (5 : ℝ) ≤ E.Z := by
  have hc : Fintype.card E.w.D = Nat.card (L ≃ₐ[ℚ] L) := by
    rw [IsGalois.card_aut_eq_finrank, Module.finrank_eq_card_basis E.w.b]
  have hd : 1 ≤ Fintype.card E.w.D := by
    rw [hc]
    exact Nat.card_pos
  have h5 : (5 : ℝ) ≤ ((E.p.1.P : ℕ) : ℝ) := by exact_mod_cast E.primeBound
  calc (5 : ℝ) ≤ ((E.p.1.P : ℕ) : ℝ) := h5
    _ ≤ ((E.p.1.P : ℕ) : ℝ) ^ Fintype.card E.w.D := le_self_pow₀ (by linarith) (by omega)
    _ ≤ E.Z := E.pow_le

theorem exp_z_sq_le_top (E : ZeroDensityData2 L) : Real.exp (E.Z ^ 2) ≤ (E.top : ℝ) := by
  have hEData := five_le_z E
  have hP : (3 : ℝ) ≤ ((E.p.1.P : ℕ) : ℝ) := by
    have := E.primeBound
    exact_mod_cast (by omega : 3 ≤ (E.p.1.P : ℕ))
  have hZSqLeCeil : E.Z ^ 2 ≤ (⌈E.Z ^ 5⌉₊ : ℝ) :=
    le_trans (pow_le_pow_right₀ (by linarith) (by norm_num)) (Nat.le_ceil _)
  calc Real.exp (E.Z ^ 2) ≤ Real.exp (⌈E.Z ^ 5⌉₊ : ℝ) := Real.exp_le_exp.2 hZSqLeCeil
    _ = Real.exp 1 ^ ⌈E.Z ^ 5⌉₊ := (Real.exp_one_pow _).symm
    _ ≤ ((E.p.1.P : ℕ) : ℝ) ^ ⌈E.Z ^ 5⌉₊ :=
        pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) _
    _ = (E.top : ℝ) := by
        simp only [ZeroDensityData2.top, Nat.cast_pow]

theorem q_mul_upsilon_le_top (F : E.CopyFrame) : F.q * E.Υ ≤ E.top := by
  have h : ((F.q * E.Υ : ℕ) : ℝ) ≤ (E.top : ℝ) := by
    push_cast
    exact F.q_le_integrated_column_dimension.trans (exp_z_sq_le_top E)
  exact_mod_cast h

theorem height_approx_top (E : ZeroDensityData2 L) {m r q : ℕ} (h : E.AdmissibleModulus m r q) : E.AdmissibleModulus m r E.top := by
  obtain ⟨h1, h2, h3⟩ := h
  have hOneLeUpsilon5 : 1 ≤ E.Υ := one_le_upsilon E
  have hq : q ≤ E.top := by
    rcases h3 with h3 | h3
    · exact le_trans (Nat.le_mul_of_pos_right q hOneLeUpsilon5) h3
    · exact h3.le
  exact ⟨le_trans h1 (by exact_mod_cast hq), le_trans h2 hq, Or.inr rfl⟩

theorem height_approx_q (F : E.CopyFrame) : E.AdmissibleModulus F.m (2 * F.r) F.q := by
  obtain ⟨h1, h2, h3⟩ := F.side
  have hOneLeUpsilon5 : 1 ≤ E.Υ := one_le_upsilon E
  have hOneLeUpsilon : (1 : ℝ) ≤ E.Υ := by exact_mod_cast hOneLeUpsilon5
  have hY : 0 ≤ E.sc.Y ^ F.m := pow_nonneg (zero_le_one.trans (one_le_y5 E.sc)) _
  refine ⟨le_trans ?_ h1, le_trans ?_ h2, h3⟩
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hOneLeUpsilon (by norm_num)) hY
  · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hOneLeUpsilon5 (by norm_num))

theorem admissible_second_modulus (F : E.CopyFrame) : E.AdmissibleModulus F.m (2 * F.r) F.q₁ := by
  obtain ⟨h1, h2, -⟩ := F.side
  have hOneLeUpsilon5 : 1 ≤ E.Υ := one_le_upsilon E
  have hUpsilonPos : 0 < E.Υ := hOneLeUpsilon5
  have hqOneLeq : F.q₁ * E.Υ ≤ F.q := by
    rw [F.q₁_eq]
    exact Nat.div_mul_le_self _ _
  have hqt := q_mul_upsilon_le_top F
  refine ⟨?_, ?_, Or.inl (hqOneLeq.trans ((Nat.le_mul_of_pos_right _ hOneLeUpsilon5).trans hqt))⟩
  · have hy : (1 : ℝ) ≤ E.sc.Y ^ F.m := one_le_pow₀ (one_le_y5 E.sc)
    rcases Nat.eq_or_lt_of_le hOneLeUpsilon5 with h | h
    · have hq : F.q₁ = F.q := by rw [F.q₁_eq, ← h, Nat.div_one]
      have hUpsilonOne : (E.Υ : ℝ) = 1 := by exact_mod_cast h.symm
      rw [hq, hUpsilonOne]
      rw [hUpsilonOne] at h1
      simpa using h1
    · have hu : (2 : ℝ) ≤ E.Υ := by exact_mod_cast h
      have hdm := Nat.div_add_mod F.q E.Υ
      have hml := Nat.mod_lt F.q hUpsilonPos
      have hlt : (F.q : ℝ) < ((F.q₁ : ℝ) + 1) * E.Υ := by
        rw [F.q₁_eq]
        have : F.q < (F.q / E.Υ + 1) * E.Υ := by
          rw [add_mul, one_mul, mul_comm]
          omega
        exact_mod_cast this
      set y := E.sc.Y ^ F.m
      set u := (E.Υ : ℝ)
      have h3 : y * u ^ 3 < F.q₁ + 1 := by
        have hmul : y * u ^ 3 * u < ((F.q₁ : ℝ) + 1) * u := by
          calc y * u ^ 3 * u = y * u ^ 4 := by ring
            _ ≤ (F.q : ℝ) := h1
            _ < _ := hlt
        exact lt_of_mul_lt_mul_right hmul (by linarith)
      have hu2 : 4 ≤ u ^ 2 := by nlinarith
      have hOneLeYU : 1 ≤ y * u ^ 2 := by nlinarith
      have hYUSqLe : y * u ^ 2 + 1 ≤ y * u ^ 3 := by
        have : y * u ^ 3 = y * u ^ 2 * u := by ring
        rw [this]
        nlinarith
      linarith
  · rw [F.q₁_eq, Nat.le_div_iff_mul_le hUpsilonPos]
    calc E.P ^ (2 * F.r) * E.Υ ^ 2 * E.Υ = E.P ^ (2 * F.r) * E.Υ ^ 3 := by ring
      _ ≤ E.P ^ (2 * F.r) * E.Υ ^ 4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hOneLeUpsilon5 (by norm_num))
      _ ≤ F.q := h2

end StepBounds3

section ExtendedGridPoint

variable {E : ZeroDensityData2 L}

theorem index_lt_representative_index (F : E.CopyFrame) : F.i < F.V.2 := by
  have hm : 0 < E.m₁ := E.hFiberBound2
  have hq : 0 < (E.index7 - 1 - F.i) / E.m₁ := Nat.div_pos (by have := F.hIndexLt4; omega) hm
  show F.i < F.i + (E.index7 - 1 - F.i) / E.m₁ * E.m₁
  have h := Nat.mul_pos hq hm
  generalize (E.index7 - 1 - F.i) / E.m₁ * E.m₁ = t at h ⊢
  omega

theorem base_profile_on (F : E.CopyFrame) : GaloisWeightFamily.On2 E.g F.m F.exceptionRateNNReal := by
  unfold CopyFrame.exceptionRateNNReal
  refine FixedSiteApproximation.ProfileQuadraticForm.bounded_profile_on_weight2 E (fun τ j k => ?_) (fun τ j k => ?_) (fun τ j k hk => ?_)
  · simp only [ZeroDensityData2.singleSiteProfile]
    split_ifs
    · exact (Real.toNNReal_le_toNNReal (div_le_one_of_le₀ (F.sigma_le k) E.A.coe_nonneg)).trans_eq
        Real.toNNReal_one
    · exact zero_le_one
  · simp only [ZeroDensityData2.singleSiteProfile]
    by_cases hc : (τ, j) = F.V ∧ k + 1 < F.r
    · rw [if_pos hc, if_pos ⟨hc.1, by have := hc.2; omega⟩]
      exact Real.toNNReal_le_toNNReal
        (div_le_div_of_nonneg_right (F.hAnti2 (Nat.le_succ k)) E.A.coe_nonneg)
    · rw [if_neg hc]
      exact zero_le
  · simp only [ZeroDensityData2.singleSiteProfile]
    rw [if_neg]
    rintro ⟨_, h⟩
    have := F.r_le
    omega

theorem profile_c_on3 (F : E.CopyFrame) : GaloisWeightFamily.On2 E.g F.m F.c := by
  unfold CopyFrame.c
  refine FixedSiteApproximation.ProfileQuadraticForm.bounded_profile_on_weight2 E (fun τ j k => ?_) (fun τ j k => ?_) (fun τ j k hk => ?_)
  · split_ifs
    · exact zero_le_one
    · exact FixedSiteApproximation.ProfileQuadraticForm.fixed_site_profile_le_one E F.r (fun _ _ k => F.sigma_le k) τ j k
  · split_ifs
    · exact le_rfl
    · exact FixedSiteApproximation.ProfileQuadraticForm.fixed_site_profile_succ_le E F.r (fun _ _ => F.hAnti2) τ j k
  · split_ifs
    · rfl
    · exact FixedSiteApproximation.ProfileQuadraticForm.fixed_site_profile_eq_zero_of_le E _ (F.r_le.trans hk) τ j

theorem combined_profile_on (F : E.CopyFrame) : GaloisWeightFamily.On2 E.g F.m F.fixedSiteWeight := by
  unfold CopyFrame.fixedSiteWeight
  refine FixedSiteApproximation.ProfileQuadraticForm.bounded_profile_on_weight2 E (fun τ j k => ?_) (fun τ j k => ?_) (fun τ j k hk => ?_)
  · exact FixedSiteApproximation.ProfileQuadraticForm.fixed_site_profile_le_one E F.r (fun _ _ k => F.sigma_le k) τ j k
  · exact FixedSiteApproximation.ProfileQuadraticForm.fixed_site_profile_succ_le E F.r (fun _ _ => F.hAnti2) τ j k
  · exact FixedSiteApproximation.ProfileQuadraticForm.fixed_site_profile_eq_zero_of_le E _ (F.r_le.trans hk) τ j

theorem bounded_profile_on_y (F : E.CopyFrame) : GaloisWeightFamily.On2 E.g F.m F.y := by
  refine SliceDecomposition.hMapLevels E (fun τ j => ?_)
  simp only [singleDepth]
  split_ifs
  · exact F.stage_identity.trans F.r_le
  · exact Nat.zero_le _

theorem profile_s_on (F : E.CopyFrame) : GaloisWeightFamily.On2 E.g F.m F.s := by
  refine SliceDecomposition.hMapLevels E (fun τ j => ?_)
  have hV := index_lt_representative_index F
  have hf := F.stage_identity
  have hr := F.r_le
  simp only [Pi.add_apply, singleDepth]
  split_ifs with h1 h2 <;> omega

end ExtendedGridPoint

theorem uniform_copy_frame_size_params : ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c → ∀ F : E.CopyFrame,
    (∀ a ∈ [F.y, F.s, F.exceptionRateNNReal, F.fixedSiteWeight, F.c], ∀ q ∈ [F.q, F.q₁, E.top], E.SizeParams F.m a q) ∧
      (∀ q ∈ [F.q, F.q₁, E.top], E.AdmissibleModulus F.m (2 * F.r) q) ∧ F.q * E.Υ ≤ E.top ∧ F.q₁ * E.Υ ≤ E.top := by
  obtain ⟨c₁, h₁⟩ := Moduli.sizeParams_of_admissible_le_top (L := L)
  refine ⟨c₁, fun E hE F => ?_⟩
  have hOneLeUpsilon5 := one_le_upsilon E
  have hqt : F.q * E.Υ ≤ E.top := q_mul_upsilon_le_top F
  have hqOneLeq : F.q₁ * E.Υ ≤ F.q := by
    rw [F.q₁_eq]
    exact Nat.div_mul_le_self _ _
  have hQUpsilonLe : F.q₁ * E.Υ ≤ E.top := hqOneLeq.trans ((Nat.le_mul_of_pos_right _ hOneLeUpsilon5).trans hqt)
  have hQLeTop : F.q₁ ≤ E.top := (Nat.le_mul_of_pos_right _ hOneLeUpsilon5).trans hQUpsilonLe
  have sq := height_approx_q F
  have sq₁ := admissible_second_modulus F
  have st := height_approx_top E sq
  have hCapacity : ∀ a, GaloisWeightFamily.On2 E.g F.m a → E.SizeParams F.m a F.q := fun a ha =>
    ⟨F.hOneLeM6, F.m_le_n, F.m_le_Z, ha, F.adm⟩
  have hon : ∀ a ∈ [F.y, F.s, F.exceptionRateNNReal, F.fixedSiteWeight, F.c], GaloisWeightFamily.On2 E.g F.m a := by
    intro a ha
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl
    · exact bounded_profile_on_y F
    · exact profile_s_on F
    · exact base_profile_on F
    · exact combined_profile_on F
    · exact profile_c_on3 F
  refine ⟨fun a ha q hq => ?_, fun q hq => ?_, hqt, hQUpsilonLe⟩
  · have h0 := hCapacity a (hon a ha)
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact h0
    · exact h₁ E hE F.m (2 * F.r) F.q F.q₁ a h0 sq₁ hQLeTop
    · exact h₁ E hE F.m (2 * F.r) F.q E.top a h0 st le_rfl
  · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact sq
    · exact sq₁
    · exact st

theorem profile_on_smul_of_le_one {E : ZeroDensityData2 L} {m : ℕ} {a : GaloisWeightFamily L} (h : GaloisWeightFamily.On2 E.g m a) {t : ℝ≥0} (ht : t ≤ 1) :
    GaloisWeightFamily.On2 E.g m (t • a) := by
  intro τ
  obtain ⟨h1, h2, h3⟩ := h τ
  refine ⟨?_, ⟨fun k i hi μ hμ μ' hμ' => ?_, fun k μ hμ => ?_⟩, fun k μ => ?_⟩
  · unfold IsDecreasingProfile at h1 ⊢
    obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := h1
    refine ⟨fun k => ?_, ⟨B, fun k μ => ?_⟩, fun k μ => ?_, fun k hk => ?_⟩
    · simp only [Pi.smul_apply]
      exact (hm k).const_smul t
    · simp only [Pi.smul_apply, smul_eq_mul]
      exact (mul_le_of_le_one_left bot_le ht).trans (hB k μ)
    · simp only [Pi.smul_apply, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (hd k μ) bot_le
    · simp only [Pi.smul_apply, hz k hk, _root_.smul_zero]
  · simp only [Pi.smul_apply, smul_eq_mul, h2.1 k i hi μ hμ μ' hμ']
  · simp only [Pi.smul_apply, smul_eq_mul, h2.2 k μ hμ, mul_zero]
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_one' ht (h3 k μ)

end ZetaTheory.ZeroDensityData2.CopyFrameEstimates.UniformSizeParameters

end
