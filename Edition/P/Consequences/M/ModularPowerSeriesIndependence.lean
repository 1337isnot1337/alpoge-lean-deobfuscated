/- Reading edition
Establishes countability of q-parameter preimages and nonvanishing of integer power series
combinations, then combines these with weight 12 growth estimates into a logarithmic
counting inequality for modular values.
-/

module
public import P.Consequences.M.ModularTranslateAndPeriodClassBounds
public import P.Consequences.L.LocalPowerSeriesExpansions
public import P.Consequences.L.LowerUnipotentImaginaryPartBounds
public import P.Consequences.H.HorizontalLinesAvoidingQPolynomialZeros
public import P.Consequences.H.HorizontalQPolynomialRatioBound
public import P.Consequences.P.PowerSeriesCauchyCoefficientBound
public import P.Consequences.A.AnalyticFactorizationFromIntegralSeries
public import P.Consequences.M.MeromorphicNonvanishingSetCountable
public import P.Consequences.E.ExistentialTranslateCountBound

@[expose] public section

namespace ArithmeticResults

open StatementData Real UpperHalfPlane CongruenceSubgroup Filter Topology
open scoped MatrixGroups ModularForm

namespace ModularPowerSeriesIndependence

theorem countable_preimage_qParam {s : Set ℂ} (hs : s.Countable) :
    {τ : ℍ | Function.Periodic.qParam 1 τ ∈ s}.Countable := by
  have hinj : Set.InjOn (fun τ : ℍ ↦ (Function.Periodic.qParam 1 τ, ⌊τ.re⌋)) Set.univ := by
    intro τ _ τ' _ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp h.1
    have h2 : (2 * π * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
    have hτ : (τ : ℂ) = τ' + n := by
      refine mul_left_cancel₀ h2 ?_
      simp only [Complex.ofReal_one, div_one] at hn
      rw [hn]
      ring
    have hTailBound : τ.re = τ'.re + n := by simpa using congrArg Complex.re hτ
    have hnNonneg : n = 0 := by
      have h3 := h.2
      rw [hTailBound, Int.floor_add_intCast] at h3
      omega
    ext
    simp [hτ, hnNonneg]
  refine ((hs.prod (Set.countable_univ : (Set.univ : Set ℤ).Countable)).preimage_of_injOn
    (hinj.mono (Set.subset_univ _))).mono fun τ hτ ↦ ?_
  exact ⟨hτ, trivial⟩

theorem hasQExpansion_of_hasSum {β : ℕ → ℤ} {f : ℂ → ℂ}
    (h : ∀ᶠ q in 𝓝 (0 : ℂ), HasSum (fun n : ℕ ↦ (β n : ℂ) * q ^ n) (f q)) :
    HasLocalExpansion2 ((PowerSeries.mk β).map (Int.castRingHom ℂ)) f :=
  hasLocalExpansion_of_hasSum (by filter_upwards [h] with q hq; simpa using hq)

theorem power_series_combination_ne_zero (hIntegrable2 : TranslateBoundOfPolynomialRelation) (U : Fin 2 → ℂ → ℂ) (b' : Fin 2 → ℕ → ℤ)
    (hStepLe2 : ∀ i, ∀ q : ℂ, ‖q‖ < 1 → HasSum (fun n : ℕ ↦ (b' i n : ℂ) * q ^ n) (U i q))
    (hScaledSum4 : ∀ i, ∀ (γ : SL(2, ℤ)) (τ : ℍ), U i (Function.Periodic.qParam 1 (γ • τ : ℍ)) =
      ((γ 1 0 : ℤ) * (τ : ℂ) + (γ 1 1 : ℤ)) ^ 12 * U i (Function.Periodic.qParam 1 τ))
    (hUAux6 : ∀ (D : ℕ) (c : Fin (D + 1) → ℂ), c ≠ 0 →
      {q : ℂ | ‖q‖ < 1 ∧ ∑ k, c k * U 0 q ^ (k : ℕ) * U 1 q ^ (D - k) = 0}.Countable)
    (w : ℍ → ℂ) (u : ℂ → ℂ) (b : ℕ → ℤ) (hu : MeromorphicOn u (Metric.ball 0 1))
    (hw : ∀ τ : ℍ, w τ = u (Function.Periodic.qParam 1 τ))
    (hb : ∀ᶠ q in 𝓝 (0 : ℂ), HasSum (fun n : ℕ ↦ (b n : ℂ) * q ^ n) (u q))
    (m D : ℕ) (γ : Fin m → SL(2, ℤ))
    (hinj : ¬ {τ : ℍ | Function.Injective fun i ↦ w (γ i • τ)}.Countable)
    (c : Fin m × Fin (D + 1) → ℤ) (hc : c ≠ 0) :
    ∑ x, c x • (PowerSeries.mk b ^ (x.1 : ℕ) * PowerSeries.mk (b' 0) ^ (x.2 : ℕ) *
      PowerSeries.mk (b' 1) ^ (D - x.2)) ≠ 0 := by
  intro hZeroTerm
  have hHasSum3 : ∀ i, ∀ᶠ q in 𝓝 (0 : ℂ), HasSum (fun n : ℕ ↦ (b' i n : ℂ) * q ^ n) (U i q) :=
    fun i ↦ eventually_of_mem (Metric.ball_mem_nhds 0 one_pos) fun q hq ↦
      hStepLe2 i q (mem_ball_zero_iff.mp hq)
  set Φ : ℂ → ℂ := fun q ↦ ∑ x : Fin m × Fin (D + 1),
    (c x : ℂ) * (u q ^ (x.1 : ℕ) * U 0 q ^ (x.2 : ℕ) * U 1 q ^ (D - x.2)) with hΦ
  have hZero18 : HasLocalExpansion2 0 Φ := by
    have h := HasLocalExpansion2.finset_sum6 Finset.univ
      (fun x ↦ c x • ((PowerSeries.mk b).map (Int.castRingHom ℂ) ^ (x.1 : ℕ) *
        (PowerSeries.mk (b' 0)).map (Int.castRingHom ℂ) ^ (x.2 : ℕ) *
          (PowerSeries.mk (b' 1)).map (Int.castRingHom ℂ) ^ (D - x.2)))
      (fun x q ↦ (c x : ℂ) * (u q ^ (x.1 : ℕ) * U 0 q ^ (x.2 : ℕ) * U 1 q ^ (D - x.2)))
      fun x _ ↦
      ((((hasQExpansion_of_hasSum hb).pow (x.1 : ℕ)).mul
        ((hasQExpansion_of_hasSum (hHasSum3 0)).pow (x.2 : ℕ))).mul
          ((hasQExpansion_of_hasSum (hHasSum3 1)).pow (D - x.2))).int_smul (c x)
    have h0 := congrArg (PowerSeries.map (Int.castRingHom ℂ)) hZeroTerm
    simp only [map_sum, map_zsmul, map_mul, map_pow, map_zero] at h0
    rw [h0] at h
    exact h
  have hMeromorphic3 : MeromorphicOn Φ (Metric.ball 0 1) := by
    have hMeasSet : ∀ i, MeromorphicOn (U i) (Metric.ball 0 1) := fun i ↦
      (analyticOnNhd_of_hasSum_ball 1 _ _ (hStepLe2 i)).meromorphicOn
    intro q hq
    exact MeromorphicAt.fun_sum fun x _ ↦ (MeromorphicAt.const _ q).mul
      ((((hu q hq).pow _).mul ((hMeasSet 0 q hq).pow _)).mul ((hMeasSet 1 q hq).pow _))
  have hDataZ := countable_nonzero_set_of_eventually_zero Φ hMeromorphic3
    (hZero18.eventually_eq_zero2.filter_mono nhdsWithin_le_nhds)
  set P : Fin m → ℍ → ℂ := fun i τ ↦ ∑ k : Fin (D + 1), (c (i, k) : ℂ) *
    U 0 (Function.Periodic.qParam 1 τ) ^ (k : ℕ) * U 1 (Function.Periodic.qParam 1 τ) ^ (D - k)
    with hP
  have hModular3 : ∀ i, ∀ (σ : SL(2, ℤ)) (τ : ℍ), P i (σ • τ) =
      ((σ 1 0 : ℤ) * (τ : ℂ) + (σ 1 1 : ℤ)) ^ (12 * D) * P i τ := by
    intro i σ τ
    simp only [hP, hScaledSum4, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk : (k : ℕ) + (D - k) = D := Nat.add_sub_cancel' (Nat.lt_succ_iff.mp k.is_lt)
    have hj : ∀ j : ℂ, j ^ (12 * D) = j ^ (12 * (k : ℕ)) * j ^ (12 * (D - k)) := fun j ↦ by
      rw [← pow_add, ← mul_add, hk]
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, hj]
    ring
  have hsub : {τ : ℍ | ∑ i, P i τ * w τ ^ (i : ℕ) ≠ 0} ⊆
      {τ : ℍ | Function.Periodic.qParam 1 τ ∈ {q : ℂ | ‖q‖ < 1 ∧ Φ q ≠ 0}} := by
    intro τ hτ
    refine ⟨Function.Periodic.norm_qParam_lt_one zero_lt_one (by simpa using τ.im_pos), ?_⟩
    have heq : ∑ i, P i τ * w τ ^ (i : ℕ) = Φ (Function.Periodic.qParam 1 τ) := by
      simp only [hP, hΦ, hw, Fintype.sum_prod_type, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    exact heq ▸ hτ
  have hOneLe := hIntegrable2 w m (12 * D) γ P hModular3 hinj ((countable_preimage_qParam hDataZ).mono hsub)
  obtain ⟨⟨i₀, k₀⟩, hx⟩ := Function.ne_iff.mp hc
  have hc' : (fun k : Fin (D + 1) ↦ (c (i₀, k) : ℂ)) ≠ 0 := fun h ↦
    hx (by simpa using congrFun h k₀)
  refine hOneLe ((countable_preimage_qParam (hUAux6 D _ hc')).mono fun τ hτ ↦ ?_)
  exact ⟨Function.Periodic.norm_qParam_lt_one zero_lt_one (by simpa using τ.im_pos), hτ i₀⟩


theorem hecke_bottom_row_eval (M : ℕ) (τ : ℍ) :
    (((lowerUnipotent3 M) 1 0 : ℤ) : ℂ) * (τ : ℂ) + (((lowerUnipotent3 M) 1 1 : ℤ) : ℂ) =
      (M : ℂ) * τ + 1 := by
  simp [lowerUnipotent3]

theorem log_counting_estimate (hSLeG : CircleBoundOfModularDomination) (hTop2 : IntegralSeriesRelationBound)
    (hIntegrable2 : TranslateBoundOfPolynomialRelation) (C : ℝ) (U : Fin 2 → ℂ → ℂ) (b' : Fin 2 → ℕ → ℤ)
    (hStepLe2 : ∀ i, ∀ q : ℂ, ‖q‖ < 1 → HasSum (fun n : ℕ ↦ (b' i n : ℂ) * q ^ n) (U i q))
    (hScaledSum4 : ∀ i, ∀ (γ : SL(2, ℤ)) (τ : ℍ), U i (Function.Periodic.qParam 1 (γ • τ : ℍ)) =
      ((γ 1 0 : ℤ) * (τ : ℂ) + (γ 1 1 : ℤ)) ^ 12 * U i (Function.Periodic.qParam 1 τ))
    (hJoint3 : ∀ i, ∀ Y : ℝ, 0 < Y → Y ≤ 1 → ∀ q : ℂ, ‖q‖ ≤ exp (-2 * π * Y) → ‖U i q‖ ≤ C / Y ^ 12)
    (hUAux6 : ∀ (D : ℕ) (c : Fin (D + 1) → ℂ), c ≠ 0 →
      {q : ℂ | ‖q‖ < 1 ∧ ∑ k, c k * U 0 q ^ (k : ℕ) * U 1 q ^ (D - k) = 0}.Countable)
    (M : ℕ) (hM : 1 ≤ M) (w : ℍ → ℂ) (u : ℂ → ℂ) (b : ℕ → ℤ)
    (hu : MeromorphicOn u (Metric.ball 0 1))
    (hw : ∀ τ : ℍ, w τ = u (Function.Periodic.qParam 1 τ))
    (hb : ∀ᶠ q in 𝓝 (0 : ℂ), HasSum (fun n : ℕ ↦ (b n : ℂ) * q ^ n) (u q))
    (hinv : ∀ τ : ℍ, w (lowerUnipotent3 M • τ) = w τ) (m : ℕ) (hm : 1 ≤ m) (γ : Fin m → SL(2, ℤ))
    (hinj : ¬ {τ : ℍ | Function.Injective fun i ↦ w (γ i • τ)}.Countable)
    (B : Polynomial ℂ) (A : ℂ → ℂ) (hB0 : B.eval 0 = 1)
    (hA : AnalyticOnNhd ℂ A (Metric.closedBall 0 (exp (-2 * π * (1 / (8 * (M : ℝ) ^ 2))))))
    (hAB : ∀ q : ℂ, ‖q‖ ≤ exp (-2 * π * (1 / (8 * (M : ℝ) ^ 2))) → B.eval q ≠ 0 →
      A q = B.eval q * u q)
    (Y : ℝ) (hYNonneg : 1 / (8 * (M : ℝ) ^ 2) ≤ Y) (hYBound : Y ≤ 1 / (4 * (M : ℝ) ^ 2))
    (K₀ : ℝ) (hK₀ : 1 ≤ K₀) (hK : ∀ τ : ℍ, τ.im = Y → |(M : ℝ) * τ.re + 1| ≤ M * Y →
      ‖B.eval (Function.Periodic.qParam 1 τ)‖ ≤
        K₀ * ‖B.eval (Function.Periodic.qParam 1 (lowerUnipotent3 M • τ : ℍ))‖)
    (ua_mem_univ BoundedSubdatumReduction : ℝ) (hSA : 1 ≤ ua_mem_univ) (hSB : 1 ≤ BoundedSubdatumReduction)
    (hAEstimate : ∀ q : ℂ, ‖q‖ ≤ exp (-2 * π * (1 / (8 * (M : ℝ) ^ 2))) → ‖A q‖ ≤ ua_mem_univ)
    (hBS : ∀ q : ℂ, ‖q‖ ≤ exp (-2 * π * (1 / (8 * (M : ℝ) ^ 2))) → ‖B.eval q‖ ≤ BoundedSubdatumReduction)
    (D : ℕ) (hD : 1 ≤ D) :
    2 * π * (((m * (D + 1)) / 2 : ℕ) : ℝ) * (1 / (M : ℝ) ^ 2 - 2 * Y ^ 2 - 2 * Y) ≤
      (log 3 + 2 * log m + 2 * log (ua_mem_univ ^ m * BoundedSubdatumReduction ^ m) + 2 * Y * (m * log K₀)) +
        D * (2 * log (max C 1 / Y ^ 12) + 24 * Y * log (1 / (M * Y))) + 2 * log (D + 1) := by
  set C₁ := max C 1 with hC₁
  have hOneLeC11 : 1 ≤ C₁ := le_max_right _ _
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hM2 : (1 : ℝ) ≤ (M : ℝ) ^ 2 := one_le_pow₀ hM1
  have hYPos2 : 0 < Y := lt_of_lt_of_le (by positivity) hYNonneg
  have hMYSqBound : 4 * (M : ℝ) ^ 2 * Y ≤ 1 := by
    rw [le_div_iff₀ (by positivity)] at hYBound
    linarith
  have hIntBound2 : Y ≤ 1 / 4 := by nlinarith
  have hYLeOne : Y ≤ 1 := by linarith
  have hMYPosPrime : 0 < (M : ℝ) * Y := by positivity
  have hMYLeOne : (M : ℝ) * Y ≤ 1 := by nlinarith
  set r₀ := exp (-2 * π * (1 / (8 * (M : ℝ) ^ 2))) with hr₀
  set r := exp (-2 * π * Y) with hr
  have hrPos : 0 < r := exp_pos _
  have hrLe4 : r ≤ r₀ := exp_le_exp.mpr (by nlinarith [pi_pos])
  have hr0Lt : r₀ < 1 := by
    have : 0 < 1 / (8 * (M : ℝ) ^ 2) := by positivity
    calc r₀ < exp 0 := exp_lt_exp.mpr (by nlinarith [pi_pos])
      _ = 1 := exp_zero
  have hr1 : r ≤ 1 := hrLe4.trans hr0Lt.le
  have heZeroLeOne : 1 ≤ m * (D + 1) / 2 := (Nat.le_div_iff_mul_le two_pos).mpr (by nlinarith)
  have hHalfLe2 : 2 * (m * (D + 1) / 2) ≤ m * (D + 1) := Nat.mul_div_le _ 2
  have hcard : Fintype.card (Fin m × Fin (D + 1)) = m * (D + 1) := by simp
  obtain ⟨a, ha⟩ : ∃ a : Fin m × Fin (D + 1) → PowerSeries ℤ,
      a = fun x ↦ PowerSeries.mk b ^ (x.1 : ℕ) *
      PowerSeries.mk (b' 0) ^ (x.2 : ℕ) * PowerSeries.mk (b' 1) ^ (D - x.2) := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f : Fin m × Fin (D + 1) → ℂ → ℂ, f = fun x q ↦ A q ^ (x.1 : ℕ) *
      B.eval q ^ (m - x.1) * U 0 q ^ (x.2 : ℕ) * U 1 q ^ (D - x.2) := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : Fin m × Fin (D + 1) → ℂ → ℂ, g = fun x q ↦ u q ^ (x.1 : ℕ) *
      U 0 q ^ (x.2 : ℕ) * U 1 q ^ (D - x.2) := ⟨_, rfl⟩
  have hfg : ∀ x q, ‖q‖ ≤ r₀ → f x q = B.eval q ^ m * g x q := by
    intro x q hq
    have hi : (x.1 : ℕ) < m := x.1.is_lt
    simp only [hf, hg]
    by_cases hAbsAux : B.eval q = 0
    · rw [hAbsAux, zero_pow (by omega), zero_pow (by omega)]
      simp
    · rw [hAB q hq hAbsAux, mul_pow]
      have hPowBound8 : B.eval q ^ m = B.eval q ^ (x.1 : ℕ) * B.eval q ^ (m - x.1) := by
        rw [← pow_add, Nat.add_sub_cancel' hi.le]
      rw [hPowBound8]
      ring
  have hHasSum3 : ∀ i, ∀ᶠ q in 𝓝 (0 : ℂ), HasSum (fun n : ℕ ↦ (b' i n : ℂ) * q ^ n) (U i q) :=
    fun i ↦ eventually_of_mem (Metric.ball_mem_nhds 0 one_pos) fun q hq ↦
      hStepLe2 i q (mem_ball_zero_iff.mp hq)
  have hRelA : ∀ x, HasLocalExpansion2 ((a x).map (Int.castRingHom ℂ)) (g x) := fun x ↦ by
    have h := (((hasQExpansion_of_hasSum hb).pow (x.1 : ℕ)).mul
      ((hasQExpansion_of_hasSum (hHasSum3 0)).pow (x.2 : ℕ))).mul
        ((hasQExpansion_of_hasSum (hHasSum3 1)).pow (D - x.2))
    simpa only [ha, hg, map_mul, map_pow] using h
  obtain ⟨mulSpec, hBLe⟩ : ∃ mulSpec : PowerSeries ℂ, mulSpec = (B : PowerSeries ℂ) ^ m := ⟨_, rfl⟩
  have hConstTerm : PowerSeries.constantCoeff mulSpec = 1 := by
    rw [hBLe, map_pow, Polynomial.constantCoeff_coe, Polynomial.coeff_zero_eq_eval_zero, hB0,
      one_pow]
  have hBallNhds : Metric.closedBall (0 : ℂ) r₀ ∈ 𝓝 0 := Metric.closedBall_mem_nhds 0 (exp_pos _)
  have hRelF : ∀ x, HasLocalExpansion2 (mulSpec * (a x).map (Int.castRingHom ℂ)) (f x) := fun x ↦ by
    rw [hBLe]
    exact (((hasLocalExpansion_polynomial B).pow m).mul (hRelA x)).congr
      (eventually_of_mem hBallNhds fun q hq ↦ (hfg x q (mem_closedBall_zero_iff.mp hq)).symm)
  have hAnalytic20 : ∀ i, AnalyticOnNhd ℂ (U i) (Metric.ball 0 1) := fun i ↦
    analyticOnNhd_of_hasSum_ball 1 _ _ (hStepLe2 i)
  have hAnalytic3 : ∀ x, AnalyticOnNhd ℂ (f x) (Metric.closedBall 0 r) := fun x q hq ↦ by
    have hq' : ‖q‖ ≤ r := mem_closedBall_zero_iff.mp hq
    have h1 : q ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (by linarith)
    have h2 : q ∈ Metric.closedBall (0 : ℂ) r₀ := mem_closedBall_zero_iff.mpr (hq'.trans hrLe4)
    rw [hf]
    exact ((((hA q h2).pow _).mul ((B.differentiable.analyticAt q).pow _)).mul
      ((hAnalytic20 0 q h1).pow _)).mul ((hAnalytic20 1 q h1).pow _)
  set constFactor := ua_mem_univ ^ m * BoundedSubdatumReduction ^ m * (C₁ / Y ^ 12) ^ D with hConstDef6
  have hCCondition : 1 ≤ C₁ / Y ^ 12 :=
    (one_le_div (pow_pos hYPos2 12)).mpr ((pow_le_one₀ hYPos2.le hYLeOne).trans hOneLeC11)
  have hOneLeConst3 : 1 ≤ constFactor :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hSA)
      (one_le_pow₀ hSB)) (one_le_pow₀ hCCondition)
  have hMapLe2 : ∀ x q, ‖q‖ ≤ r → ‖f x q‖ ≤ constFactor := by
    intro x q hq
    have hqPos2 : ‖q‖ ≤ r₀ := hq.trans hrLe4
    have hU : ∀ i, ‖U i q‖ ≤ C₁ / Y ^ 12 := fun i ↦
      (hJoint3 i Y hYPos2 hYLeOne q hq).trans (by gcongr; exact le_max_left _ _)
    have hk : (x.2 : ℕ) + (D - x.2) = D := Nat.add_sub_cancel' (Nat.lt_succ_iff.mp x.2.is_lt)
    have h1 : ‖A q‖ ^ (x.1 : ℕ) ≤ ua_mem_univ ^ m :=
      (pow_le_pow_left₀ (norm_nonneg _) (hAEstimate q hqPos2) _).trans
        (pow_le_pow_right₀ hSA x.1.is_lt.le)
    have h2 : ‖B.eval q‖ ^ (m - x.1) ≤ BoundedSubdatumReduction ^ m :=
      (pow_le_pow_left₀ (norm_nonneg _) (hBS q hqPos2) _).trans
        (pow_le_pow_right₀ hSB (Nat.sub_le _ _))
    have h3 : ‖U 0 q‖ ^ (x.2 : ℕ) ≤ (C₁ / Y ^ 12) ^ (x.2 : ℕ) :=
      pow_le_pow_left₀ (norm_nonneg _) (hU 0) _
    have h4 : ‖U 1 q‖ ^ (D - x.2) ≤ (C₁ / Y ^ 12) ^ (D - x.2) :=
      pow_le_pow_left₀ (norm_nonneg _) (hU 1) _
    calc ‖f x q‖ = ‖A q‖ ^ (x.1 : ℕ) * ‖B.eval q‖ ^ (m - x.1) * ‖U 0 q‖ ^ (x.2 : ℕ) *
          ‖U 1 q‖ ^ (D - x.2) := by simp [hf, norm_pow]
      _ ≤ ua_mem_univ ^ m * BoundedSubdatumReduction ^ m * (C₁ / Y ^ 12) ^ (x.2 : ℕ) * (C₁ / Y ^ 12) ^ (D - x.2) := by
          gcongr
      _ = constFactor := by rw [hConstDef6, mul_assoc (ua_mem_univ ^ m * BoundedSubdatumReduction ^ m), ← pow_add, hk]
  set e₀ := m * (D + 1) / 2 with he₀
  set S := constFactor / r ^ e₀ with hS
  have hPowLeOne3 : r ^ e₀ ≤ 1 := pow_le_one₀ hrPos.le hr1
  have hS1 : 1 ≤ S := by
    rw [hS, le_div_iff₀ (pow_pos hrPos _)]
    nlinarith
  have hCoeffBound : ∀ x, ∀ j < e₀,
      ‖PowerSeries.coeff j (mulSpec * (a x).map (Int.castRingHom ℂ))‖ ≤ S := by
    intro x j hj
    refine (power_series_coeff_le_cauchy_bound r constFactor hrPos (f x) _ (hAnalytic3 x) (hMapLe2 x)
      (hRelF x).eventually_has_sum j).trans ?_
    exact div_le_div_of_nonneg_left (by linarith) (pow_pos hrPos _)
      (pow_le_pow_of_le_one hrPos.le hr1 hj.le)
  obtain ⟨c, hc0, hcb, hcSpec⟩ := hTop2 (Fin m × Fin (D + 1)) e₀ S a mulSpec heZeroLeOne
    (by rw [hcard]; exact hHalfLe2) hS1 hConstTerm hCoeffBound
  have hane : (∑ x, c x • a x) ≠ 0 := by
    rw [ha]
    exact power_series_combination_ne_zero hIntegrable2 U b' hStepLe2 hScaledSum4 hUAux6 w u b hu hw hb m D γ hinj c hc0
  obtain ⟨F, hF⟩ : ∃ F : ℂ → ℂ, F = fun q ↦ ∑ x, (c x : ℂ) * f x q := ⟨_, rfl⟩
  have hRelSum : HasLocalExpansion2 (mulSpec * (∑ x, c x • a x).map (Int.castRingHom ℂ)) F := by
    have h := HasLocalExpansion2.finset_sum6 Finset.univ (fun x ↦ c x • (mulSpec * (a x).map (Int.castRingHom ℂ)))
      (fun x q ↦ (c x : ℂ) * f x q) fun x _ ↦ (hRelF x).int_smul (c x)
    have heq : mulSpec * (∑ x, c x • a x).map (Int.castRingHom ℂ) =
        ∑ x, c x • (mulSpec * (a x).map (Int.castRingHom ℂ)) := by
      rw [map_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ ↦ by rw [map_zsmul, mul_smul_comm]
    rw [heq, hF]
    exact h
  have hFAnalytic : AnalyticOnNhd ℂ F (Metric.closedBall 0 r) := fun q hq ↦ by
    rw [hF]
    exact Finset.analyticAt_fun_sum _ fun x _ ↦ analyticAt_const.mul (hAnalytic3 x q hq)
  obtain ⟨e, G, he, hGAnalytic, hGNonneg, hFG⟩ := analytic_factor_of_integral_series r hrPos F mulSpec _ e₀ hFAnalytic hConstTerm
    hane hcSpec hRelSum.eventually_has_sum
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ℂ → ℂ, Φ = fun q ↦ ∑ x, (c x : ℂ) * g x q := ⟨_, rfl⟩
  have hFactor25 : ∀ q, ‖q‖ ≤ r₀ → F q = B.eval q ^ m * Φ q := by
    intro q hq
    simp only [hF, hΦ, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [hfg x q hq]; ring
  have hTransform12 : ∀ τ : ℍ, Φ (Function.Periodic.qParam 1 (lowerUnipotent3 M • τ : ℍ)) =
      ((M : ℂ) * τ + 1) ^ (12 * D) * Φ (Function.Periodic.qParam 1 τ) := by
    intro τ
    have hu' : u (Function.Periodic.qParam 1 (lowerUnipotent3 M • τ : ℍ)) =
        u (Function.Periodic.qParam 1 τ) := by
      rw [← hw, ← hw]
      exact hinv τ
    have hU' : ∀ i, U i (Function.Periodic.qParam 1 (lowerUnipotent3 M • τ : ℍ)) =
        ((M : ℂ) * τ + 1) ^ 12 * U i (Function.Periodic.qParam 1 τ) := fun i ↦ by
      rw [hScaledSum4 i (lowerUnipotent3 M) τ, hecke_bottom_row_eval]
    simp only [hΦ, hg, hu', hU', Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hk : (x.2 : ℕ) + (D - x.2) = D := Nat.add_sub_cancel' (Nat.lt_succ_iff.mp x.2.is_lt)
    have hj : ∀ j : ℂ, j ^ (12 * D) = j ^ (12 * (x.2 : ℕ)) * j ^ (12 * (D - x.2)) := fun j ↦ by
      rw [← pow_add, ← mul_add, hk]
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, hj]
    ring
  have hQParamEq : ∀ τ : ℍ, τ.im = Y → ‖Function.Periodic.qParam 1 τ‖ ≤ r₀ := fun τ hτ ↦ by
    rw [Function.Periodic.norm_qParam, UpperHalfPlane.coe_im, hτ, div_one]
    exact hrLe4
  have hStrip2 : ∀ τ : ℍ, τ.im = Y → |(M : ℝ) * τ.re + 1| ≤ M * Y →
      ‖Function.Periodic.qParam 1 (lowerUnipotent3 M • τ : ℍ)‖ ≤ r₀ := fun τ hτ hx ↦ by
    have hMapAux4 := lower_bound_im_lower_unipotent_smul M hM τ (hτ ▸ hx)
    rw [hτ] at hMapAux4
    have hle : 1 / (8 * (M : ℝ) ^ 2) ≤ (lowerUnipotent3 M • τ : ℍ).im :=
      (one_div_le_one_div_of_le (by positivity) (by nlinarith)).trans hMapAux4
    rw [Function.Periodic.norm_qParam, UpperHalfPlane.coe_im, div_one, hr₀]
    exact exp_le_exp.mpr (by nlinarith [pi_pos])
  set K := K₀ ^ m / ((M : ℝ) * Y) ^ (12 * D) with hKDef
  have hK1 : 1 ≤ K := by
    rw [hKDef, le_div_iff₀ (pow_pos hMYPosPrime _), one_mul]
    exact (pow_le_one₀ hMYPosPrime.le hMYLeOne).trans (one_le_pow₀ hK₀)
  have hAlong : ∀ τ : ℍ, τ.im = Y → |(M : ℝ) * τ.re + 1| ≤ M * Y →
      ‖Function.Periodic.qParam 1 τ ^ e * G (Function.Periodic.qParam 1 τ)‖ ≤
        K * ‖Function.Periodic.qParam 1 (lowerUnipotent3 M • τ : ℍ) ^ e *
          G (Function.Periodic.qParam 1 (lowerUnipotent3 M • τ : ℍ))‖ := by
    intro τ hτ hx
    rw [← hFG, ← hFG, hFactor25 _ (hQParamEq τ hτ), hFactor25 _ (hStrip2 τ hτ hx), hTransform12 τ, norm_mul, norm_mul,
      norm_mul, norm_pow, norm_pow, norm_pow]
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (hK τ hτ hx) m
    have h2 : ((M : ℝ) * Y) ^ (12 * D) ≤ ‖(M : ℂ) * τ + 1‖ ^ (12 * D) :=
      pow_le_pow_left₀ hMYPosPrime.le (hτ ▸ mul_im_le_norm_denom M τ) _
    have hX : 0 < ((M : ℝ) * Y) ^ (12 * D) := pow_pos hMYPosPrime _
    calc ‖B.eval (Function.Periodic.qParam 1 τ)‖ ^ m * ‖Φ (Function.Periodic.qParam 1 τ)‖
        ≤ (K₀ * ‖B.eval (Function.Periodic.qParam 1 (lowerUnipotent3 M • τ : ℍ))‖) ^ m *
            ‖Φ (Function.Periodic.qParam 1 τ)‖ := by gcongr
      _ = K * (‖B.eval (Function.Periodic.qParam 1 (lowerUnipotent3 M • τ : ℍ))‖ ^ m *
            (((M : ℝ) * Y) ^ (12 * D) * ‖Φ (Function.Periodic.qParam 1 τ)‖)) := by
          rw [hKDef, mul_pow, div_mul_eq_mul_div, eq_div_iff hX.ne']
          ring
      _ ≤ K * (‖B.eval (Function.Periodic.qParam 1 (lowerUnipotent3 M • τ : ℍ))‖ ^ m *
            (‖(M : ℂ) * τ + 1‖ ^ (12 * D) * ‖Φ (Function.Periodic.qParam 1 τ)‖)) := by
          gcongr
  have hSPos : 0 < S := lt_of_lt_of_le one_pos hS1
  have hnNonneg : (0 : ℝ) < m * (D + 1) := by positivity
  set SmoothHypersurfaces2 := ((m : ℝ) * (D + 1)) * (3 * ((m : ℝ) * (D + 1)) * S) * constFactor with hSAux5
  have hbound : ∀ q : ℂ, ‖q‖ ≤ exp (-2 * π * Y) → ‖q ^ e * G q‖ ≤ SmoothHypersurfaces2 := by
    intro q hq
    rw [← hFG, hF]
    calc ‖∑ x, (c x : ℂ) * f x q‖ ≤ ∑ x, ‖(c x : ℂ) * f x q‖ := norm_sum_le _ _
      _ ≤ ∑ _x : Fin m × Fin (D + 1), 3 * ((m : ℝ) * (D + 1)) * S * constFactor := by
        refine Finset.sum_le_sum fun x _ ↦ ?_
        rw [norm_mul]
        have hcx : ‖(c x : ℂ)‖ ≤ 3 * ((m : ℝ) * (D + 1)) * S := by
          have h := hcb x
          rw [hcard] at h
          simpa [Complex.norm_intCast] using h
        exact mul_le_mul hcx (hMapLe2 x q hq) (norm_nonneg _) (by positivity)
      _ = SmoothHypersurfaces2 := by
        rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, hSAux5]
        push_cast
        ring
  have hHeightBound39 := hSLeG M e Y SmoothHypersurfaces2 K G hM hYPos2 hYBound hK1 hGAnalytic hGNonneg hbound hAlong
  have hSumBound : 0 ≤ 1 / (M : ℝ) ^ 2 - 2 * Y ^ 2 - Y := by
    have h4 : 4 * Y ≤ 1 / (M : ℝ) ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    have h5 : 2 * Y ^ 2 ≤ 2 * Y * (1 / 4) := by
      rw [sq, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hIntBound2 hYPos2.le) (by norm_num)
    linarith
  have heBound2 : (e₀ : ℝ) ≤ e := by exact_mod_cast he
  have hLHS : 2 * π * (e₀ : ℝ) * (1 / (M : ℝ) ^ 2 - 2 * Y ^ 2 - Y) ≤
      2 * π * (e : ℝ) * (1 / (M : ℝ) ^ 2 - 2 * Y ^ 2 - Y) := by
    gcongr
  have hConstPos4 : 0 < constFactor := lt_of_lt_of_le one_pos hOneLeConst3
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hD0 : (0 : ℝ) < D + 1 := by positivity
  have hLogN2 : log ((m : ℝ) * (D + 1)) = log m + log (D + 1) := Real.log_mul hm0.ne' hD0.ne'
  have hLogConst : log constFactor = log (ua_mem_univ ^ m * BoundedSubdatumReduction ^ m) + D * log (C₁ / Y ^ 12) := by
    rw [hConstDef6, Real.log_mul (by positivity) (by positivity), Real.log_pow]
  have hLogSLe : log S = log constFactor + e₀ * (2 * π * Y) := by
    rw [hS, Real.log_div hConstPos4.ne' (pow_pos hrPos _).ne', Real.log_pow, hr, Real.log_exp]
    ring
  have hLogExpand : log SmoothHypersurfaces2 = log 3 + 2 * (log m + log (D + 1)) + 2 * log (ua_mem_univ ^ m * BoundedSubdatumReduction ^ m) +
      2 * (D * log (C₁ / Y ^ 12)) + e₀ * (2 * π * Y) := by
    rw [hSAux5, Real.log_mul (by positivity) hConstPos4.ne', Real.log_mul hnNonneg.ne' (by positivity),
      Real.log_mul (by positivity) hSPos.ne', Real.log_mul (by norm_num) hnNonneg.ne', hLogN2, hLogSLe,
      hLogConst]
    ring
  have hLogBound7 : log K = m * log K₀ + 12 * D * log (1 / (M * Y)) := by
    rw [hKDef, Real.log_div (by positivity) (pow_pos hMYPosPrime _).ne', Real.log_pow, Real.log_pow,
      one_div, Real.log_inv]
    push_cast
    ring
  rw [hLogExpand, hLogBound7] at hHeightBound39
  linarith

end ModularPowerSeriesIndependence

theorem modular_independence_assembly : ModularPowerSeriesIndependence := by
  intro hSLeG hTop2 hLP hCP hIntegrable2
  obtain ⟨C, U, b', hStepLe2, hScaledSum4, hJoint3, hUAux6⟩ := hLP
  obtain ⟨C', hC'⟩ := exists_translate_count_bound (max C 1)
  refine ⟨C', fun M w hM hw hinv m γ hinj ↦ ?_⟩
  obtain ⟨u, b, hu, hwu, hb⟩ := hw
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  rcases Nat.eq_zero_or_pos m with rfl | hm
  ·
    have hY : 0 < 1 / (4 * (M : ℝ) ^ 2) := by positivity
    have hYBound : 1 / (4 * (M : ℝ) ^ 2) ≤ 1 := div_le_one_of_le₀ (by nlinarith) (by positivity)
    have hSmallProd : (M : ℝ) * (1 / (4 * (M : ℝ) ^ 2)) ≤ 1 := by
      rw [mul_one_div, div_le_one (by positivity)]
      nlinarith
    have h1 : 0 ≤ log (max C 1 / (1 / (4 * (M : ℝ) ^ 2)) ^ 12) :=
      Real.log_nonneg ((one_le_div (pow_pos hY 12)).mpr
        ((pow_le_one₀ hY.le hYBound).trans (le_max_right _ _)))
    have h2 : 0 ≤ log (1 / (M * (1 / (4 * (M : ℝ) ^ 2)))) :=
      Real.log_nonneg ((one_le_div (by positivity)).mpr hSmallProd)
    refine hC' M 0 (1 / (4 * (M : ℝ) ^ 2)) 0 0 hM
      (one_div_le_one_div_of_le (by positivity) (by nlinarith)) le_rfl fun D _ ↦ ?_
    simp only [zero_mul, Nat.zero_div, Nat.cast_zero, mul_zero, zero_add, add_zero]
    exact mul_nonneg (Nat.cast_nonneg _)
      (add_nonneg (mul_nonneg zero_le_two h1) (mul_nonneg (by positivity) h2))
  have hu0 : AnalyticAt ℂ u 0 := by
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hb
    exact ModularPowerSeriesIndependence.analyticOnNhd_of_hasSum_ball ε _ u (fun q hq ↦ hball (by simpa using hq)) 0
      (Metric.mem_ball_self hε)
  have hr0Lt : exp (-2 * π * (1 / (8 * (M : ℝ) ^ 2))) < 1 := by
    have : 0 < 1 / (8 * (M : ℝ) ^ 2) := by positivity
    calc _ < exp 0 := exp_lt_exp.mpr (by nlinarith [pi_pos])
      _ = 1 := exp_zero
  obtain ⟨B, A, hB0, hA, hAB⟩ := hCP u (exp (-2 * π * (1 / (8 * (M : ℝ) ^ 2)))) hu hu0 hr0Lt
  obtain ⟨Y, hYNonneg, hYBound, hYBound3⟩ := exists_height_avoiding_q_poly_zeros M hM B hB0
  have hYPos2 : 0 < Y := lt_of_lt_of_le (by positivity) hYNonneg
  obtain ⟨K₀, hK₀, hK⟩ := q_poly_le_mul_unipotent_on_segment M hM Y hYPos2 B
    fun τ hτ ↦ (hYBound3 τ hτ).2
  obtain ⟨ua_mem_univ, hSA⟩ :=
    (isCompact_closedBall (0 : ℂ) _).exists_bound_of_continuousOn hA.continuousOn
  obtain ⟨BoundedSubdatumReduction, hSB⟩ := IsCompact.exists_bound_of_continuousOn
    (isCompact_closedBall (0 : ℂ) (exp (-2 * π * (1 / (8 * (M : ℝ) ^ 2)))))
    B.differentiable.continuous.continuousOn
  refine hC' M m Y (log 3 + 2 * log m + 2 * log (max ua_mem_univ 1 ^ m * max BoundedSubdatumReduction 1 ^ m) +
    2 * Y * (m * log K₀)) 2 hM hYNonneg hYBound fun D hD ↦ ?_
  exact ModularPowerSeriesIndependence.log_counting_estimate hSLeG hTop2 hIntegrable2 C U b' hStepLe2 hScaledSum4 hJoint3 hUAux6 M hM w u b hu hwu hb
    hinv m hm γ hinj B A hB0 hA hAB Y hYNonneg hYBound K₀ hK₀ hK (max ua_mem_univ 1) (max BoundedSubdatumReduction 1)
    (le_max_right _ _) (le_max_right _ _)
    (fun q hq ↦ (hSA q (mem_closedBall_zero_iff.mpr hq)).trans (le_max_left _ _))
    (fun q hq ↦ (hSB q (mem_closedBall_zero_iff.mpr hq)).trans (le_max_left _ _)) D hD

end ArithmeticResults
