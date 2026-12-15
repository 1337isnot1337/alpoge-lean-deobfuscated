/- Reading edition
Derives asymptotic limit formulas for q-series and the eta product at infinity to
determine the vanishing order and leading q-expansion coefficient of averaged theta-eta
modular forms.
-/

module
public import P.Consequences.T.ThetaKernelModularityInputs

@[expose] public section

namespace ArithmeticResults

open UpperHalfPlane Filter Topology Function Matrix
open scoped MatrixGroups ModularForm

private lemma tendsto_qSeries_atImInfty (h : ℝ) (hh : 0 < h) (a : ℕ → ℂ)
    (ha : ∀ τ : ℍ, Summable fun m ↦ a m * Periodic.qParam h τ ^ m) :
    Tendsto (fun τ : ℍ ↦ ∑' m, a m * Periodic.qParam h τ ^ m) atImInfty (𝓝 (a 0)) := by
  set r := ‖Periodic.qParam h (UpperHalfPlane.I : ℂ)‖ with hr
  have hr0 : 0 < r := norm_pos_iff.mpr (Periodic.qParam_ne_zero _)
  obtain ⟨C, hC⟩ := ((ha UpperHalfPlane.I).tendsto_atTop_zero.norm).bddAbove_range
  have hCoeffBound2 : ∀ m, ‖a m‖ * r ^ m ≤ C := fun m ↦ by
    have := hC ⟨m, rfl⟩
    simpa [norm_mul, norm_pow, hr] using this
  have hlim : ∑' m, a m * (0 : ℂ) ^ m = a 0 := by
    rw [tsum_eq_single 0]
    · simp
    · intro m hm
      simp [hm]
  rw [← hlim]
  refine tendsto_tsum_of_dominated_convergence (bound := fun m ↦ C * (1 / 2 : ℝ) ^ m) ?_ ?_ ?_
  · exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left C
  · intro m
    exact tendsto_const_nhds.mul
      (((continuous_pow m).tendsto 0).comp (qParam_tendsto_atImInfty hh))
  · have hq := (qParam_tendsto_atImInfty hh).eventually
      (Metric.ball_mem_nhds (0 : ℂ) (half_pos hr0))
    filter_upwards [hq] with τ hτ m
    rw [dist_zero_right] at hτ
    rw [norm_mul, norm_pow]
    calc ‖a m‖ * ‖Periodic.qParam h τ‖ ^ m ≤ ‖a m‖ * (r / 2) ^ m := by gcongr
      _ = ‖a m‖ * r ^ m * (1 / 2) ^ m := by rw [div_eq_mul_one_div r, mul_pow]; ring
      _ ≤ C * (1 / 2) ^ m := by gcongr; exact hCoeffBound2 m

private lemma tendsto_qSeries_div_qParam_pow (h : ℝ) (hh : 0 < h) (a : ℕ → ℂ) (F : ℍ → ℂ) (j : ℕ)
    (hF : ∀ τ : ℍ, HasSum (fun m ↦ a m * Periodic.qParam h τ ^ m) (F τ))
    (hz : ∀ m < j, a m = 0) :
    Tendsto (fun τ : ℍ ↦ F τ / Periodic.qParam h τ ^ j) atImInfty (𝓝 (a j)) := by
  have key : ∀ τ : ℍ, HasSum (fun m ↦ a (m + j) * Periodic.qParam h τ ^ m)
      (F τ / Periodic.qParam h τ ^ j) := by
    intro τ
    have hq : Periodic.qParam h τ ^ j ≠ 0 := pow_ne_zero _ (Periodic.qParam_ne_zero _)
    have h1 := (hasSum_nat_add_iff' j).mpr (hF τ)
    have h0 : ∑ i ∈ Finset.range j, a i * Periodic.qParam h τ ^ i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by rw [hz i (Finset.mem_range.mp hi), zero_mul]
    rw [h0, sub_zero] at h1
    convert h1.div_const (Periodic.qParam h τ ^ j) using 1
    funext m
    rw [pow_add]
    field_simp
  have := tendsto_qSeries_atImInfty h hh (fun m ↦ a (m + j)) (fun τ ↦ (key τ).summable)
  simpa using this.congr fun τ ↦ (key τ).tsum_eq

private lemma qSeries_vanish_and_leading_coeff (h : ℝ) (hh : 0 < h) (a : ℕ → ℂ) (F : ℍ → ℂ) (t : ℕ) (L : ℂ)
    (hF : ∀ τ : ℍ, HasSum (fun m ↦ a m * Periodic.qParam h τ ^ m) (F τ))
    (hL : Tendsto (fun τ : ℍ ↦ F τ / Periodic.qParam h τ ^ t) atImInfty (𝓝 L)) :
    (∀ m < t, a m = 0) ∧ a t = L := by
  have hLowCoeffZero : ∀ m < t, a m = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro hm
      have h1 := tendsto_qSeries_div_qParam_pow h hh a F m hF fun i hi ↦ ih i hi (hi.trans hm)
      have h2 : Tendsto (fun τ : ℍ ↦ Periodic.qParam h τ ^ (t - m) *
          (F τ / Periodic.qParam h τ ^ t)) atImInfty (𝓝 (0 ^ (t - m) * L)) :=
        ((qParam_tendsto_atImInfty hh).pow (t - m)).mul hL
      rw [zero_pow (by omega), zero_mul] at h2
      refine tendsto_nhds_unique h1 (h2.congr fun τ ↦ ?_)
      have hq := Periodic.qParam_ne_zero (h := h) (τ : ℂ)
      have e : Periodic.qParam h τ ^ t =
          Periodic.qParam h τ ^ (t - m) * Periodic.qParam h τ ^ m := by
        rw [← pow_add, Nat.sub_add_cancel hm.le]
      rw [e]
      field_simp
  exact ⟨hLowCoeffZero, tendsto_nhds_unique (tendsto_qSeries_div_qParam_pow h hh a F t hF hLowCoeffZero) hL⟩

private lemma tendsto_eta_product_atImInfty :
    Tendsto (fun τ : ℍ ↦ ∏' n : ℕ, (1 - ModularForm.eta_q n τ)) atImInfty (𝓝 1) := by
  have hProdTendsto : Tendsto (fun q : ℂ ↦ ∏' (n : ℕ), (1 - q ^ (n + 1))) (𝓝 0) (𝓝 1) := by
    have := tendsto_tprod_one_add_of_dominated_convergence (𝓕 := 𝓝 0) (g := 0)
      (f := fun (q : ℂ) (n : ℕ) ↦ -q ^ (n + 1)) (bound := fun n ↦ (1 / 2 : ℝ) ^ (n + 1))
    simp only [Pi.zero_apply, norm_neg, norm_pow, add_zero, tprod_one] at this
    simp_rw [sub_eq_add_neg]
    refine this
      (by simpa only [pow_succ'] using (summable_geometric_of_abs_lt_one (by norm_num)).mul_left _)
      (fun k ↦ by simpa using ((continuous_pow (M := ℂ) (k + 1)).tendsto 0).neg) ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)] with q hq k
    exact pow_le_pow_left₀ (norm_nonneg _) (mem_ball_zero_iff.mp hq).le _
  exact hProdTendsto.comp (qParam_tendsto_atImInfty zero_lt_one)

private lemma qParam_mul_eq_qParam_pow (p n s t : ℕ) (hp : p ≠ 0) (ht : n + p * s = 24 * t) (τ : ℂ) :
    Periodic.qParam (24 * p) τ ^ n * Periodic.qParam 24 τ ^ s = Periodic.qParam p τ ^ t := by
  simp only [Periodic.qParam, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  have hc : (n : ℂ) + p * s = 24 * t := by exact_mod_cast ht
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp
  push_cast
  field_simp
  linear_combination τ * hc

theorem theta_eta_leading_qExpansion_coeff : ThetaKernelQExpansionData := by
  intro p n s k _ κ ρ S γ hGammaSpec hp hParams hSign hIntegral51
  have hpp : p.Prime := Fact.out
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
  have hDvd24 : 24 ∣ n + p * s := by
    obtain ⟨hn, hPCond, hs⟩ := hParams
    rcases hs with ⟨h3, rfl, rfl⟩ | ⟨h3, rfl, rfl⟩ <;> omega
  obtain ⟨t, ht⟩ := hDvd24
  have hQuotientT : (n + p * s) / 24 = t := by omega
  rw [hQuotientT]
  choose a b hab hNonneg6 using (hGammaSpec p n s k κ ρ hp hParams hSign hIntegral51).2
  have hCoeffSpec : ∀ y, (∀ m < t, (a y m : ℂ) = 0) ∧ (a y t : ℂ) = thetaShellSum n κ y := by
    intro y
    refine qSeries_vanish_and_leading_coeff p hp0 (fun m ↦ (a y m : ℂ)) (fun τ ↦ etaTwist κ s τ y) t _
      (fun τ ↦ (hab y τ).1) ?_
    have hb := tendsto_qSeries_div_qParam_pow p hp0 (fun m ↦ (b y m : ℂ))
      (fun τ ↦ thetaComponent κ τ y / Periodic.qParam (24 * p) τ ^ n) 0 (fun τ ↦ (hab y τ).2)
      (fun m hm ↦ absurd hm (Nat.not_lt_zero m))
    simp only [pow_zero, div_one] at hb
    have hlim := hb.mul (tendsto_eta_product_atImInfty.pow s)
    have hLeadCoeff : ((b y 0 : ℤ) : ℂ) * 1 ^ s = ((thetaShellSum n κ y : ℤ) : ℂ) := by
      rw [one_pow, mul_one, hNonneg6 y]
      rfl
    rw [hLeadCoeff] at hlim
    refine hlim.congr fun τ ↦ ?_
    have hq := Periodic.qParam_ne_zero (h := (24 * p : ℝ)) (τ : ℂ)
    have hq' := Periodic.qParam_ne_zero (h := (24 : ℝ)) (τ : ℂ)
    rw [etaTwist, ModularForm.eta, ← qParam_mul_eq_qParam_pow p n s t hpp.ne_zero ht, mul_pow]
    field_simp
  refine ⟨fun m x ↦ ∑ h ∈ S, ∑ y, (∏ i, ρ (h * γ) (x i) (y i)) * (a y m : ℂ), ?_, ?_, ?_, ?_⟩
  · intro τ x
    have := hasSum_sum fun h (_ : h ∈ S) ↦ hasSum_sum fun y (_ : y ∈ Finset.univ) ↦
      (hab y τ).1.mul_left (∏ i, ρ (h * γ) (x i) (y i))
    unfold tensorAction
    convert this using 1
    funext m
    simp only [Finset.sum_mul, mul_assoc]
  · intro m x
    rw [Finset.mul_sum]
    refine Subring.sum_mem _ fun h _ ↦ ?_
    rw [Finset.mul_sum]
    refine Subring.sum_mem _ fun y _ ↦ ?_
    have e : (p : ℂ) ^ 6 * ((∏ i, ρ (h * γ) (x i) (y i)) * (a y m : ℂ)) =
        (∏ i, ((p : ℂ) ^ 2 * ρ (h * γ) (x i) (y i))) * (a y m : ℂ) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      ring
    rw [e]
    exact Subring.mul_mem _ (Subring.prod_mem _ fun i _ ↦ hIntegral51.2.1 _ _ _)
      (intCast_mem _ _)
  · intro m x hm
    exact Finset.sum_eq_zero fun h _ ↦ Finset.sum_eq_zero fun y _ ↦ by
      rw [(hCoeffSpec y).1 m hm, mul_zero]
  · intro x
    exact Finset.sum_congr rfl fun h _ ↦ Finset.sum_congr rfl fun y _ ↦ by rw [(hCoeffSpec y).2]

end ArithmeticResults
