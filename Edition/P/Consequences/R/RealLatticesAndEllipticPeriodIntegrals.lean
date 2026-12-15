/- Reading edition
Shows that lattices with real invariants g2 and g3 are stable under conjugation and that
half-periods sit at the cubic roots. Periods are then expressed as improper integrals of
1/√(4x³−g2x−g3).
-/

module
public import P.Consequences.E.EllipticLSeriesPeriodBoundStatements

@[expose] public section

namespace ArithmeticResults

open PeriodPair MeasureTheory Set Filter Topology

private noncomputable def conjPeriodPair (L : PeriodPair) : PeriodPair where
  ω₁ := starRingEnd ℂ L.ω₁
  ω₂ := starRingEnd ℂ L.ω₂
  indep := LinearIndependent.pair_iff.2 fun s t h => LinearIndependent.pair_iff.1 L.indep s t (by
    simpa [Complex.real_smul] using congrArg (starRingEnd ℂ) h)

private lemma mem_conj_lattice_iff {L : PeriodPair} {z : ℂ} :
    z ∈ (conjPeriodPair L).lattice ↔ starRingEnd ℂ z ∈ L.lattice := by
  simp only [PeriodPair.mem_lattice, conjPeriodPair]
  exact ⟨fun ⟨m, n, h⟩ => ⟨m, n, by simp [← h]⟩,
    fun ⟨m, n, h⟩ => ⟨m, n, by rw [← Complex.conj_conj z, ← h]; simp⟩⟩

private lemma conj_eisensteinG (L : PeriodPair) (n : ℕ) :
    (conjPeriodPair L).G n = starRingEnd ℂ (L.G n) := by
  let e : L.lattice ≃ (conjPeriodPair L).lattice :=
    ⟨fun l => ⟨starRingEnd ℂ l, mem_conj_lattice_iff.2 (by simp)⟩,
      fun l => ⟨starRingEnd ℂ l, mem_conj_lattice_iff.1 l.2⟩, fun l => by simp, fun l => by simp⟩
  rw [PeriodPair.G, PeriodPair.G, Complex.conj_tsum, ← e.tsum_eq]
  simp [e]

private lemma eisensteinG_real_of_real_invariants (hrec : EvenEisensteinRecurrence) (L : PeriodPair)
    (h₂ : starRingEnd ℂ L.g₂ = L.g₂) (h₃ : starRingEnd ℂ L.g₃ = L.g₃) :
    ∀ n, 3 ≤ n → starRingEnd ℂ (L.G n) = L.G n := by
  have h4 : starRingEnd ℂ (L.G 4) = L.G 4 := by
    have h : starRingEnd ℂ (60 * L.G 4) = 60 * L.G 4 := h₂
    rw [map_mul, map_ofNat] at h
    exact mul_left_cancel₀ (by norm_num) h
  have hG6Real : starRingEnd ℂ (L.G 6) = L.G 6 := by
    have h : starRingEnd ℂ (140 * L.G 6) = 140 * L.G 6 := h₃
    rw [map_mul, map_ofNat] at h
    exact mul_left_cancel₀ (by norm_num) h
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro hn
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ho
  · obtain rfl : n = 2 * k := by omega
    rcases (by omega : k = 2 ∨ k = 3 ∨ 4 ≤ k) with rfl | rfl | hPowSplit
    · exact h4
    · exact hG6Real
    have key : starRingEnd ℂ (((2 * k + 1) * (k - 3) : ℂ) * ((2 * k - 1) * L.G (2 * k))) =
        ((2 * k + 1) * (k - 3) : ℂ) * ((2 * k - 1) * L.G (2 * k)) := by
      rw [hrec L k hPowSplit, map_mul, map_sum, map_ofNat]
      refine congrArg _ (Finset.sum_congr rfl fun m hm => ?_)
      rw [Finset.mem_Icc] at hm
      simp [map_ofNat, ih (2 * m) (by omega) (by omega), ih (2 * (k - m)) (by omega) (by omega)]
    simp only [map_mul, map_add, map_sub, map_natCast, map_ofNat, map_one] at key
    have hk : (k : ℂ) - 3 ≠ 0 := sub_ne_zero.2 (by exact_mod_cast (by omega : k ≠ 3))
    have hTwoKAddOne : (2 * k + 1 : ℂ) ≠ 0 := by exact_mod_cast (by omega : 2 * k + 1 ≠ 0)
    have hTwoKSubOne : (2 * k - 1 : ℂ) ≠ 0 := sub_ne_zero.2 (by exact_mod_cast (by omega : 2 * k ≠ 1))
    exact mul_left_cancel₀ hTwoKSubOne (mul_left_cancel₀ (mul_ne_zero hTwoKAddOne hk) key)
  · rw [L.G_eq_zero_of_odd n ho, map_zero]

private lemma weierstrassPExcept_conj_eventuallyEq (hrec : EvenEisensteinRecurrence) (L : PeriodPair)
    (h₂ : starRingEnd ℂ L.g₂ = L.g₂) (h₃ : starRingEnd ℂ L.g₃ = L.g₃) :
    (fun z => L.weierstrassPExcept 0 z - (conjPeriodPair L).weierstrassPExcept 0 z) =ᶠ[𝓝 0]
      0 := by
  have h2 := (conjPeriodPair L).hasFPowerSeriesAt_weierstrassPExcept 0
  have hCoeffFun : (fun i : ℕ => if i = 0 then (conjPeriodPair L).weierstrassPExcept 0 0 else
      (i + 1) * (conjPeriodPair L).sumInvPow 0 (i + 2)) =
      fun i : ℕ => if i = 0 then L.weierstrassPExcept 0 0 else (i + 1) * L.sumInvPow 0 (i + 2) := by
    funext i
    split_ifs with hi
    · simp
    · rw [PeriodPair.sumInvPow_zero, PeriodPair.sumInvPow_zero, conj_eisensteinG,
        eisensteinG_real_of_real_invariants hrec L h₂ h₃ _ (by omega)]
  rw [hCoeffFun] at h2
  have h3 := (L.hasFPowerSeriesAt_weierstrassPExcept 0).sub h2
  rw [sub_self] at h3
  filter_upwards [h3.eventually_eq_zero] with z hz
  simpa using hz

private lemma weierstrassP_eq_conj_lattice (hrec : EvenEisensteinRecurrence) (L : PeriodPair)
    (h₂ : starRingEnd ℂ L.g₂ = L.g₂) (h₃ : starRingEnd ℂ L.g₃ = L.g₃) {z : ℂ}
    (hz : z ∉ L.lattice) (hz' : z ∉ (conjPeriodPair L).lattice) :
    L.weierstrassP z = (conjPeriodPair L).weierstrassP z := by
  set L' := conjPeriodPair L
  have hc (M : PeriodPair) : (M.lattice : Set ℂ).Countable := Set.countable_coe_iff.1
    (Countable.of_equiv (ℤ × ℤ) M.latticeEquivProd.toEquiv.symm)
  have hS := ((hc L).union (hc L')).mono (sdiff_subset (t := {0}))
  have hU := (hS.isConnected_compl_of_one_lt_rank
    (Complex.rank_real_complex ▸ Nat.one_lt_ofNat)).isPreconnected
  have hF : AnalyticOnNhd ℂ (fun z => L.weierstrassPExcept 0 z - L'.weierstrassPExcept 0 z)
      (((L.lattice : Set ℂ) ∪ L'.lattice) \ {0})ᶜ := fun w hw =>
    (L.analyticOnNhd_weierstrassPExcept 0 w fun h => hw ⟨Or.inl h.1, h.2⟩).sub
      (L'.analyticOnNhd_weierstrassPExcept 0 w fun h => hw ⟨Or.inr h.1, h.2⟩)
  have hEqOnZero := hF.eqOn_zero_of_preconnected_of_eventuallyEq_zero hU (fun h => h.2 rfl)
    (weierstrassPExcept_conj_eventuallyEq hrec L h₂ h₃) (fun h => h.1.elim hz hz')
  have e1 := L.weierstrassPExcept_add 0 z
  have e2 := L'.weierstrassPExcept_add 0 z
  simp only [ZeroMemClass.coe_zero] at e1 e2
  rw [← e1, ← e2, sub_eq_zero.1 hEqOnZero]

private lemma mem_lattice_of_mem_conj (hrec : EvenEisensteinRecurrence) (L : PeriodPair)
    (h₂ : starRingEnd ℂ L.g₂ = L.g₂) (h₃ : starRingEnd ℂ L.g₃ = L.g₃) {l : ℂ}
    (hl : l ∈ (conjPeriodPair L).lattice) : l ∈ L.lattice := by
  by_contra hlNotMem3
  set L' := conjPeriodPair L
  have hnhds : ((L'.lattice : Set ℂ) \ {l} ∪ L.lattice)ᶜ ∈ 𝓝 l :=
    ((L'.isClosed_of_subset_lattice sdiff_subset).union L.isClosed_lattice).isOpen_compl.mem_nhds
      fun h => h.elim (fun h => h.2 rfl) hlNotMem3
  have heq : L'.weierstrassP =ᶠ[𝓝[≠] l] L.weierstrassP := by
    filter_upwards [nhdsWithin_le_nhds hnhds, self_mem_nhdsWithin] with z hz hzNe29
    exact (weierstrassP_eq_conj_lattice hrec L h₂ h₃ (fun h => hz (Or.inr h))
      (fun h => hz (Or.inl ⟨h, hzNe29⟩))).symm
  have hnn := (L.analyticOnNhd_weierstrassP l hlNotMem3).meromorphicOrderAt_nonneg
  rw [← meromorphicOrderAt_congr heq, L'.order_weierstrassP l hl] at hnn
  exact absurd hnn (by decide)

private lemma conj_mem_lattice_of_real_invariants (hrec : EvenEisensteinRecurrence) (L : PeriodPair)
    (h₂ : starRingEnd ℂ L.g₂ = L.g₂) (h₃ : starRingEnd ℂ L.g₃ = L.g₃) {z : ℂ}
    (hz : z ∈ L.lattice) : starRingEnd ℂ z ∈ L.lattice :=
  mem_lattice_of_mem_conj hrec L h₂ h₃ (by rw [mem_conj_lattice_iff, Complex.conj_conj]; exact hz)

private def latticeConjEquiv (L : PeriodPair) (hL : ∀ z ∈ L.lattice, starRingEnd ℂ z ∈ L.lattice) :
    L.lattice ≃ L.lattice where
  toFun l := ⟨starRingEnd ℂ l, hL l l.2⟩
  invFun l := ⟨starRingEnd ℂ l, hL l l.2⟩
  left_inv l := by ext; simp
  right_inv l := by ext; simp

private lemma weierstrassP_conj (L : PeriodPair)
    (hL : ∀ z ∈ L.lattice, starRingEnd ℂ z ∈ L.lattice) (z : ℂ) :
    L.weierstrassP (starRingEnd ℂ z) = starRingEnd ℂ (L.weierstrassP z) := by
  rw [weierstrassP, weierstrassP, Complex.conj_tsum, ← (latticeConjEquiv L hL).tsum_eq]
  exact tsum_congr fun l => by simp [latticeConjEquiv]

private lemma derivWeierstrassP_conj (L : PeriodPair)
    (hL : ∀ z ∈ L.lattice, starRingEnd ℂ z ∈ L.lattice) (z : ℂ) :
    L.derivWeierstrassP (starRingEnd ℂ z) = starRingEnd ℂ (L.derivWeierstrassP z) := by
  rw [derivWeierstrassP, derivWeierstrassP, map_neg, Complex.conj_tsum,
    ← (latticeConjEquiv L hL).tsum_eq]
  exact congrArg _ (tsum_congr fun l => by simp [latticeConjEquiv, map_ofNat])

private lemma derivWeierstrassP_half_period_eq_zero (L : PeriodPair) {h : ℂ} (h2 : 2 * h ∈ L.lattice) :
    L.derivWeierstrassP h = 0 := by
  have h1 := L.derivWeierstrassP_sub_coe h ⟨2 * h, h2⟩
  rw [show h - ((⟨2 * h, h2⟩ : L.lattice) : ℂ) = -h by simp; ring,
    L.derivWeierstrassP_neg] at h1
  linear_combination -h1 / 2

private lemma distinct_roots_sum_sq_eq {g₂ g₃ x y : ℂ} (hx : 4 * x ^ 3 - g₂ * x - g₃ = 0)
    (hy : 4 * y ^ 3 - g₂ * y - g₃ = 0) (hxy : x ≠ y) : 4 * (x ^ 2 + x * y + y ^ 2) = g₂ := by
  have h : (x - y) * (4 * (x ^ 2 + x * y + y ^ 2) - g₂) = 0 := by linear_combination hx - hy
  linear_combination (mul_eq_zero.1 h).resolve_left (sub_ne_zero.2 hxy)

private lemma distinct_cubic_roots_sum_zero {g₂ g₃ x y z : ℂ} (hx : 4 * x ^ 3 - g₂ * x - g₃ = 0)
    (hy : 4 * y ^ 3 - g₂ * y - g₃ = 0) (hz : 4 * z ^ 3 - g₂ * z - g₃ = 0) (hxy : x ≠ y)
    (hxz : x ≠ z) (hyz : y ≠ z) : x + y + z = 0 := by
  have h : (y - z) * (x + y + z) = 0 := by
    linear_combination (distinct_roots_sum_sq_eq hx hy hxy - distinct_roots_sum_sq_eq hx hz hxz) / 4
  exact (mul_eq_zero.1 h).resolve_left (sub_ne_zero.2 hyz)

private lemma distinct_roots_nondegenerate {g₂ g₃ x y z : ℂ} (hx : 4 * x ^ 3 - g₂ * x - g₃ = 0)
    (hy : 4 * y ^ 3 - g₂ * y - g₃ = 0) (hz : 4 * z ^ 3 - g₂ * z - g₃ = 0) (hxy : x ≠ y)
    (hxz : x ≠ z) (hyz : y ≠ z) : 12 * x ^ 2 - g₂ ≠ 0 ∧ g₂ - 3 * x ^ 2 ≠ 0 := by
  have h1 := distinct_roots_sum_sq_eq hx hy hxy
  have hs := distinct_cubic_roots_sum_zero hx hy hz hxy hxz hyz
  constructor
  · rw [show 12 * x ^ 2 - g₂ = 4 * (x - y) * (x - z) by linear_combination h1 + 4 * (x - y) * hs]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (sub_ne_zero.2 hxy)) (sub_ne_zero.2 hxz)
  · rw [show g₂ - 3 * x ^ 2 = (y - z) ^ 2 by linear_combination -h1 + (x + 3 * y - z) * hs]
    exact pow_ne_zero 2 (sub_ne_zero.2 hyz)

private lemma not_mem_lattice_of_nonintegral_coords2 (L : PeriodPair) {α β : ℚ} {z : ℂ} (hz : z = α * L.ω₁ + β * L.ω₂)
    (h : ¬ (α.den = 1 ∧ β.den = 1)) : z ∉ L.lattice :=
  hz ▸ mul_ω₁_add_mul_ω₂_mem_lattice.not.mpr h

private lemma cubic_root_of_deriv_zero (L : PeriodPair) {h : ℂ} (hh : h ∉ L.lattice)
    (hd : L.derivWeierstrassP h = 0) :
    4 * L.weierstrassP h ^ 3 - L.g₂ * L.weierstrassP h - L.g₃ = 0 := by
  linear_combination -L.derivWeierstrassP_sq h hh + L.derivWeierstrassP h * hd

private lemma cubic_root_is_half_period_value (hF : WeierstrassPFiberDescription) (L : PeriodPair) {x : ℂ}
    (hx : 4 * x ^ 3 - L.g₂ * x - L.g₃ = 0) :
    ∃ h : ℂ, h ∉ L.lattice ∧ 2 * h ∈ L.lattice ∧ L.weierstrassP h = x ∧
      ∃ y z : ℂ, 4 * y ^ 3 - L.g₂ * y - L.g₃ = 0 ∧ 4 * z ^ 3 - L.g₂ * z - L.g₃ = 0 ∧
        x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  have n₁ : L.ω₁ / 2 ∉ L.lattice := L.ω₁_div_two_notMem_lattice
  have n₂ : L.ω₂ / 2 ∉ L.lattice := L.ω₂_div_two_notMem_lattice
  have n₃ : (L.ω₁ + L.ω₂) / 2 ∉ L.lattice :=
    not_mem_lattice_of_nonintegral_coords2 L (α := 1 / 2) (β := 1 / 2) (by push_cast; ring) (by norm_num)
  have two_smul_half_smul : ∀ w ∈ L.lattice, 2 * (w / 2) ∈ L.lattice := fun w hw => by
    rwa [mul_div_cancel₀ _ two_ne_zero]
  have m₁ := two_smul_half_smul _ L.ω₁_mem_lattice
  have m₂ := two_smul_half_smul _ L.ω₂_mem_lattice
  have m₃ := two_smul_half_smul _ (add_mem L.ω₁_mem_lattice L.ω₂_mem_lattice)
  have ne : ∀ {z w : ℂ}, z ∉ L.lattice → w ∉ L.lattice → z - w ∉ L.lattice →
      z + w ∉ L.lattice → L.weierstrassP z ≠ L.weierstrassP w :=
    fun hz hw h1 h2 h => ((hF L).2 _ hz _ hw h).elim h1 h2
  have d₁₂ := ne n₁ n₂ (not_mem_lattice_of_nonintegral_coords2 L (α := 1 / 2) (β := -1 / 2) (by push_cast; ring)
    (by norm_num)) (not_mem_lattice_of_nonintegral_coords2 L (α := 1 / 2) (β := 1 / 2) (by push_cast; ring) (by norm_num))
  have hNe := ne n₁ n₃ (not_mem_lattice_of_nonintegral_coords2 L (α := 0) (β := -1 / 2) (by push_cast; ring)
    (by norm_num)) (not_mem_lattice_of_nonintegral_coords2 L (α := 1) (β := 1 / 2) (by push_cast; ring) (by norm_num))
  have d₂₃ := ne n₂ n₃ (not_mem_lattice_of_nonintegral_coords2 L (α := -1 / 2) (β := 0) (by push_cast; ring)
    (by norm_num)) (not_mem_lattice_of_nonintegral_coords2 L (α := 1 / 2) (β := 1) (by push_cast; ring) (by norm_num))
  have r₁ := cubic_root_of_deriv_zero L n₁ (derivWeierstrassP_half_period_eq_zero L m₁)
  have r₂ := cubic_root_of_deriv_zero L n₂ (derivWeierstrassP_half_period_eq_zero L m₂)
  have r₃ := cubic_root_of_deriv_zero L n₃ (derivWeierstrassP_half_period_eq_zero L m₃)
  by_cases hx₁ : x = L.weierstrassP (L.ω₁ / 2)
  · exact ⟨_, n₁, m₁, hx₁.symm, _, _, r₂, r₃, hx₁ ▸ d₁₂, hx₁ ▸ hNe, d₂₃⟩
  by_cases hx₂ : x = L.weierstrassP (L.ω₂ / 2)
  · exact ⟨_, n₂, m₂, hx₂.symm, _, _, r₁, r₃, hx₂ ▸ d₁₂.symm, hx₂ ▸ d₂₃, hNe⟩
  have hx₃ : x = L.weierstrassP ((L.ω₁ + L.ω₂) / 2) := by
    by_contra hx₃
    have h' := distinct_cubic_roots_sum_zero hx r₂ r₃ hx₂ hx₃ d₂₃
    exact hx₁ (by linear_combination h' - distinct_cubic_roots_sum_zero r₁ r₂ r₃ d₁₂ hNe d₂₃)
  exact ⟨_, n₃, m₃, hx₃.symm, _, _, r₁, r₂, hx₃ ▸ hNe.symm, hx₃ ▸ d₂₃.symm, d₁₂⟩

private lemma two_mul_mem_lattice_of_deriv_p_eq_zero (hF : WeierstrassPFiberDescription) (L : PeriodPair) {z : ℂ}
    (hz : z ∉ L.lattice) (h : L.derivWeierstrassP z = 0) : 2 * z ∈ L.lattice := by
  obtain ⟨w, hw, hwProp, hwz, -⟩ := cubic_root_is_half_period_value hF L (cubic_root_of_deriv_zero L hz h)
  rcases (hF L).2 z hz w hw hwz.symm with h1 | h1
  · convert add_mem (add_mem h1 h1) hwProp using 1; ring
  · convert sub_mem (add_mem h1 h1) hwProp using 1; ring

private lemma half_period_value_nondegenerate (hF : WeierstrassPFiberDescription) (L : PeriodPair) {h : ℂ}
    (hh : h ∉ L.lattice) (h2 : 2 * h ∈ L.lattice) :
    12 * L.weierstrassP h ^ 2 - L.g₂ ≠ 0 ∧ L.g₂ - 3 * L.weierstrassP h ^ 2 ≠ 0 := by
  have hr := cubic_root_of_deriv_zero L hh (derivWeierstrassP_half_period_eq_zero L h2)
  obtain ⟨-, -, -, -, y, z, hy, hz, hxy, hxz, hyz⟩ := cubic_root_is_half_period_value hF L hr
  exact distinct_roots_nondegenerate hr hy hz hxy hxz hyz

private lemma improper_integral_of_inverse_ode {P f f' : ℝ → ℝ} {a : ℝ} (ha : 0 < a)
    (hf : ∀ t ∈ Ioc 0 a, HasDerivAt f (f' t) t) (hf' : ∀ t ∈ Ioo 0 a, f' t ≠ 0)
    (hContinuous9 : ContinuousOn f' (Ioo 0 a)) (hsq : ∀ t ∈ Ioo 0 a, f' t ^ 2 = P (f t))
    (hlim : Tendsto f (𝓝[>] 0) atTop) :
    (∀ x ∈ Ioi (f a), 0 < P x) ∧ IntegrableOn (fun x => (√(P x))⁻¹) (Ioi (f a)) ∧
      ∫ x in Ioi (f a), (√(P x))⁻¹ = a := by
  have hcont : ContinuousOn f (Ioc 0 a) := fun t ht => (hf t ht).continuousAt.continuousWithinAt
  have hsub : Ioo 0 a ⊆ Ioc 0 a := Ioo_subset_Ioc_self
  have hneg : ∀ t ∈ Ioo 0 a, f' t < 0 := by
    by_contra! hcon
    obtain ⟨t₀, ht₀, ht0Spec⟩ := hcon
    have hpos : ∀ t ∈ Ioo 0 a, 0 < f' t := fun t ht => by
      by_contra! hle
      obtain ⟨s, hs, hs0⟩ := isPreconnected_Ioo.intermediate_value ht ht₀ hContinuous9 ⟨hle, ht0Spec⟩
      exact hf' s hs hs0
    have hmono : StrictMonoOn f (Ioc 0 a) :=
      strictMonoOn_of_hasDerivWithinAt_pos (f' := f') (convex_Ioc 0 a) hcont
        (fun t ht => (hf t (hsub (by simpa using ht))).hasDerivWithinAt)
        (fun t ht => hpos t (by simpa using ht))
    obtain ⟨t, hfGt, htMem⟩ :=
      ((hlim.eventually_gt_atTop (f (a / 2))).and (Ioo_mem_nhdsGT (half_pos ha))).exists
    have : f t < f (a / 2) := hmono ⟨htMem.1, by linarith [htMem.2]⟩ ⟨half_pos ha, by linarith⟩ htMem.2
    linarith
  have hanti : StrictAntiOn f (Ioc 0 a) :=
    strictAntiOn_of_hasDerivWithinAt_neg (f' := f') (convex_Ioc 0 a) hcont
      (fun t ht => (hf t (hsub (by simpa using ht))).hasDerivWithinAt)
      (fun t ht => hneg t (by simpa using ht))
  have haMem : a ∈ Ioc 0 a := ⟨ha, le_rfl⟩
  have himage : f '' Ioo 0 a = Ioi (f a) := by
    ext x
    refine ⟨fun ⟨t, ht, hx⟩ => hx ▸ hanti (hsub ht) haMem ht.2, fun hx => ?_⟩
    obtain ⟨s, hs1, hsSq2⟩ := ((hlim.eventually_gt_atTop x).and (Ioo_mem_nhdsGT ha)).exists
    obtain ⟨t, ht, htx⟩ := intermediate_value_Icc' hsSq2.2.le
      (hcont.mono fun t ht => ⟨lt_of_lt_of_le hsSq2.1 ht.1, ht.2⟩) ⟨le_of_lt hx, hs1.le⟩
    exact ⟨t, ⟨lt_of_lt_of_le hsSq2.1 ht.1,
      lt_of_le_of_ne ht.2 fun h => by subst h; exact (ne_of_gt hx) htx.symm⟩, htx⟩
  have hderiv : ∀ t ∈ Ioo 0 a, HasDerivWithinAt f (f' t) (Ioo 0 a) t :=
    fun t ht => (hf t (hsub ht)).hasDerivWithinAt
  have hinj : InjOn f (Ioo 0 a) := (hanti.mono hsub).injOn
  have hJacobian : EqOn (fun t => |f' t| • (√(P (f t)))⁻¹) (fun _ => (1 : ℝ)) (Ioo 0 a) := by
    intro t ht
    dsimp only
    rw [smul_eq_mul, ← hsq t ht, Real.sqrt_sq_eq_abs, mul_inv_cancel₀ (abs_ne_zero.2 (hf' t ht))]
  refine ⟨?_, ?_, ?_⟩
  · rw [← himage]
    rintro x ⟨t, ht, rfl⟩
    rw [← hsq t ht]
    have := hf' t ht
    positivity
  · rw [← himage, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hderiv hinj]
    exact (integrableOn_const (by simp) (by simp)).congr_fun hJacobian.symm measurableSet_Ioo
  · rw [← himage, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj,
      setIntegral_congr_fun measurableSet_Ioo hJacobian]
    simp [ha.le]

private lemma mobius_image_Ioi_eq_Ioo {a b c : ℝ} (hcb : c < b) (hba : b < a) :
    (fun x => c + (a - c) * (b - c) * (x - c)⁻¹) '' Ioi a = Ioo c b := by
  have hk : 0 < (a - c) * (b - c) := mul_pos (by linarith) (by linarith)
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx : a < x := hx
    have h1 : 0 < x - c := by linarith
    have h2 := mul_pos hk (inv_pos.2 h1)
    have h3 : (a - c) * (b - c) * (x - c)⁻¹ < b - c := by
      rw [← div_eq_mul_inv, div_lt_iff₀ h1]
      nlinarith
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    have hy : 0 < y - c := by linarith
    refine ⟨c + (a - c) * (b - c) * (y - c)⁻¹, ?_, ?_⟩
    · have h3 : a - c < (a - c) * (b - c) * (y - c)⁻¹ := by
        rw [← div_eq_mul_inv, lt_div_iff₀ hy]
        nlinarith
      exact mem_Ioi.2 (by linarith)
    · have hy' : y - c ≠ 0 := hy.ne'
      have hk' : (a - c) * (b - c) ≠ 0 := hk.ne'
      simp only [add_sub_cancel_left]
      rw [mul_inv ((a - c) * (b - c)), inv_inv, ← mul_assoc, mul_inv_cancel₀ hk', one_mul]
      ring

private lemma elliptic_integral_Ioo_eq_Ioi {a b c : ℝ} (hcb : c < b) (hba : b < a)
    (hi : IntegrableOn (fun x => (√(4 * (x - a) * (x - b) * (x - c)))⁻¹) (Ioi a)) :
    IntegrableOn (fun x => (√(4 * (x - a) * (x - b) * (x - c)))⁻¹) (Ioo c b) ∧
      ∫ x in Ioo c b, (√(4 * (x - a) * (x - b) * (x - c)))⁻¹ =
        ∫ x in Ioi a, (√(4 * (x - a) * (x - b) * (x - c)))⁻¹ := by
  have hk : 0 < (a - c) * (b - c) := mul_pos (by linarith) (by linarith)
  have hderiv : ∀ x ∈ Ioi a, HasDerivWithinAt (fun x => c + (a - c) * (b - c) * (x - c)⁻¹)
      ((a - c) * (b - c) * (-1 / (x - c) ^ 2)) (Ioi a) x := by
    intro x hx
    have hx0 : x - c ≠ 0 := by have : a < x := hx; linarith
    have := ((((hasDerivAt_id x).sub_const c).inv hx0).const_mul ((a - c) * (b - c))).const_add c
    simpa using this.hasDerivWithinAt
  have hinj : InjOn (fun x => c + (a - c) * (b - c) * (x - c)⁻¹) (Ioi a) := by
    intro x hx y hy hxy
    have := inv_injective (mul_left_cancel₀ hk.ne' (add_left_cancel hxy))
    linarith
  have hSubstEq : EqOn (fun x => |(a - c) * (b - c) * (-1 / (x - c) ^ 2)| •
      (fun x => (√(4 * (x - a) * (x - b) * (x - c)))⁻¹) (c + (a - c) * (b - c) * (x - c)⁻¹))
      (fun x => (√(4 * (x - a) * (x - b) * (x - c)))⁻¹) (Ioi a) := by
    intro x hx
    have hx0 : 0 < x - c := by have : a < x := hx; linarith
    have h1 : 4 * (c + (a - c) * (b - c) * (x - c)⁻¹ - a) *
        (c + (a - c) * (b - c) * (x - c)⁻¹ - b) * (c + (a - c) * (b - c) * (x - c)⁻¹ - c) =
        ((a - c) * (b - c) / (x - c) ^ 2) ^ 2 * (4 * (x - a) * (x - b) * (x - c)) := by
      field_simp
      ring
    have h2 : |(a - c) * (b - c) * (-1 / (x - c) ^ 2)| = (a - c) * (b - c) / (x - c) ^ 2 := by
      rw [abs_mul, abs_of_pos hk, abs_div, abs_neg, abs_one, abs_of_pos (by positivity)]
      ring
    have h4 : 0 < (a - c) * (b - c) / (x - c) ^ 2 := by positivity
    simp only [smul_eq_mul]
    rw [h1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h4.le, h2, mul_inv,
      mul_inv_cancel_left₀ h4.ne']
  constructor
  · rw [← mobius_image_Ioi_eq_Ioo hcb hba,
      integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hderiv hinj]
    exact hi.congr_fun hSubstEq.symm measurableSet_Ioi
  · rw [← mobius_image_Ioi_eq_Ioo hcb hba,
      integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj]
    exact setIntegral_congr_fun measurableSet_Ioi hSubstEq

theorem real_lattice_period_integral : RealPeriodReduction := by
  intro hF hrec W L Ω hL hPeriod
  set g₂ : ℝ := W.c₄ / 12 with hgTwoDef
  set g₃ : ℝ := W.c₆ / 216 with hgThreeDef
  have hg₂ : L.g₂ = (g₂ : ℂ) := by rw [hL.1, WeierstrassCurve.map_c₄]; simp [hgTwoDef]
  have hg₃ : L.g₃ = (g₃ : ℂ) := by rw [hL.2, WeierstrassCurve.map_c₆]; simp [hgThreeDef]
  clear_value g₂ g₃
  have hconj : ∀ z ∈ L.lattice, starRingEnd ℂ z ∈ L.lattice := fun z hz => conj_mem_lattice_of_real_invariants hrec L
    (by rw [hg₂, Complex.conj_ofReal]) (by rw [hg₃, Complex.conj_ofReal]) hz
  have hPReal : ∀ t : ℝ, L.weierstrassP t = ((L.weierstrassP t).re : ℂ) := fun t =>
    (Complex.conj_eq_iff_re.mp (by simpa using (weierstrassP_conj L hconj t).symm)).symm
  have hDerivPReal : ∀ t : ℝ, L.derivWeierstrassP t = ((L.derivWeierstrassP t).re : ℂ) := fun t =>
    (Complex.conj_eq_iff_re.mp (by simpa using (derivWeierstrassP_conj L hconj t).symm)).symm
  have hTwoReMem : ∀ z ∈ L.lattice, ((2 * z.re : ℝ) : ℂ) ∈ L.lattice := fun z hz => by
    rw [← Complex.add_conj]; exact add_mem hz (hconj z hz)
  obtain ⟨r, hr0, hrMem⟩ : ∃ r : ℝ, r ≠ 0 ∧ (r : ℂ) ∈ L.lattice := by
    by_contra hno
    push Not at hno
    have h1 : L.ω₁.re = 0 := by
      by_contra h; exact hno _ (mul_ne_zero two_ne_zero h) (hTwoReMem _ L.ω₁_mem_lattice)
    have h2 : L.ω₂.re = 0 := by
      by_contra h; exact hno _ (mul_ne_zero two_ne_zero h) (hTwoReMem _ L.ω₂_mem_lattice)
    have hp := LinearIndependent.pair_iff.1 L.indep
    obtain ⟨ha, hb⟩ := hp L.ω₂.im (-L.ω₁.im) (by
      apply Complex.ext <;> simp [Complex.real_smul, h1, h2]
      ring)
    have hω : L.ω₁ = 0 := Complex.ext h1 (by simpa using hb)
    have := (hp 1 0 (by simp [hω])).1
    norm_num at this
  have hOmegaNeZero : Ω ≠ 0 := by
    rintro rfl; obtain ⟨n, hn⟩ := (hPeriod r).1 hrMem; exact hr0 (by simpa using hn)
  have hAbsOmegaPos : 0 < |Ω| := abs_pos.2 hOmegaNeZero
  have hAbsOmegaMem : ((|Ω| : ℝ) : ℂ) ∈ L.lattice := by
    refine (hPeriod _).2 ?_
    rcases abs_choice Ω with h | h
    · exact ⟨1, by rw [h]; simp⟩
    · exact ⟨-1, by rw [h]; simp⟩
  have hnot : ∀ t : ℝ, 0 < t → t < |Ω| → (t : ℂ) ∉ L.lattice := by
    intro t h0 h1 hmem
    obtain ⟨n, rfl⟩ := (hPeriod t).1 hmem
    rcases eq_or_ne n 0 with rfl | hn
    · simp at h0
    have hAbsNGe : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
    have : |(n : ℝ) * Ω| = |(n : ℝ)| * |Ω| := abs_mul _ _
    rw [abs_of_pos h0] at this
    nlinarith
  set a : ℝ := |Ω| / 2 with hA6
  have ha : 0 < a := by positivity
  have hAvoidLattice : ∀ t ∈ Ioc 0 a, (t : ℂ) ∉ L.lattice := fun t ht => hnot t ht.1 (by linarith [ht.2])
  set P : ℝ → ℝ := fun x => 4 * x ^ 3 - g₂ * x - g₃ with hPDef19
  set f : ℝ → ℝ := fun t => (L.weierstrassP t).re with heDef4
  set f' : ℝ → ℝ := fun t => (L.derivWeierstrassP t).re with hfDerivDef
  have hHasDerivP : ∀ z ∉ L.lattice, HasDerivAt L.weierstrassP (L.derivWeierstrassP z) z :=
    fun z hz => by simpa using (L.differentiableOn_weierstrassP.differentiableAt
      (L.isClosed_lattice.isOpen_compl.mem_nhds hz)).hasDerivAt
  have hf : ∀ t ∈ Ioc 0 a, HasDerivAt f (f' t) t := fun t ht =>
    (hHasDerivP _ (hAvoidLattice t ht)).real_of_complex
  have hPolyProp : ∀ t : ℝ, (t : ℂ) ∉ L.lattice → f' t ^ 2 = P (f t) := by
    intro t ht
    have h := L.derivWeierstrassP_sq _ ht
    rw [hPReal t, hDerivPReal t, hg₂, hg₃] at h; exact_mod_cast h
  have hsq : ∀ t ∈ Ioo 0 a, f' t ^ 2 = P (f t) := fun t ht =>
    hPolyProp t (hAvoidLattice t (Ioo_subset_Ioc_self ht))
  have hf' : ∀ t ∈ Ioo 0 a, f' t ≠ 0 := by
    intro t ht h0
    have hz : L.derivWeierstrassP t = 0 := by rw [hDerivPReal t]; simpa [hfDerivDef] using h0
    have h2 := two_mul_mem_lattice_of_deriv_p_eq_zero hF L (hAvoidLattice t (Ioo_subset_Ioc_self ht)) hz
    exact hnot (2 * t) (by linarith [ht.1]) (by linarith [ht.2]) (by push_cast; exact h2)
  have hContinuous9 : ContinuousOn f' (Ioo 0 a) := by
    have hc : ContinuousOn L.derivWeierstrassP L.latticeᶜ :=
      L.differentiableOn_derivWeierstrassP.continuousOn
    exact Complex.continuous_re.comp_continuousOn (hc.comp Complex.continuous_ofReal.continuousOn
      fun t ht => hAvoidLattice t (Ioo_subset_Ioc_self ht))
  have hlim : Tendsto f (𝓝[>] 0) atTop := by
    have hE : ∀ t : ℝ, t ≠ 0 → f t = (L.weierstrassPExcept 0 t).re + (t⁻¹) ^ 2 := by
      intro t ht
      have h := L.weierstrassPExcept_add ⟨0, zero_mem _⟩ (t : ℂ)
      simp only [sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        div_zero] at h
      simp only [heDef4, ← h]
      simp [inv_pow, ← Complex.ofReal_pow, ← Complex.ofReal_inv]
    have hc : Tendsto (fun t : ℝ => (L.weierstrassPExcept 0 t).re) (𝓝[>] 0) (𝓝 0) := by
      have h1 : ContinuousAt (L.weierstrassPExcept 0) ((0 : ℝ) : ℂ) := by
        simpa using (L.analyticAt_weierstrassPExcept 0).continuousAt
      have h2 := (Complex.continuous_re.continuousAt.comp
        (h1.comp Complex.continuous_ofReal.continuousAt)).tendsto
      simp only [Function.comp_def, Complex.ofReal_zero, weierstrassPExcept_zero,
        Complex.zero_re] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    have hi : Tendsto (fun t : ℝ => (t⁻¹) ^ 2) (𝓝[>] 0) atTop :=
      (tendsto_pow_atTop (by norm_num)).comp tendsto_inv_nhdsGT_zero
    refine (hc.add_atTop hi).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (hE t (ne_of_gt ht)).symm
  obtain ⟨hpos, hint, heq⟩ := improper_integral_of_inverse_ode ha hf hf' hContinuous9 hsq hlim
  set e : ℝ := f a with hRootDef
  have hTwoAMem : 2 * (a : ℂ) ∈ L.lattice := by
    convert hAbsOmegaMem using 1; simp only [hA6]; push_cast; ring
  have haNotMem : (a : ℂ) ∉ L.lattice := hAvoidLattice a ⟨ha, le_rfl⟩
  have hPe : P e = 0 := by
    have h := hPolyProp a haNotMem
    rw [show f' a = 0 by simp [hfDerivDef, derivWeierstrassP_half_period_eq_zero L hTwoAMem]] at h; linarith
  have hRelation := half_period_value_nondegenerate hF L haNotMem hTwoAMem
  rw [hPReal a, hg₂] at hRelation
  have hne1 : 12 * e ^ 2 - g₂ ≠ 0 := by
    intro h; apply hRelation.1; simp only [hRootDef, heDef4] at h ⊢; exact_mod_cast h
  have hne2 : g₂ - 3 * e ^ 2 ≠ 0 := by
    intro h; apply hRelation.2; simp only [hRootDef, heDef4] at h ⊢; exact_mod_cast h
  have hgThreeEq : g₃ = 4 * e ^ 3 - g₂ * e := by simp only [hPDef19] at hPe; linarith
  have hΔ : W.Δ = (g₂ - 3 * e ^ 2) * (12 * e ^ 2 - g₂) ^ 2 := by
    have hc := W.c_relation
    rw [show W.c₄ = 12 * g₂ by rw [hgTwoDef]; ring, show W.c₆ = 216 * g₃ by rw [hgThreeDef]; ring,
      hgThreeEq] at hc
    linear_combination (1 / 1728 : ℝ) * hc
  have htwo : ∀ x, importedTwoCubic W x = P (x + W.b₂ / 12) := by
    intro x
    simp only [importedTwoCubic, hPDef19, hgTwoDef, hgThreeDef, WeierstrassCurve.c₄, WeierstrassCurve.c₆]
    ring
  have hshift : realPeriod W = 2 * ∫ y in {y | 0 < P y}, (√(P y))⁻¹ := by
    rw [realPeriod]
    congr 1
    simp_rw [htwo]
    exact (measurePreserving_add_right volume (W.b₂ / 12)).setIntegral_preimage_emb
      (measurableEmbedding_addRight _) (fun y => (√(P y))⁻¹) {y | 0 < P y}
  rw [hshift]
  rcases lt_or_gt_of_ne hne2 with hneg | hRadicandPos
  · have hS : {y | 0 < P y} = Ioi e := by
      ext y
      have hQ : 0 < 4 * y ^ 2 + 4 * e * y + 4 * e ^ 2 - g₂ := by nlinarith [sq_nonneg (2 * y + e)]
      have hfac : P y = (y - e) * (4 * y ^ 2 + 4 * e * y + 4 * e ^ 2 - g₂) := by
        simp only [hPDef19]; rw [hgThreeEq]; ring
      simp only [mem_ofPred_eq, mem_Ioi, hfac]
      rw [mul_pos_iff_of_pos_right hQ, sub_pos]
    have hDiscNotPos : ¬ 0 < W.Δ := by
      rw [hΔ]; exact not_lt.2 (mul_nonpos_of_nonpos_of_nonneg hneg.le (sq_nonneg _))
    rw [hS, heq, hA6]; simp only [hDiscNotPos, ↓reduceIte]; ring
  · set s : ℝ := √(g₂ - 3 * e ^ 2) with hsDef
    have hs : 0 < s := Real.sqrt_pos.2 hRadicandPos
    have hsSq2 : s ^ 2 = g₂ - 3 * e ^ 2 := Real.sq_sqrt hRadicandPos.le
    set b : ℝ := -e / 2 + s / 2 with hbDef
    set c : ℝ := -e / 2 - s / 2 with hcDef14
    have hfac : ∀ y, P y = 4 * (y - e) * (y - b) * (y - c) := by
      intro y; simp only [hPDef19, hbDef, hcDef14]; rw [hgThreeEq]; linear_combination (y - e) * hsSq2
    have hcb : c < b := by simp only [hbDef, hcDef14]; linarith
    have hbe : b < e := by
      rcases lt_or_ge b e with h | h
      · exact h
      · exfalso
        rcases h.lt_or_eq with h' | h'
        · have := hpos b h'; rw [hfac] at this; simp at this
        · apply hne1
          have : 12 * e ^ 2 - g₂ = 4 * (e - b) * (e - c) := by
            simp only [hbDef, hcDef14]; linear_combination hsSq2
          rw [this, h']; ring
    have hS : {y | 0 < P y} = Ioo c b ∪ Ioi e := by
      ext y
      simp only [mem_ofPred_eq, mem_union, mem_Ioo, mem_Ioi, hfac]
      constructor
      · intro h
        by_contra hn
        push Not at hn
        rcases le_or_gt y c with h1 | h1
        · have := mul_nonneg (mul_nonneg (sub_nonneg.2 hn.2) (sub_nonneg.2 (h1.trans hcb.le)))
            (sub_nonneg.2 h1)
          nlinarith
        · have h2 := hn.1 h1
          have := mul_nonneg (mul_nonneg (sub_nonneg.2 hn.2) (sub_nonneg.2 h2))
            (sub_nonneg.2 h1.le)
          nlinarith
      · rintro (⟨h1, h2⟩ | h)
        · have := mul_pos (mul_pos (sub_pos.2 (h2.trans hbe)) (sub_pos.2 h2)) (sub_pos.2 h1)
          nlinarith
        · have := mul_pos (mul_pos (sub_pos.2 h) (sub_pos.2 (hbe.trans h)))
            (sub_pos.2 ((hcb.trans hbe).trans h))
          nlinarith
    have hSqrtEq : (fun y => (√(P y))⁻¹) = fun y => (√(4 * (y - e) * (y - b) * (y - c)))⁻¹ :=
      funext fun y => by rw [hfac]
    rw [hSqrtEq] at hint heq
    obtain ⟨hEqLeft, heq2⟩ := elliptic_integral_Ioo_eq_Ioi hcb hbe hint
    have hDeltaPos : 0 < W.Δ := by
      rw [hΔ]; exact mul_pos hRadicandPos (lt_of_le_of_ne (sq_nonneg _) (pow_ne_zero 2 hne1).symm)
    rw [hS, hSqrtEq, setIntegral_union _ measurableSet_Ioi hEqLeft hint, heq2, heq, hA6]
    · simp only [hDeltaPos, ↓reduceIte]; ring
    · exact Set.disjoint_left.2 fun y hy hy' => by
        simp only [mem_Ioo, mem_Ioi] at hy hy'; linarith [hy.2]

end ArithmeticResults
