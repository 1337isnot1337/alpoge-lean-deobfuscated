/- Reading edition
Builds the local parameters z = −x/y and w = −1/y from Weierstrass ℘ near the origin,
proves they are analytic and satisfy the curve equation, and so realises an analytic
formal-group point with a given logarithm.
-/

module
public import P.Consequences.F.FormalWeierstrassLogsAndFrobeniusCriteria

@[expose] public section

namespace ArithmeticResults

open Filter Topology PowerSeries

section Taylor

private def HasSeriesNearZero (f : ℂ → ℂ) (s : ℂ⟦X⟧) : Prop :=
  ∀ᶠ q in 𝓝 (0 : ℂ), HasSum (fun n : ℕ => coeff n s * q ^ n) (f q)

private lemma HasSeriesNearZero.hasFPowerSeriesAt2 {f : ℂ → ℂ} {s : ℂ⟦X⟧} (h : HasSeriesNearZero f s) :
    HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℂ fun n => coeff n s) 0 := by
  rw [hasFPowerSeriesAt_iff]
  filter_upwards [h] with q hq
  simpa [smul_eq_mul, mul_comm] using hq

private lemma HasSeriesNearZero.analyticAt2 {f : ℂ → ℂ} {s : ℂ⟦X⟧} (h : HasSeriesNearZero f s) : AnalyticAt ℂ f 0 :=
  h.hasFPowerSeriesAt2.analyticAt

private lemma HasSeriesNearZero.unique2 {f : ℂ → ℂ} {s s' : ℂ⟦X⟧} (h : HasSeriesNearZero f s) (h' : HasSeriesNearZero f s') :
    s = s' := by
  have e := h.hasFPowerSeriesAt2.eq_formalMultilinearSeries h'.hasFPowerSeriesAt2
  ext n
  simpa using congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ => p.coeff n) e

private lemma HasSeriesNearZero.congr {f g : ℂ → ℂ} {s : ℂ⟦X⟧} (h : HasSeriesNearZero f s) (e : f =ᶠ[𝓝 0] g) :
    HasSeriesNearZero g s := by
  filter_upwards [h, e] with q hq hfg
  rwa [← hfg]

private lemma HasSeriesNearZero.eventually_summable_norm {f : ℂ → ℂ} {s : ℂ⟦X⟧} (h : HasSeriesNearZero f s) :
    ∀ᶠ q in 𝓝 (0 : ℂ), Summable fun n : ℕ => ‖coeff n s * q ^ n‖ := by
  obtain ⟨r, hr⟩ := h.hasFPowerSeriesAt2
  filter_upwards [Metric.eball_mem_nhds (0 : ℂ) hr.r_pos] with q hq
  have := (FormalMultilinearSeries.ofScalars ℂ fun n => coeff n s).summable_norm_apply
    (x := q) (lt_of_lt_of_le hq hr.r_le)
  simpa [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm] using this

private lemma hasSeriesNearZero_const (c : ℂ) : HasSeriesNearZero (fun _ => c) (C c) := by
  refine Eventually.of_forall fun q => ?_
  have := hasSum_single (f := fun n : ℕ => coeff n (C c) * q ^ n) 0
    (fun n hn => by simp [coeff_C, hn])
  simpa using this

private lemma HasSeriesNearZero.add {f g : ℂ → ℂ} {s t : ℂ⟦X⟧} (hf : HasSeriesNearZero f s) (hg : HasSeriesNearZero g t) :
    HasSeriesNearZero (f + g) (s + t) := by
  filter_upwards [hf, hg] with q h1 h2
  simpa [add_mul] using h1.add h2

private lemma HasSeriesNearZero.sub2 {f g : ℂ → ℂ} {s t : ℂ⟦X⟧} (hf : HasSeriesNearZero f s) (hg : HasSeriesNearZero g t) :
    HasSeriesNearZero (f - g) (s - t) := by
  filter_upwards [hf, hg] with q h1 h2
  simpa [sub_mul] using h1.sub h2

private lemma HasSeriesNearZero.mul {f g : ℂ → ℂ} {s t : ℂ⟦X⟧} (hf : HasSeriesNearZero f s) (hg : HasSeriesNearZero g t) :
    HasSeriesNearZero (f * g) (s * t) := by
  filter_upwards [hf, hg, hf.eventually_summable_norm, hg.eventually_summable_norm] with q h1 h2 n1 hFirstBound4
  have e : (fun n : ℕ => coeff n (s * t) * q ^ n) = fun n =>
      ∑ kl ∈ (Finset.HasAntidiagonal.antidiagonal n : Finset (ℕ × ℕ)),
        coeff kl.1 s * q ^ kl.1 * (coeff kl.2 t * q ^ kl.2) := by
    funext n
    rw [coeff_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun kl hCeil => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hCeil
    rw [← hCeil, pow_add]
    ring
  rw [e, Pi.mul_apply, ← h1.tsum_eq, ← h2.tsum_eq,
    tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm n1 hFirstBound4]
  exact (summable_norm_sum_mul_antidiagonal_of_summable_norm n1 hFirstBound4).of_norm.hasSum

private lemma HasSeriesNearZero.pow {f : ℂ → ℂ} {s : ℂ⟦X⟧} (h : HasSeriesNearZero f s) (n : ℕ) :
    HasSeriesNearZero (f ^ n) (s ^ n) := by
  induction n with
  | zero => simpa [Pi.one_def] using hasSeriesNearZero_const 1
  | succ n ih => simpa [pow_succ] using ih.mul h

private noncomputable def taylorSeries (f : ℂ → ℂ) : ℂ⟦X⟧ :=
  mk fun n => iteratedDeriv n f 0 / n.factorial

private lemma hasSeriesNearZero_taylorSeries {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    HasSeriesNearZero f (taylorSeries f) := by
  obtain ⟨r, hr, hfr⟩ := hf.exists_ball_analyticOnNhd
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr] with q hq
  have := Complex.hasSum_taylorSeries_on_ball hfr.differentiableOn hq
  convert this using 1
  funext n
  simp only [taylorSeries, coeff_mk, sub_zero, smul_eq_mul]
  ring

private lemma constantCoeff_taylorSeries (f : ℂ → ℂ) : constantCoeff (taylorSeries f) = f 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  simp [taylorSeries]

private lemma HasSeriesNearZero.derivative2 {f : ℂ → ℂ} {s : ℂ⟦X⟧} (h : HasSeriesNearZero f s) :
    HasSeriesNearZero (deriv f) (PowerSeries.derivative s) := by
  have hf := h.analyticAt2
  have hs : s = taylorSeries f := h.unique2 (hasSeriesNearZero_taylorSeries hf)
  suffices e : PowerSeries.derivative s = taylorSeries (deriv f) by
    rw [e]; exact hasSeriesNearZero_taylorSeries hf.deriv
  ext n
  rw [hs, coeff_derivative]
  simp only [taylorSeries, coeff_mk, Nat.factorial_succ, iteratedDeriv_succ']
  push_cast
  field_simp

end Taylor

section AuxiliaryLemmas6

variable (W : WeierstrassCurve ℂ) (L : PeriodPair)

private noncomputable def shiftedWeierstrassX (z : ℂ) : ℂ := L.weierstrassP z - W.b₂ / 12

private noncomputable def weierstrassY (z : ℂ) : ℂ :=
  (L.derivWeierstrassP z - W.a₁ * shiftedWeierstrassX W L z - W.a₃) / 2

private noncomputable def scaledX (z : ℂ) : ℂ :=
  1 + z ^ 2 * L.weierstrassPExcept 0 z - z ^ 2 * W.b₂ / 12

private noncomputable def scaledY (z : ℂ) : ℂ :=
  (-2 + z ^ 3 * L.derivWeierstrassPExcept 0 z - W.a₁ * z * scaledX W L z - W.a₃ * z ^ 3) / 2

private noncomputable def paramZ (z : ℂ) : ℂ := -(z * scaledX W L z) / scaledY W L z

private noncomputable def paramW (z : ℂ) : ℂ := -z ^ 3 / scaledY W L z

private lemma weierstrassPExcept_zero_eq (z : ℂ) :
    L.weierstrassPExcept 0 z = L.weierstrassP z - 1 / z ^ 2 := by
  have := L.weierstrassPExcept_def (0 : L.lattice) z
  simp only [ZeroMemClass.coe_zero, sub_zero] at this
  rw [this]
  simp [sub_eq_add_neg]

private lemma derivWeierstrassPExcept_zero_eq (z : ℂ) :
    L.derivWeierstrassPExcept 0 z = L.derivWeierstrassP z + 2 / z ^ 3 := by
  have := L.derivWeierstrassPExcept_def (0 : L.lattice) z
  simpa using this

private lemma scaledX_eq_of_ne_zero {z : ℂ} (hz : z ≠ 0) : scaledX W L z = z ^ 2 * shiftedWeierstrassX W L z := by
  rw [scaledX, weierstrassPExcept_zero_eq, shiftedWeierstrassX]
  field_simp
  ring

private lemma scaledY_eq_of_ne_zero {z : ℂ} (hz : z ≠ 0) : scaledY W L z = z ^ 3 * weierstrassY W L z := by
  rw [scaledY, scaledX_eq_of_ne_zero W L hz, derivWeierstrassPExcept_zero_eq, weierstrassY]
  field_simp
  ring

private lemma scaledX_zero : scaledX W L 0 = 1 := by simp [scaledX]

private lemma scaledY_zero : scaledY W L 0 = -1 := by
  simp [scaledY, scaledX_zero]

private lemma analyticAt_scaledX : AnalyticAt ℂ (scaledX W L) 0 := by
  have h := L.analyticAt_weierstrassPExcept 0
  unfold scaledX
  fun_prop

private lemma analyticAt_scaledY : AnalyticAt ℂ (scaledY W L) 0 := by
  have h := L.analyticAt_derivWeierstrassPExcept 0
  have h' := analyticAt_scaledX W L
  unfold scaledY
  fun_prop

private lemma analyticAt_paramZ : AnalyticAt ℂ (paramZ W L) 0 :=
  (analyticAt_id.mul (analyticAt_scaledX W L)).neg.div (analyticAt_scaledY W L)
    (by rw [scaledY_zero]; norm_num)

private lemma analyticAt_paramW : AnalyticAt ℂ (paramW W L) 0 :=
  (analyticAt_id.pow 3).neg.div (analyticAt_scaledY W L) (by rw [scaledY_zero]; norm_num)

private lemma paramZ_zero : paramZ W L 0 = 0 := by simp [paramZ]

private lemma paramW_zero : paramW W L 0 = 0 := by simp [paramW]

private lemma paramZ_eq_of_ne_zero {z : ℂ} (hz : z ≠ 0) : paramZ W L z = -shiftedWeierstrassX W L z / weierstrassY W L z := by
  rw [paramZ, scaledX_eq_of_ne_zero W L hz, scaledY_eq_of_ne_zero W L hz]
  calc -(z * (z ^ 2 * shiftedWeierstrassX W L z)) / (z ^ 3 * weierstrassY W L z)
      = z ^ 3 * -shiftedWeierstrassX W L z / (z ^ 3 * weierstrassY W L z) := by ring
    _ = -shiftedWeierstrassX W L z / weierstrassY W L z := mul_div_mul_left _ _ (pow_ne_zero 3 hz)

private lemma paramW_eq_of_ne_zero {z : ℂ} (hz : z ≠ 0) : paramW W L z = -1 / weierstrassY W L z := by
  rw [paramW, scaledY_eq_of_ne_zero W L hz]
  calc -z ^ 3 / (z ^ 3 * weierstrassY W L z) = z ^ 3 * -1 / (z ^ 3 * weierstrassY W L z) := by ring
    _ = -1 / weierstrassY W L z := mul_div_mul_left _ _ (pow_ne_zero 3 hz)

private lemma weierstrass_equation_off_lattice (hW : IsCompatiblePeriodPair W L) {z : ℂ} (hz : z ∉ L.lattice) :
    weierstrassY W L z ^ 2 + W.a₁ * shiftedWeierstrassX W L z * weierstrassY W L z + W.a₃ * weierstrassY W L z =
      shiftedWeierstrassX W L z ^ 3 + W.a₂ * shiftedWeierstrassX W L z ^ 2 + W.a₄ * shiftedWeierstrassX W L z + W.a₆ := by
  have h := L.derivWeierstrassP_sq z hz
  rw [hW.1, hW.2] at h
  simp only [weierstrassY, shiftedWeierstrassX, WeierstrassCurve.b₂, WeierstrassCurve.c₄, WeierstrassCurve.c₆,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆] at h ⊢
  linear_combination (1 / 4 : ℂ) * h

end AuxiliaryLemmas6

section Derivative

variable (W : WeierstrassCurve ℂ) (L : PeriodPair)

private lemma hasDerivAt_weierstrassP {z : ℂ} (hz : z ∉ L.lattice) :
    HasDerivAt L.weierstrassP (L.derivWeierstrassP z) z := by
  have := (L.differentiableOn_weierstrassP.differentiableAt
    (L.isClosed_lattice.isOpen_compl.mem_nhds hz)).hasDerivAt
  rwa [L.deriv_weierstrassP] at this

private lemma hasDerivAt_derivWeierstrassP {z : ℂ} (hz : z ∉ L.lattice) :
    HasDerivAt L.derivWeierstrassP (deriv L.derivWeierstrassP z) z :=
  (L.differentiableOn_derivWeierstrassP.differentiableAt
    (L.isClosed_lattice.isOpen_compl.mem_nhds hz)).hasDerivAt

private lemma deriv_derivWeierstrassP_eq2 {z : ℂ} (hz : z ∉ L.lattice)
    (hD : L.derivWeierstrassP z ≠ 0) :
    deriv L.derivWeierstrassP z = 6 * L.weierstrassP z ^ 2 - L.g₂ / 2 := by
  have hZeroTerm : (fun u => L.derivWeierstrassP u ^ 2 -
      (4 * L.weierstrassP u ^ 3 - L.g₂ * L.weierstrassP u - L.g₃)) =ᶠ[𝓝 z] fun _ => 0 := by
    filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hz] with u hu
    rw [L.derivWeierstrassP_sq u hu]
    ring
  have hP := hasDerivAt_weierstrassP L hz
  have h1 := ((hasDerivAt_derivWeierstrassP L hz).pow 2).sub
    ((((hP.pow 3).const_mul 4).sub (hP.const_mul L.g₂)).sub_const L.g₃)
  have h2 := (hasDerivAt_const z (0 : ℂ)).congr_of_eventuallyEq hZeroTerm
  have h3 := h1.unique h2
  norm_num at h3
  have h4 : L.derivWeierstrassP z *
      (2 * deriv L.derivWeierstrassP z - 12 * L.weierstrassP z ^ 2 + L.g₂) = 0 := by
    linear_combination h3
  rcases mul_eq_zero.mp h4 with h | h
  · exact absurd h hD
  · linear_combination h / 2

private lemma deriv_paramZ_algebraic_identity (X Y D Q : ℂ) (hY : Y ≠ 0) (hDegreeAux2 : Y = (D - W.a₁ * X - W.a₃) / 2)
    (hQ : Q = 6 * (X + W.b₂ / 12) ^ 2 - W.c₄ / 24)
    (hc : Y ^ 2 + W.a₁ * X * Y + W.a₃ * Y = X ^ 3 + W.a₂ * X ^ 2 + W.a₄ * X + W.a₆) :
    (-D * Y - -X * ((Q - W.a₁ * D) / 2)) / Y ^ 2 =
      1 - W.a₁ * (-X / Y) - W.a₂ * (-X / Y) ^ 2 - 2 * W.a₃ * (-1 / Y) -
        2 * W.a₄ * (-X / Y) * (-1 / Y) - 3 * W.a₆ * (-1 / Y) ^ 2 := by
  have hD : D = 2 * Y + W.a₁ * X + W.a₃ := by linear_combination -2 * hDegreeAux2
  subst hD hQ
  have key : (-(2 * Y + W.a₁ * X + W.a₃) * Y - -X * ((6 * (X + W.b₂ / 12) ^ 2 - W.c₄ / 24 -
      W.a₁ * (2 * Y + W.a₁ * X + W.a₃)) / 2)) / Y ^ 2 -
      (1 - W.a₁ * (-X / Y) - W.a₂ * (-X / Y) ^ 2 - 2 * W.a₃ * (-1 / Y) -
        2 * W.a₄ * (-X / Y) * (-1 / Y) - 3 * W.a₆ * (-1 / Y) ^ 2) =
      -3 * (Y ^ 2 + W.a₁ * X * Y + W.a₃ * Y - (X ^ 3 + W.a₂ * X ^ 2 + W.a₄ * X + W.a₆)) /
        Y ^ 2 := by
    simp only [WeierstrassCurve.b₂, WeierstrassCurve.c₄, WeierstrassCurve.b₄]
    field_simp
    ring
  rw [← sub_eq_zero, key, hc, sub_self, mul_zero, zero_div]

private lemma paramW_equation_algebraic (X Y : ℂ) (hY : Y ≠ 0)
    (hc : Y ^ 2 + W.a₁ * X * Y + W.a₃ * Y = X ^ 3 + W.a₂ * X ^ 2 + W.a₄ * X + W.a₆) :
    -1 / Y = (-X / Y) ^ 3 + W.a₁ * (-X / Y) * (-1 / Y) + W.a₂ * (-X / Y) ^ 2 * (-1 / Y) +
      W.a₃ * (-1 / Y) ^ 2 + W.a₄ * (-X / Y) * (-1 / Y) ^ 2 + W.a₆ * (-1 / Y) ^ 3 := by
  have key : -1 / Y - ((-X / Y) ^ 3 + W.a₁ * (-X / Y) * (-1 / Y) +
      W.a₂ * (-X / Y) ^ 2 * (-1 / Y) + W.a₃ * (-1 / Y) ^ 2 + W.a₄ * (-X / Y) * (-1 / Y) ^ 2 +
      W.a₆ * (-1 / Y) ^ 3) =
      -(Y ^ 2 + W.a₁ * X * Y + W.a₃ * Y - (X ^ 3 + W.a₂ * X ^ 2 + W.a₄ * X + W.a₆)) / Y ^ 3 := by
    field_simp
    ring
  rw [← sub_eq_zero, key, hc, sub_self, neg_zero, zero_div]

private lemma eventually_nonvanishing_near_zero : ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ ((L.lattice : Set ℂ) \ {0})ᶜ ∧
    scaledY W L z ≠ 0 ∧ z ^ 3 * L.derivWeierstrassPExcept 0 z - 2 ≠ 0 := by
  refine Filter.Eventually.and (show ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ ((L.lattice : Set ℂ) \ {0})ᶜ from
    L.isOpen_compl_lattice_sdiff.mem_nhds (by simp))
    (((analyticAt_scaledY W L).continuousAt.eventually_ne (by rw [scaledY_zero]; norm_num)).and ?_)
  have h := L.analyticAt_derivWeierstrassPExcept 0
  have hc : ContinuousAt (fun z : ℂ => z ^ 3 * L.derivWeierstrassPExcept 0 z - 2) 0 := by
    fun_prop
  exact hc.eventually_ne (by norm_num)

private lemma regular_point_of_ne_zero {z : ℂ} (hz : z ≠ 0) (hg : z ∈ ((L.lattice : Set ℂ) \ {0})ᶜ ∧
    scaledY W L z ≠ 0 ∧ z ^ 3 * L.derivWeierstrassPExcept 0 z - 2 ≠ 0) :
    z ∉ L.lattice ∧ weierstrassY W L z ≠ 0 ∧ L.derivWeierstrassP z ≠ 0 := by
  obtain ⟨h1, h2, h3⟩ := hg
  refine ⟨fun h => h1 ⟨h, hz⟩, fun h => h2 ?_, fun h => h3 ?_⟩
  · rw [scaledY_eq_of_ne_zero W L hz, h, mul_zero]
  · rw [derivWeierstrassPExcept_zero_eq, h]
    field_simp
    ring

private lemma eventually_curve_equation (hW : IsCompatiblePeriodPair W L) : ∀ᶠ z in 𝓝 (0 : ℂ),
    paramW W L z = paramZ W L z ^ 3 + W.a₁ * paramZ W L z * paramW W L z +
      W.a₂ * paramZ W L z ^ 2 * paramW W L z + W.a₃ * paramW W L z ^ 2 +
      W.a₄ * paramZ W L z * paramW W L z ^ 2 + W.a₆ * paramW W L z ^ 3 := by
  filter_upwards [eventually_nonvanishing_near_zero W L] with z hg
  rcases eq_or_ne z 0 with rfl | hz
  · simp [paramZ_zero, paramW_zero]
  obtain ⟨hLevel, hy, -⟩ := regular_point_of_ne_zero W L hz hg
  rw [paramZ_eq_of_ne_zero W L hz, paramW_eq_of_ne_zero W L hz]
  exact paramW_equation_algebraic W _ _ hy (weierstrass_equation_off_lattice W L hW hLevel)

private lemma hasDerivAt_paramZ_zero : HasDerivAt (paramZ W L) 1 0 := by
  have hX := (analyticAt_scaledX W L).differentiableAt.hasDerivAt
  have hY := (analyticAt_scaledY W L).differentiableAt.hasDerivAt
  have h := ((hasDerivAt_id' (0 : ℂ)).mul hX).neg.div hY (by rw [scaledY_zero]; norm_num)
  have e : paramZ W L = fun z => -(z * scaledX W L z) / scaledY W L z := rfl
  rw [e]
  convert h using 1
  simp [scaledX_zero, scaledY_zero]

private lemma eventually_hasDerivAt_paramZ (hW : IsCompatiblePeriodPair W L) : ∀ᶠ z in 𝓝 (0 : ℂ),
    HasDerivAt (paramZ W L) (1 - W.a₁ * paramZ W L z - W.a₂ * paramZ W L z ^ 2 -
      2 * W.a₃ * paramW W L z - 2 * W.a₄ * paramZ W L z * paramW W L z -
      3 * W.a₆ * paramW W L z ^ 2) z := by
  filter_upwards [eventually_nonvanishing_near_zero W L] with z hg
  rcases eq_or_ne z 0 with rfl | hz
  · simpa [paramZ_zero, paramW_zero] using hasDerivAt_paramZ_zero W L
  obtain ⟨hLevel, hy, hD⟩ := regular_point_of_ne_zero W L hz hg
  have hP := hasDerivAt_weierstrassP L hLevel
  have hX : HasDerivAt (shiftedWeierstrassX W L) (L.derivWeierstrassP z) z := hP.sub_const _
  have hY : HasDerivAt (weierstrassY W L)
      ((deriv L.derivWeierstrassP z - W.a₁ * L.derivWeierstrassP z) / 2) z :=
    (((hasDerivAt_derivWeierstrassP L hLevel).sub (hX.const_mul W.a₁)).sub_const W.a₃).div_const 2
  have hq := hX.neg.div hY hy
  simp only [Pi.neg_apply] at hq
  have heq : (fun u => -shiftedWeierstrassX W L u / weierstrassY W L u) =ᶠ[𝓝 z] paramZ W L := by
    filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hLevel] with u hu
    have hu0 : u ≠ 0 := fun h => hu (h ▸ L.lattice.zero_mem)
    rw [paramZ_eq_of_ne_zero W L hu0]
  rw [paramZ_eq_of_ne_zero W L hz, paramW_eq_of_ne_zero W L hz]
  refine (hq.congr_of_eventuallyEq heq.symm).congr_deriv ?_
  refine deriv_paramZ_algebraic_identity W _ _ _ _ hy rfl ?_ (weierstrass_equation_off_lattice W L hW hLevel)
  rw [deriv_derivWeierstrassP_eq2 L hLevel hD, hW.1, shiftedWeierstrassX]
  ring

private lemma eventually_paramW_eq_inverse : ∀ᶠ z in 𝓝 (0 : ℂ), paramW W L z = uniformizedNegInverseY W L z := by
  filter_upwards [eventually_nonvanishing_near_zero W L] with z hg
  rcases eq_or_ne z 0 with rfl | hz
  · simp [paramW_zero, uniformizedNegInverseY, L.lattice.zero_mem]
  obtain ⟨hLevel, -, -⟩ := regular_point_of_ne_zero W L hz hg
  simp only [uniformizedNegInverseY, hLevel, ↓reduceIte]
  rw [paramW_eq_of_ne_zero W L hz, weierstrassY, shiftedWeierstrassX, div_div_eq_mul_div]
  ring

end Derivative

theorem exists_formal_point_of_analytic_log : AnalyticFormalPointRealization := by
  intro W L hW φ g hPhiNonneg hg
  have sg : HasSeriesNearZero g φ := hg
  have hgAnalytic : AnalyticAt ℂ g 0 := sg.analyticAt2
  have hg0 : g 0 = 0 := by
    have hs := hasSum_single (f := fun n : ℕ => coeff n φ * (0 : ℂ) ^ n) 0
      (fun n hn => by simp [hn])
    rw [hg.self_of_nhds.unique hs]
    simpa [coeff_zero_eq_constantCoeff_apply] using hPhiNonneg
  have hgt : Tendsto g (𝓝 0) (𝓝 0) := by
    simpa [hg0] using hgAnalytic.continuousAt.tendsto
  set t := paramZ W L ∘ g
  set w := paramW W L ∘ g
  have htAnalytic : AnalyticAt ℂ t 0 :=
    (show AnalyticAt ℂ (paramZ W L) (g 0) by rw [hg0]; exact analyticAt_paramZ W L).comp hgAnalytic
  have hwAnalytic : AnalyticAt ℂ w 0 :=
    (show AnalyticAt ℂ (paramW W L) (g 0) by rw [hg0]; exact analyticAt_paramW W L).comp hgAnalytic
  have st := hasSeriesNearZero_taylorSeries htAnalytic
  have swapLabel := hasSeriesNearZero_taylorSeries hwAnalytic
  set htu2 := taylorSeries t
  set ws := taylorSeries w
  refine ⟨(htu2, ws), ?_, ?_, ?_⟩
  · unfold IsFormalWeierstrassPoint
    refine ⟨?_, ?_, ?_⟩
    · simp [htu2, constantCoeff_taylorSeries, t, hg0, paramZ_zero]
    · simp [ws, constantCoeff_taylorSeries, w, hg0, paramW_zero]
    · have coordElem2 := (((((st.pow 3).add (((hasSeriesNearZero_const W.a₁).mul st).mul swapLabel)).add
        (((hasSeriesNearZero_const W.a₂).mul (st.pow 2)).mul swapLabel)).add ((hasSeriesNearZero_const W.a₃).mul (swapLabel.pow 2))).add
        (((hasSeriesNearZero_const W.a₄).mul st).mul (swapLabel.pow 2))).add ((hasSeriesNearZero_const W.a₆).mul (swapLabel.pow 3))
      refine swapLabel.unique2 (coordElem2.congr ?_)
      filter_upwards [hgt.eventually (eventually_curve_equation W L hW)] with q hq
      simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply, t, w, Function.comp_apply]
      exact hq.symm
  · unfold IsFormalPointLog
    refine ⟨hPhiNonneg, ?_⟩
    have sU := (((((hasSeriesNearZero_const 1).sub2 ((hasSeriesNearZero_const W.a₁).mul st)).sub2
      ((hasSeriesNearZero_const W.a₂).mul (st.pow 2))).sub2
      (((hasSeriesNearZero_const 2).mul (hasSeriesNearZero_const W.a₃)).mul swapLabel)).sub2
      ((((hasSeriesNearZero_const 2).mul (hasSeriesNearZero_const W.a₄)).mul st).mul swapLabel)).sub2
      (((hasSeriesNearZero_const 3).mul (hasSeriesNearZero_const W.a₆)).mul (swapLabel.pow 2))
    have e := (st.derivative2).unique2 ((sg.derivative2.mul sU).congr ?_)
    · rw [e, show (C (2 : ℂ) : ℂ⟦X⟧) = 2 from map_ofNat C 2,
        show (C (3 : ℂ) : ℂ⟦X⟧) = 3 from map_ofNat C 3, map_one]
      rfl
    filter_upwards [hgt.eventually (eventually_hasDerivAt_paramZ W L hW),
      hgAnalytic.eventually_analyticAt] with q hT hgq
    simp only [Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, t, w, Function.comp_apply]
    rw [(hT.comp q hgq.differentiableAt.hasDerivAt).deriv]
    ring
  · exact swapLabel.congr (hgt.eventually (eventually_paramW_eq_inverse W L))

end ArithmeticResults
