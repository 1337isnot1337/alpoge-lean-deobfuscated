/- Reading edition
Shows q/Δ is periodic, holomorphic and tends to 1 at the cusp, so its q-expansion is an
integral series with constant term 1, giving 1/Δ an integral expansion.
-/

module
public import P.Consequences.S.ShiftedQExpansionsAndTorsionSeriesPart2
public import P.AdditionalResults.D.DiscriminantIntegralQCoefficients

@[expose] public section

namespace ArithmeticResults

open UpperHalfPlane Complex Real Filter Topology ModularForm
open scoped MatrixGroups Manifold

private noncomputable def qOverDiscriminant (τ : ℍ) : ℂ :=
  Function.Periodic.qParam 1 τ / discriminant τ

private lemma qOverDiscriminant_eq_inv_prod (τ : ℍ) : qOverDiscriminant τ = (∏' n, (1 - eta_q n τ) ^ 24)⁻¹ := by
  have hq : Function.Periodic.qParam 1 (τ : ℂ) ≠ 0 := Function.Periodic.qParam_ne_zero _
  rw [qOverDiscriminant, discriminant_eq_q_prod, div_mul_eq_div_div, div_self hq, one_div]

private lemma tendsto_qOverDiscriminant : Tendsto qOverDiscriminant atImInfty (𝓝 1) := by
  have h := tendsto_atImInfty_tprod_one_sub_eta_q_pow.inv₀ one_ne_zero
  rw [inv_one] at h
  exact h.congr fun τ ↦ (qOverDiscriminant_eq_inv_prod τ).symm

private lemma qOverDiscriminant_periodic (τ : ℍ) : qOverDiscriminant ((1 : ℝ) +ᵥ τ) = qOverDiscriminant τ := by
  have hΔ := SlashInvariantForm.vAdd_apply_of_mem_strictPeriods CuspForm.discriminant τ
    one_mem_strictPeriods_SL
  rw [CuspForm.coe_discriminant] at hΔ
  have hq : Function.Periodic.qParam 1 (((1 : ℝ) +ᵥ τ : ℍ) : ℂ) =
      Function.Periodic.qParam 1 (τ : ℂ) := by
    simp [Function.Periodic.qParam, mul_add, Complex.exp_add, UpperHalfPlane.coe_vadd]
  simp only [qOverDiscriminant, hq, hΔ]

private lemma mdiff_qOverDiscriminant : MDiff qOverDiscriminant := by
  have hq : MDiff (fun τ : ℍ ↦ Function.Periodic.qParam 1 (τ : ℂ)) := by
    rw [UpperHalfPlane.mdifferentiable_iff]
    exact (Function.Periodic.differentiable_qParam (h := 1)).differentiableOn.congr
      fun z hz ↦ by simp [ofComplex_apply_of_im_pos hz]
  exact hq.div (ModularFormClass.holo CuspForm.discriminant) discriminant_ne_zero

private lemma analyticAt_cusp_qOverDisc : AnalyticAt ℂ (cuspFunction 1 qOverDiscriminant) 0 :=
  UpperHalfPlane.analyticAt_cuspFunction_zero one_pos
    (UpperHalfPlane.periodic_comp_ofComplex qOverDiscriminant_periodic) mdiff_qOverDiscriminant
    (tendsto_qOverDiscriminant.isBigO_one ℝ)

private lemma hasSum_qExpansion_qOverDisc (τ : ℍ) :
    HasSum (fun m ↦ (qExpansion 1 qOverDiscriminant).coeff m * Function.Periodic.qParam 1 τ ^ m)
      (qOverDiscriminant τ) := by
  simpa using UpperHalfPlane.hasSum_qExpansion one_pos
    (UpperHalfPlane.periodic_comp_ofComplex qOverDiscriminant_periodic) mdiff_qOverDiscriminant
    (tendsto_qOverDiscriminant.isBigO_one ℝ) τ

private lemma analyticAt_cusp_discriminant : AnalyticAt ℂ (cuspFunction 1 discriminant) 0 :=
  ModularFormClass.analyticAt_cuspFunction_zero CuspForm.discriminant one_pos
    one_mem_strictPeriods_SL

private lemma qExpansion_mul_discriminant_eq_X :
    qExpansion 1 qOverDiscriminant * qExpansion 1 discriminant = PowerSeries.X := by
  rw [← UpperHalfPlane.qExpansion_mul analyticAt_cusp_qOverDisc
    analyticAt_cusp_discriminant]
  have han : AnalyticAt ℂ (cuspFunction 1 (qOverDiscriminant * discriminant)) 0 := by
    rw [UpperHalfPlane.cuspFunction_mul analyticAt_cusp_qOverDisc.continuousAt
      analyticAt_cusp_discriminant.continuousAt]
    exact analyticAt_cusp_qOverDisc.mul analyticAt_cusp_discriminant
  have hsum : ∀ τ : ℍ, HasSum (fun m ↦ (PowerSeries.X : PowerSeries ℂ).coeff m •
      Function.Periodic.qParam 1 τ ^ m) ((qOverDiscriminant * discriminant) τ) := by
    intro τ
    have hProdEqQParam : (qOverDiscriminant * discriminant) τ = Function.Periodic.qParam 1 τ := by
      simp only [Pi.mul_apply, qOverDiscriminant]
      field_simp [discriminant_ne_zero τ]
    rw [hProdEqQParam]
    convert hasSum_single (f := fun m ↦ (PowerSeries.X : PowerSeries ℂ).coeff m •
      Function.Periodic.qParam 1 τ ^ m) 1 fun m hm ↦ by simp [PowerSeries.coeff_X, hm] using 1
    simp
  have h1 := (UpperHalfPlane.hasFPowerSeriesOnBall_cuspFunction one_pos han hsum).hasFPowerSeriesAt
  have h2 : HasFPowerSeriesAt (cuspFunction 1 (qOverDiscriminant * discriminant))
      (.ofScalars ℂ fun m ↦ (qExpansion 1 (qOverDiscriminant * discriminant)).coeff m) 0 := by
    simpa [UpperHalfPlane.qExpansion_coeff, div_eq_mul_inv, mul_comm] using han.hasFPowerSeriesAt
  ext m
  simpa using congr_arg (FormalMultilinearSeries.coeff · m) (h2.eq_formalMultilinearSeries h1)

private lemma discriminant_coeff_zero_eq_zero : (qExpansion 1 discriminant).coeff 0 = 0 := by
  rw [UpperHalfPlane.qExpansion_coeff_zero one_pos analyticAt_cusp_discriminant
    (SlashInvariantFormClass.periodic_comp_ofComplex CuspForm.discriminant
      one_mem_strictPeriods_SL)]
  exact discriminant_isZeroAtImInfty.valueAtInfty_eq_zero

private lemma exists_integral_qSeries_qOverDisc : ∃ e : PowerSeries ℤ, PowerSeries.constantCoeff e = 1 ∧
    ∀ τ : ℍ, HasSum (fun m ↦ (e.coeff m : ℂ) * Function.Periodic.qParam 1 τ ^ m) (qOverDiscriminant τ) := by
  choose coeffSeq2 hzDist using discriminant_q_coeff_integral
  set D : PowerSeries ℤ := PowerSeries.mk fun n ↦ coeffSeq2 (n + 1) with hD
  have hCoeffOne : coeffSeq2 1 = 1 := by
    have h := discriminant_qExpansion_coeff_one
    rw [hzDist] at h
    exact_mod_cast h
  have hD0 : PowerSeries.constantCoeff D = ((1 : ℤˣ) : ℤ) := by simp [hD, hCoeffOne]
  set e : PowerSeries ℤ := PowerSeries.invOfUnit D 1 with he
  let φ := PowerSeries.map (Int.castRingHom ℂ)
  have hDiscrExpansion : qExpansion 1 discriminant = PowerSeries.X * φ D := by
    ext n
    rcases n with _ | n
    · simp [discriminant_coeff_zero_eq_zero]
    · simp [PowerSeries.coeff_succ_X_mul, φ, hD, hzDist]
  have hA : qExpansion 1 qOverDiscriminant = φ e := by
    have h1 := qExpansion_mul_discriminant_eq_X
    rw [hDiscrExpansion] at h1
    have hExpansionMulEqOne : qExpansion 1 qOverDiscriminant * φ D = 1 :=
      mul_left_cancel₀ PowerSeries.X_ne_zero (by linear_combination h1)
    have h2 : φ e * φ D = 1 := by
      rw [← map_mul, mul_comm, he, PowerSeries.mul_invOfUnit D 1 hD0, map_one]
    have hPhiDNeZero : φ D ≠ 0 := fun h ↦ by
      have := congrArg (fun p ↦ p.coeff 0) h
      simp [φ, hD, hCoeffOne] at this
    exact mul_right_cancel₀ hPhiDNeZero (hExpansionMulEqOne.trans h2.symm)
  refine ⟨e, by simp [he], fun τ ↦ ?_⟩
  simpa [hA, φ] using hasSum_qExpansion_qOverDisc τ

private lemma q_param_pow_eq_q_param_one (p : ℕ) (hp : 0 < p) (z : ℂ) :
    Function.Periodic.qParam p z ^ p = Function.Periodic.qParam 1 z := by
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  simp only [Function.Periodic.qParam, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  field_simp

theorem inv_discriminant_integral_qSeries (p : ℕ) (hp : 0 < p) :
    ∃ d : PowerSeries ℤ, PowerSeries.constantCoeff d = 1 ∧
      hasShiftedQExpansion p p (fun τ => (ModularForm.discriminant τ)⁻¹)
        (PowerSeries.map (Int.castRingHom ℂ) d) := by
  obtain ⟨e, he0, he⟩ := exists_integral_qSeries_qOverDisc
  refine ⟨PowerSeries.mk fun n ↦ if p ∣ n then e.coeff (n / p) else 0, by simpa using he0,
    fun τ ↦ ?_⟩
  have hT := q_param_pow_eq_q_param_one p hp τ
  have hinj : Function.Injective (fun m : ℕ ↦ p * m) := fun a b h ↦
    Nat.eq_of_mul_eq_mul_left hp h
  rw [← hinj.hasSum_iff]
  · convert he τ using 1
    · ext m
      simp [pow_mul, hT, Nat.mul_div_cancel_left _ hp]
    · rw [hT, qOverDiscriminant, div_eq_mul_inv]
  · intro n hn
    have hnd : ¬ p ∣ n := fun ⟨k, hk⟩ ↦ hn ⟨k, hk.symm⟩
    simp [hnd]

end ArithmeticResults
