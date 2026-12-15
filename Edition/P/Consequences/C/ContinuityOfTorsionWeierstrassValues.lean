/- Reading edition
Bounds differences of reciprocal squares by an inverse cubic estimate to prove continuity
of Weierstrass ℘ at varying torsion arguments away from the lattice.
-/

module
public import P.Consequences.A.AdaptedLiftAnalyticReductions

@[expose] public section

namespace ArithmeticResults

open PeriodPair Filter Topology

private noncomputable def torsionWpSummand (b₀ b₁ : ℤ) (p : ℕ) (x : Fin 2 → ℤ) (τ : ℂ) : ℂ :=
  1 / ((b₀ * τ + b₁) / p - (x 0 * τ + x 1)) ^ 2 - 1 / (x 0 * τ + x 1) ^ 2

private lemma one_le_norm_of_int_pair_ne_zero {x : Fin 2 → ℤ} (hx : x ≠ 0) : 1 ≤ ‖x‖ := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  refine le_trans ?_ (norm_le_pi_norm x i)
  rw [Int.norm_eq_abs]
  exact_mod_cast Int.one_le_abs hi

private lemma mul_norm_le_norm_sub_smul_add (b x : Fin 2 → ℤ) (p : ℕ) :
    (p : ℝ) * ‖x‖ ≤ ‖b - (p : ℤ) • x‖ + ‖b‖ := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp only [CharP.cast_eq_zero, zero_mul]
    positivity
  · have hp' : (0 : ℝ) < p := by exact_mod_cast hp
    rw [← le_div_iff₀' hp']
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
    rw [le_div_iff₀' hp']
    have h1 := norm_le_pi_norm (b - (p : ℤ) • x) i
    have h2 := norm_le_pi_norm b i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Int.norm_eq_abs] at h1 h2 ⊢
    push_cast at h1
    have h3 := abs_add_le (b i : ℝ) (-((b i : ℝ) - p * x i))
    rw [abs_neg, ← sub_eq_add_neg, sub_sub_cancel, abs_mul, Nat.abs_cast] at h3
    linarith

private lemma norm_inv_sq_sub_le_inv_cube {w l : ℂ} {W c₁ c₂ X : ℝ} (hX : 1 ≤ X) (hc₁ : 0 < c₁)
    (hc₂ : 0 < c₂) (hw : ‖w‖ ≤ W) (h₁ : c₁ * X ≤ ‖w - l‖) (h₂ : c₂ * X ≤ ‖l‖) :
    ‖1 / (w - l) ^ 2 - 1 / l ^ 2‖ ≤
      (2 * W / (c₁ ^ 2 * c₂) + W ^ 2 / (c₁ ^ 2 * c₂ ^ 2)) * (X ^ 3)⁻¹ := by
  have hXPos : 0 < X := by linarith
  have ha : 0 < ‖w - l‖ := lt_of_lt_of_le (by positivity) h₁
  have hb : 0 < ‖l‖ := lt_of_lt_of_le (by positivity) h₂
  have hwl : w - l ≠ 0 := norm_pos_iff.mp ha
  have hl : l ≠ 0 := norm_pos_iff.mp hb
  have hW : 0 ≤ W := (norm_nonneg w).trans hw
  have key : 1 / (w - l) ^ 2 - 1 / l ^ 2 = w * (2 * l - w) / ((w - l) ^ 2 * l ^ 2) := by
    field_simp
    ring
  have hNormBound : ‖2 * l - w‖ ≤ 2 * ‖l‖ + W := by
    calc ‖2 * l - w‖ ≤ ‖2 * l‖ + ‖w‖ := norm_sub_le _ _
      _ ≤ 2 * ‖l‖ + W := by rw [norm_mul, Complex.norm_ofNat]; linarith
  rw [key, norm_div, norm_mul, norm_mul, norm_pow, norm_pow]
  have ha' : ‖w - l‖ ≠ 0 := ha.ne'
  have hb' : ‖l‖ ≠ 0 := hb.ne'
  calc ‖w‖ * ‖2 * l - w‖ / (‖w - l‖ ^ 2 * ‖l‖ ^ 2)
      ≤ W * (2 * ‖l‖ + W) / (‖w - l‖ ^ 2 * ‖l‖ ^ 2) := by gcongr
    _ = 2 * W / (‖w - l‖ ^ 2 * ‖l‖) + W ^ 2 / (‖w - l‖ ^ 2 * ‖l‖ ^ 2) := by
      field_simp
    _ ≤ 2 * W / ((c₁ * X) ^ 2 * (c₂ * X)) + W ^ 2 / ((c₁ * X) ^ 2 * (c₂ * X) ^ 2) := by
      gcongr
    _ ≤ _ := by
      have e1 : 2 * W / ((c₁ * X) ^ 2 * (c₂ * X)) = 2 * W / (c₁ ^ 2 * c₂) * (X ^ 3)⁻¹ := by
        field_simp
      have e2 : W ^ 2 / ((c₁ * X) ^ 2 * (c₂ * X) ^ 2) ≤ W ^ 2 / (c₁ ^ 2 * c₂ ^ 2) * (X ^ 3)⁻¹ := by
        calc W ^ 2 / ((c₁ * X) ^ 2 * (c₂ * X) ^ 2) = W ^ 2 / (c₁ ^ 2 * c₂ ^ 2) * (X ^ 4)⁻¹ := by
              field_simp
          _ ≤ W ^ 2 / (c₁ ^ 2 * c₂ ^ 2) * (X ^ 3)⁻¹ := by
              gcongr
              norm_num
      rw [e1, add_mul]
      linarith

theorem continuousAt_torsion_weierstrassP : WeierstrassPTorsionContinuity := by
  intro b₀ b₁ p τ₀ L hpPos hp hL hnot
  set b : Fin 2 → ℤ := ![b₀, b₁] with hbDef
  have hpNeZero : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have hpPosReal : (0 : ℝ) < p := by exact_mod_cast hp
  have hy0 : ∀ x : Fin 2 → ℤ, (b - (p : ℤ) • x) 0 = b₀ - p * x 0 := fun x ↦ by simp [b]
  have hy1 : ∀ x : Fin 2 → ℤ, (b - (p : ℤ) • x) 1 = b₁ - p * x 1 := fun x ↦ by simp [b]
  have hy : ∀ x : Fin 2 → ℤ, b - (p : ℤ) • x ≠ 0 := by
    intro x hx
    apply hnot
    have h0 : b₀ = p * x 0 := by
      have := congrFun hx 0
      rw [hy0] at this
      simp only [Pi.zero_apply] at this
      linarith
    have h1 : b₁ = p * x 1 := by
      have := congrFun hx 1
      rw [hy1] at this
      simp only [Pi.zero_apply] at this
      linarith
    obtain ⟨hω₁, hω₂⟩ := hL.self_of_nhds
    rw [PeriodPair.mem_lattice]
    refine ⟨x 0, x 1, ?_⟩
    rw [hω₁, hω₂, h0, h1]
    push_cast
    field_simp
  have hdiff : ∀ (x : Fin 2 → ℤ) (τ : ℂ), ((b₀ : ℂ) * τ + b₁) / p - (x 0 * τ + x 1) =
      (((b - (p : ℤ) • x) 0 : ℤ) * τ + ((b - (p : ℤ) • x) 1 : ℤ)) / p := by
    intro x τ
    rw [hy0, hy1]
    push_cast
    field_simp
    ring
  set A : ℝ := |τ₀.re| + 1 with hA
  set B : ℝ := τ₀.im / 2 with hBDef
  have hB : 0 < B := by positivity
  set ρ : ℝ := EisensteinSeries.r ⟨⟨A, B⟩, hB⟩ with hRhoDef
  have hρ : 0 < ρ := EisensteinSeries.r_pos _
  set δ : ℝ := min 1 (τ₀.im / 2) with hDeltaDef
  have hδ : 0 < δ := by positivity
  set U := Metric.ball τ₀ δ with hU
  have hLowerBound : ∀ τ ∈ U, ∀ y : Fin 2 → ℤ, y ≠ 0 → ρ * ‖y‖ ≤ ‖(y 0 : ℂ) * τ + y 1‖ := by
    intro τ hτ y hy'
    have hd : ‖τ - τ₀‖ < δ := by rwa [Metric.mem_ball, dist_eq_norm] at hτ
    have hReDiff : |τ.re - τ₀.re| ≤ ‖τ - τ₀‖ := by
      rw [← Complex.sub_re]
      exact Complex.abs_re_le_norm _
    have hImDiff : |τ.im - τ₀.im| ≤ ‖τ - τ₀‖ := by
      rw [← Complex.sub_im]
      exact Complex.abs_im_le_norm _
    have hδ1 : δ ≤ 1 := min_le_left _ _
    have hδ2 : δ ≤ τ₀.im / 2 := min_le_right _ _
    have hBLeIm : B ≤ τ.im := by
      rw [abs_le] at hImDiff
      linarith
    have hImPos : 0 < τ.im := lt_of_lt_of_le hB hBLeIm
    have hInStrip : (⟨τ, hImPos⟩ : UpperHalfPlane) ∈ UpperHalfPlane.verticalStrip A B := by
      refine ⟨?_, hBLeIm⟩
      change |τ.re| ≤ |τ₀.re| + 1
      have := abs_sub_abs_le_abs_sub τ.re τ₀.re
      linarith
    have hr := EisensteinSeries.r_lower_bound_on_verticalStrip ⟨τ, hImPos⟩ hB hInStrip
    exact le_trans (mul_le_mul_of_nonneg_right hr (norm_nonneg _))
      (EisensteinSeries.r_mul_max_le ⟨τ, hImPos⟩ hy')
  have hwl : ∀ τ ∈ U, ∀ x : Fin 2 → ℤ,
      ρ * ‖b - (p : ℤ) • x‖ / p ≤ ‖((b₀ : ℂ) * τ + b₁) / p - (x 0 * τ + x 1)‖ := by
    intro τ hτ x
    rw [hdiff, norm_div, Complex.norm_natCast]
    gcongr
    exact hLowerBound τ hτ _ (hy x)
  set W : ℝ := (|(b₀ : ℝ)| * (‖τ₀‖ + 1) + |(b₁ : ℝ)|) / p with hCast2
  have hW : ∀ τ ∈ U, ‖((b₀ : ℂ) * τ + b₁) / p‖ ≤ W := by
    intro τ hτ
    have hd : ‖τ - τ₀‖ < δ := by rwa [Metric.mem_ball, dist_eq_norm] at hτ
    have hNormLe : ‖τ‖ ≤ ‖τ₀‖ + 1 := by
      have h1 := norm_sub_norm_le τ τ₀
      have h2 : δ ≤ 1 := min_le_left _ _
      linarith
    rw [norm_div, Complex.norm_natCast, hCast2]
    gcongr
    calc ‖(b₀ : ℂ) * τ + b₁‖ ≤ ‖(b₀ : ℂ) * τ‖ + ‖(b₁ : ℂ)‖ := norm_add_le _ _
      _ = |(b₀ : ℝ)| * ‖τ‖ + |(b₁ : ℝ)| := by
        rw [norm_mul, Complex.norm_intCast, Complex.norm_intCast]
      _ ≤ |(b₀ : ℝ)| * (‖τ₀‖ + 1) + |(b₁ : ℝ)| := by gcongr
  set c₁ : ℝ := ρ / (‖b‖ + 1) with hCOneDef2
  have hc₁ : 0 < c₁ := by positivity
  set K : ℝ := 2 * W / (c₁ ^ 2 * ρ) + W ^ 2 / (c₁ ^ 2 * ρ ^ 2) with hKDef
  set M : ℝ := ((p : ℝ) / ρ) ^ 2 with hMDef
  set u : (Fin 2 → ℤ) → ℝ := Function.update (fun x ↦ K * (‖x‖ ^ 3)⁻¹) 0 M with huEq
  have hsum : Summable u := by
    have h3 : Summable fun x : Fin 2 → ℤ ↦ (‖x‖ ^ 3)⁻¹ := by
      refine (EisensteinSeries.summable_one_div_norm_rpow (k := 3) (by norm_num)).congr
        fun x ↦ ?_
      rw [Real.rpow_neg (norm_nonneg _), show ((3 : ℝ)) = ((3 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]
    exact (h3.mul_left K).update 0 M
  have hcont : ∀ x : Fin 2 → ℤ, ContinuousOn (torsionWpSummand b₀ b₁ p x) U := by
    intro x
    have hNeZero : ∀ τ ∈ U, ((b₀ : ℂ) * τ + b₁) / p - (x 0 * τ + x 1) ≠ 0 := by
      intro τ hτ h0
      have := hwl τ hτ x
      rw [h0, norm_zero] at this
      have h1 := one_le_norm_of_int_pair_ne_zero (hy x)
      have : 0 < ρ * ‖b - (p : ℤ) • x‖ / p := by positivity
      linarith
    have hc1 : ContinuousOn
        (fun τ : ℂ ↦ 1 / (((b₀ : ℂ) * τ + b₁) / p - (x 0 * τ + x 1)) ^ 2) U :=
      continuousOn_const.div ((by fun_prop : Continuous fun τ : ℂ ↦
        (((b₀ : ℂ) * τ + b₁) / p - (x 0 * τ + x 1)) ^ 2).continuousOn)
        fun τ hτ ↦ pow_ne_zero 2 (hNeZero τ hτ)
    have hContTerm : ContinuousOn (fun τ : ℂ ↦ 1 / ((x 0 : ℂ) * τ + x 1) ^ 2) U := by
      by_cases hx : x = 0
      · subst hx
        have : (fun τ : ℂ ↦ 1 / (((0 : Fin 2 → ℤ) 0 : ℂ) * τ + ((0 : Fin 2 → ℤ) 1 : ℂ)) ^ 2) =
            fun _ ↦ 0 := by
          funext τ
          simp
        rw [this]
        exact continuousOn_const
      · refine continuousOn_const.div ((by fun_prop : Continuous fun τ : ℂ ↦
          ((x 0 : ℂ) * τ + x 1) ^ 2).continuousOn) fun τ hτ ↦ pow_ne_zero 2 fun h0 ↦ ?_
        have := hLowerBound τ hτ x hx
        rw [h0, norm_zero] at this
        have := one_le_norm_of_int_pair_ne_zero hx
        nlinarith
    exact hc1.sub hContTerm
  have hbound : ∀ (x : Fin 2 → ℤ), ∀ τ ∈ U, ‖torsionWpSummand b₀ b₁ p x τ‖ ≤ u x := by
    intro x τ hτ
    by_cases hx : x = 0
    · subst hx
      have hz : (((0 : Fin 2 → ℤ) 0 : ℂ) * τ + ((0 : Fin 2 → ℤ) 1 : ℂ)) = 0 := by simp
      have hw0 := hwl τ hτ 0
      rw [hz, sub_zero] at hw0
      have hb1 := one_le_norm_of_int_pair_ne_zero (hy 0)
      have hLowerDiv : ρ / p ≤ ‖((b₀ : ℂ) * τ + b₁) / p‖ := by
        refine le_trans ?_ hw0
        rw [mul_div_assoc]
        calc ρ / p = ρ * (1 / p) := by ring
          _ ≤ ρ * (‖b - (p : ℤ) • (0 : Fin 2 → ℤ)‖ / p) := by gcongr
      have hpos : 0 < ρ / p := by positivity
      have hs : torsionWpSummand b₀ b₁ p 0 τ = 1 / (((b₀ : ℂ) * τ + b₁) / p) ^ 2 := by
        simp only [torsionWpSummand, hz, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, div_zero]
      simp only [huEq, Function.update_self]
      rw [hs, norm_div, norm_one, norm_pow]
      calc 1 / ‖((b₀ : ℂ) * τ + b₁) / p‖ ^ 2 ≤ 1 / (ρ / p) ^ 2 := by gcongr
        _ = ((p : ℝ) / ρ) ^ 2 := by field_simp
    · simp only [huEq, Function.update_of_ne hx, torsionWpSummand]
      have hX := one_le_norm_of_int_pair_ne_zero hx
      have hLow := hLowerBound τ hτ x hx
      have hyb := mul_norm_le_norm_sub_smul_add b x p
      have hy1 := one_le_norm_of_int_pair_ne_zero (hy x)
      have h₁ : c₁ * ‖x‖ ≤ ‖((b₀ : ℂ) * τ + b₁) / p - (x 0 * τ + x 1)‖ := by
        refine le_trans ?_ (hwl τ hτ x)
        have key : (p : ℝ) * ‖x‖ ≤ ‖b - (p : ℤ) • x‖ * (‖b‖ + 1) := by
          nlinarith [mul_nonneg (sub_nonneg.mpr hy1) (norm_nonneg b)]
        rw [hCOneDef2, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hpPosReal]
        calc ρ * ‖x‖ * p = ρ * (p * ‖x‖) := by ring
          _ ≤ ρ * (‖b - (p : ℤ) • x‖ * (‖b‖ + 1)) := by gcongr
          _ = ρ * ‖b - (p : ℤ) • x‖ * (‖b‖ + 1) := by ring
      exact norm_inv_sq_sub_le_inv_cube hX hc₁ hρ (hW τ hτ) h₁ hLow
  have hContSum : ContinuousOn (fun τ ↦ ∑' x : Fin 2 → ℤ, torsionWpSummand b₀ b₁ p x τ) U :=
    continuousOn_tsum hcont hsum hbound
  have hEventuallyEq : (fun τ ↦ ∑' x : Fin 2 → ℤ, torsionWpSummand b₀ b₁ p x τ) =ᶠ[𝓝 τ₀]
      fun τ ↦ (L τ).weierstrassP ((b₀ * τ + b₁) / p) := by
    filter_upwards [hL] with τ hτ
    obtain ⟨h1, h2⟩ := hτ
    let e : (Fin 2 → ℤ) ≃ (L τ).lattice :=
      (finTwoArrowEquiv ℤ).trans (L τ).latticeEquivProd.symm.toEquiv
    simp only [PeriodPair.weierstrassP]
    rw [← e.tsum_eq]
    refine tsum_congr fun x ↦ ?_
    have he : ((e x : (L τ).lattice) : ℂ) = x 0 * τ + x 1 := by
      change ((L τ).latticeEquivProd.symm (x 0, x 1)).1 = _
      rw [PeriodPair.latticeEquiv_symm_apply, h1, h2, mul_one]
    rw [he, torsionWpSummand]
  exact (hContSum.continuousAt (Metric.ball_mem_nhds τ₀ hδ)).congr hEventuallyEq

end ArithmeticResults
