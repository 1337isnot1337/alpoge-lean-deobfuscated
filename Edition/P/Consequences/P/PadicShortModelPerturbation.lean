/- Reading edition
Uses p-adic norm estimates to control discriminant valuations and construct integral
models with congruent coefficients under perturbations of short Weierstrass equations.
-/

module

public import P.Consequences.T.TateReductionAndConductorSpecifications

@[expose] public section

namespace ArithmeticResults.ConductorCount2

open WeierstrassCurve ArithmeticResults.DiscriminantCounting

private theorem short_b2_eq_zero {R : Type*} [CommRing R] (a b : R) :
    (⟨0, 0, 0, a, b⟩ : WeierstrassCurve R).b₂ = 0 := by
  simp [b₂]

private theorem short_c4_formula {R : Type*} [CommRing R] (a b : R) :
    (⟨0, 0, 0, a, b⟩ : WeierstrassCurve R).c₄ = -48 * a := by
  simp [c₄, b₂, b₄]
  ring

private theorem short_weierstrass_discriminant_formula {R : Type*} [CommRing R] (a b : R) :
    (⟨0, 0, 0, a, b⟩ : WeierstrassCurve R).Δ = -16 * (4 * a ^ 3 + 27 * b ^ 2) := by
  simp [Δ, b₂, b₄, b₆, b₈]
  ring

variable {p : ℕ} [Fact p.Prime]

private theorem short_curve_padic_base_change (A B : ℤ) :
    (shortWeierstrassCurve A B).baseChange ℚ_[p] = ⟨0, 0, 0, A, B⟩ := by
  ext <;> simp [shortWeierstrassCurve, baseChange]

private theorem exists_divisible_padic_lift {ξ : ℚ_[p]} {T : ℕ} (h : ‖ξ‖ ≤ (p : ℝ) ^ (-T : ℤ)) :
    ∃ x : ℤ_[p], (p : ℤ_[p]) ^ T ∣ x ∧ (x : ℚ_[p]) = ξ := by
  have hp : (p : ℚ_[p]) ^ T ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  have hn : ‖ξ / (p : ℚ_[p]) ^ T‖ ≤ 1 := by
    rw [norm_div, Padic.norm_p_pow, div_le_one (zpow_pos (by exact_mod_cast
      (Fact.out : p.Prime).pos) _)]
    exact h
  refine ⟨(p : ℤ_[p]) ^ T * ⟨_, hn⟩, dvd_mul_right _ _, ?_⟩
  change (p : ℚ_[p]) ^ T * (ξ / (p : ℚ_[p]) ^ T) = ξ
  field_simp

private theorem inv_sq_le_norm_twelve : (p : ℝ) ^ (-2 : ℤ) ≤ ‖(12 : ℚ_[p])‖ := by
  have hp := (Fact.out : p.Prime)
  rw [show (12 : ℚ_[p]) = ((12 : ℤ) : ℚ_[p]) by norm_num]
  have h12 : ¬ ((p : ℤ) ^ 3 ∣ 12) := by
    intro h
    have h' : p ^ 3 ∣ 12 := by exact_mod_cast h
    have hle := Nat.le_of_dvd (by norm_num) h'
    have hp3 : p < 3 := by
      by_contra hc
      have := Nat.pow_le_pow_left (not_lt.1 hc) 3
      omega
    have := hp.two_le
    interval_cases p
    norm_num at h'
  have hlt : (p : ℝ) ^ (-3 : ℤ) < ‖((12 : ℤ) : ℚ_[p])‖ :=
    not_le.1 fun h ↦ h12 ((Padic.norm_int_le_pow_iff_dvd 12 3).1 (by exact_mod_cast h))
  have h0 : ((12 : ℤ) : ℚ_[p]) ≠ 0 := by norm_num
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  rw [Padic.norm_eq_zpow_neg_valuation h0] at hlt ⊢
  have := (zpow_lt_zpow_iff_right₀ hp1).1 hlt
  exact zpow_le_zpow_right₀ hp1.le (by omega)

private theorem norm_pow_mul_le_neg_pow {ι d : ℚ_[p]} {n k : ℤ} (j : ℕ) (hι : ‖ι‖ = (p : ℝ) ^ (-n))
    (hd : ‖d‖ ≤ (p : ℝ) ^ (-k)) : ‖ι ^ j * d‖ ≤ (p : ℝ) ^ (-(j * n + k)) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [norm_mul, norm_pow, hι, ← zpow_natCast, ← zpow_mul,
    show -(j * n + k) = -n * j + -k by ring, zpow_add₀ hp.ne']
  exact mul_le_mul_of_nonneg_left hd (by positivity)

theorem short_model_valuation_and_lifting : ShortModelCongruenceTransfer := by
  intro p _ A B W hD ⟨C, hC⟩
  rw [short_curve_padic_base_change] at hC
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  have ha₁ := congrArg a₁ hC
  have ha₂ := congrArg a₂ hC
  have ha₃ := congrArg a₃ hC
  have haFour := congrArg a₄ hC
  have haSix := congrArg a₆ hC
  have hb₂ := congrArg b₂ hC
  have hc₄ := congrArg c₄ hC
  have hΔ := congrArg Δ hC
  rw [variableChange_b₂, short_b2_eq_zero, baseChange, map_b₂, PadicInt.algebraMap_apply] at hb₂
  rw [variableChange_c₄, short_c4_formula, baseChange, map_c₄, PadicInt.algebraMap_apply] at hc₄
  rw [variableChange_Δ, short_weierstrass_discriminant_formula, baseChange, map_Δ, PadicInt.algebraMap_apply] at hΔ
  have hUnitInvNe : ((C.u⁻¹ : ℚ_[p]ˣ) : ℚ_[p]) ≠ 0 := Units.ne_zero _
  obtain ⟨ι, hι⟩ : ∃ ι : ℚ_[p], ((C.u⁻¹ : ℚ_[p]ˣ) : ℚ_[p]) = ι := ⟨_, rfl⟩
  rw [hι] at hb₂ hc₄ hΔ hUnitInvNe
  have hD' : ((discriminantForm A B : ℤ) : ℚ_[p]) ≠ 0 := by exact_mod_cast hD
  have hDiscEq : ((W.Δ : ℤ_[p]) : ℚ_[p]) = ι ^ 12 * ((-(16 * discriminantForm A B) : ℤ) : ℚ_[p]) := by
    rw [← hΔ]
    push_cast [discriminantForm]
    ring
  have hDiscNe : W.Δ ≠ 0 := by
    intro h
    rw [h, PadicInt.coe_zero] at hDiscEq
    exact mul_ne_zero (pow_ne_zero _ hUnitInvNe) (by push_cast; simpa using hD') hDiscEq.symm
  have hValDisc : (W.Δ.valuation : ℤ) = 12 * ι.valuation + padicValInt p (16 * discriminantForm A B) := by
    rw [← PadicInt.valuation_coe, hDiscEq, Padic.valuation_mul (pow_ne_zero _ hUnitInvNe)
      (by push_cast; simpa using hD'), Padic.valuation_pow, Padic.valuation_intCast,
      show padicValInt p (-(16 * discriminantForm A B)) = padicValInt p (16 * discriminantForm A B) by
        simp [padicValInt]]
    push_cast
    ring
  have hNormIota : ‖ι‖ = (p : ℝ) ^ (-ι.valuation) := Padic.norm_eq_zpow_neg_valuation hUnitInvNe
  refine ⟨hDiscNe, fun hlt ↦ ?_, fun A' B' M T hA hB hT₁ hT₂ ↦ ?_⟩
  · obtain ⟨k, ⟨m, hm⟩, hk⟩ := exists_divisible_padic_lift (ξ := ι) (T := 1)
      (hNormIota ▸ zpow_le_zpow_right₀ hp1.le (by omega))
    have hCastFortyEight : ((48 : ℤ_[p]) : ℚ_[p]) = 48 := by simpa using PadicInt.coe_natCast (p := p) 48
    have hc : ((W.c₄ : ℤ_[p]) : ℚ_[p]) = ((48 * (p : ℤ_[p]) ^ 4 * (-(A : ℤ_[p]) * m ^ 4) : ℤ_[p]) :
        ℚ_[p]) := by
      rw [← hc₄, ← hk, hm]
      push_cast [hCastFortyEight]
      ring
    exact ⟨_, Subtype.ext hc⟩
  · have hADiff : ‖((A' - A : ℤ) : ℚ_[p])‖ ≤ (p : ℝ) ^ (-(M : ℤ)) :=
      (Padic.norm_int_le_pow_iff_dvd _ _).2 hA.dvd
    have hBDiff : ‖((B' - B : ℤ) : ℚ_[p])‖ ≤ (p : ℝ) ^ (-(M : ℤ)) :=
      (Padic.norm_int_le_pow_iff_dvd _ _).2 hB.dvd
    have hr : ‖ι ^ 2 * C.r‖ ≤ (p : ℝ) ^ (2 : ℤ) := by
      have hb : ‖ι ^ 2 * C.r‖ * ‖(12 : ℚ_[p])‖ ≤ 1 := by
        rw [← norm_mul, show ι ^ 2 * C.r * 12 = ((W.b₂ : ℤ_[p]) : ℚ_[p]) by rw [← hb₂]; ring]
        exact W.b₂.2
      calc ‖ι ^ 2 * C.r‖ = ‖ι ^ 2 * C.r‖ * (p : ℝ) ^ (-2 : ℤ) * (p : ℝ) ^ (2 : ℤ) := by
            rw [mul_assoc, ← zpow_add₀ hp0.ne']
            norm_num
        _ ≤ 1 * (p : ℝ) ^ (2 : ℤ) := by
          gcongr
          exact (mul_le_mul_of_nonneg_left inv_sq_le_norm_twelve (norm_nonneg _)).trans hb
        _ = _ := one_mul _
    have hx := norm_pow_mul_le_neg_pow 4 hNormIota hADiff
    obtain ⟨x, hxMem, hxq⟩ := exists_divisible_padic_lift (T := T)
      (hx.trans (zpow_le_zpow_right₀ hp1.le (by push_cast; omega)))
    obtain ⟨y, hyT, hyApprox⟩ := exists_divisible_padic_lift (T := T)
      (ξ := ι ^ 6 * ((B' - B : ℤ) : ℚ_[p]) + ι ^ 2 * C.r * (ι ^ 4 * ((A' - A : ℤ) : ℚ_[p])))
      ((Padic.nonarchimedean _ _).trans (max_le
        ((norm_pow_mul_le_neg_pow 6 hNormIota hBDiff).trans (zpow_le_zpow_right₀ hp1.le (by push_cast; omega)))
        (by
          rw [norm_mul]
          refine (mul_le_mul hr hx (norm_nonneg _) (by positivity)).trans ?_
          rw [← zpow_add₀ hp0.ne']
          exact zpow_le_zpow_right₀ hp1.le (by push_cast; omega))))
    have hCurveEq : C • (⟨0, 0, 0, A', B'⟩ : WeierstrassCurve ℚ_[p]) =
        (⟨W.a₁, W.a₂, W.a₃, W.a₄ + x, W.a₆ + y⟩ : WeierstrassCurve ℤ_[p]).baseChange ℚ_[p] := by
      ext <;> simp only [variableChange_a₁, variableChange_a₂, variableChange_a₃,
        variableChange_a₄, variableChange_a₆, baseChange, map_a₁, map_a₂, map_a₃, map_a₄,
        map_a₆, PadicInt.algebraMap_apply, PadicInt.coe_add] at ha₁ ha₂ ha₃ haFour haSix ⊢
      · exact ha₁
      · exact ha₂
      · exact ha₃
      · rw [hxq, ← haFour, ← hι]
        push_cast
        ring
      · rw [hyApprox, ← haSix, ← hι]
        push_cast
        ring
    refine ⟨⟨W.a₁, W.a₂, W.a₃, W.a₄ + x, W.a₆ + y⟩,
      ⟨C, by rw [short_curve_padic_base_change]; exact hCurveEq⟩, rfl, rfl, rfl, by simpa using hxMem,
      by simpa using hyT, ?_⟩
    have hDeltaEq := congrArg Δ hCurveEq
    rw [variableChange_Δ, short_weierstrass_discriminant_formula, baseChange, map_Δ, PadicInt.algebraMap_apply, hι] at hDeltaEq
    apply Subtype.ext
    push_cast
    rw [← hDeltaEq, ← hΔ]
    push_cast [discriminantForm]
    ring

end ArithmeticResults.ConductorCount2
