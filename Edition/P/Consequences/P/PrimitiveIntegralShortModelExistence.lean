/- Reading edition
Shows that every nonsingular rational Weierstrass curve has an equivalent integral short
model whose coefficients share no simultaneous fourth and sixth prime powers.
-/

module

public import P.Consequences.T.TateReductionAndConductorSpecifications

@[expose] public section

namespace ArithmeticResults.ConductorCount2

open ArithmeticResults.DiscriminantCounting WeierstrassCurve

private theorem curve_class_variable_change (C : VariableChange ℚ) (W : WeierstrassCurve ℚ) :
    rationalCurveClass (C • W) = rationalCurveClass W :=
  Quotient.sound (MulAction.orbitRel_apply.2 (MulAction.mem_orbit W C))

private theorem short_curve_class_scale (a b : ℚ) {d : ℚ} (hd : d ≠ 0) :
    rationalCurveClass ⟨0, 0, 0, d ^ 4 * a, d ^ 6 * b⟩ = rationalCurveClass ⟨0, 0, 0, a, b⟩ := by
  have h : (⟨Units.mk0 d hd, 0, 0, 0⟩ : VariableChange ℚ) •
      (⟨0, 0, 0, d ^ 4 * a, d ^ 6 * b⟩ : WeierstrassCurve ℚ) = ⟨0, 0, 0, a, b⟩ := by
    ext <;> simp [variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
      variableChange_a₆] <;> field_simp
  rw [← h, curve_class_variable_change]

private theorem short_weierstrass_disc (a b : ℚ) :
    (⟨0, 0, 0, a, b⟩ : WeierstrassCurve ℚ).Δ = -16 * (4 * a ^ 3 + 27 * b ^ 2) := by
  simp only [Δ, b₂, b₄, b₆, b₈]
  ring

private theorem primitive_model_of_integral_short (A B : ℤ) (h : discriminantForm A B ≠ 0) :
    ∃ A' B' : ℤ, IsMinimalPair A' B' ∧ discriminantForm A' B' ≠ 0 ∧
      rationalCurveClass (shortWeierstrassCurve A' B') = rationalCurveClass (shortWeierstrassCurve A B) := by
  induction hn : (discriminantForm A B).natAbs using Nat.strong_induction_on generalizing A B with
  | _ n ih =>
  by_cases hr : IsMinimalPair A B
  · exact ⟨A, B, hr, h, rfl⟩
  simp only [IsMinimalPair, not_forall, not_not] at hr
  obtain ⟨p, hp, ⟨A', rfl⟩, ⟨B', rfl⟩⟩ := hr
  have hdisc : discriminantForm (p ^ 4 * A') (p ^ 6 * B') = p ^ 12 * discriminantForm A' B' := by
    simp only [discriminantForm]
    ring
  have h' : discriminantForm A' B' ≠ 0 := fun h0 ↦ h (by rw [hdisc, h0, mul_zero])
  have hlt : (discriminantForm A' B').natAbs < n := by
    rw [← hn, hdisc, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
    exact lt_mul_left (Int.natAbs_pos.2 h') (Nat.one_lt_pow (by norm_num) hp.one_lt)
  obtain ⟨A'', B'', hr, hd, hc⟩ := ih _ hlt A' B' h' rfl
  refine ⟨A'', B'', hr, hd, hc.trans ?_⟩
  have hScale9 := short_curve_class_scale (A' : ℚ) (B' : ℚ) (d := (p : ℚ)) (by exact_mod_cast hp.ne_zero)
  simpa [shortWeierstrassCurve] using hScale9.symm

theorem primitive_short_model_exists : PrimitiveShortModelExistence := by
  intro E hE
  let : Invertible (2 : ℚ) := invertibleOfNonzero two_ne_zero
  let : Invertible (3 : ℚ) := invertibleOfNonzero three_ne_zero
  obtain ⟨C, hC⟩ := E.exists_variableChange_isShortNF
  set a := (C • E).a₄
  set b := (C • E).a₆
  have hW : C • E = ⟨0, 0, 0, a, b⟩ := by
    ext
    exacts [hC.a₁, hC.a₂, hC.a₃, rfl, rfl]
  have hab : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 := by
    have hΔ := variableChange_Δ (W := E) (C := C)
    rw [hW, short_weierstrass_disc] at hΔ
    intro h0
    rw [h0, mul_zero, eq_comm] at hΔ
    exact hE ((mul_eq_zero.1 hΔ).resolve_left (pow_ne_zero _ (Units.ne_zero _)))
  set d : ℚ := a.den * b.den with hd
  have hdNonneg : d ≠ 0 := by positivity
  have hA : ((a.num * a.den ^ 3 * b.den ^ 4 : ℤ) : ℚ) = d ^ 4 * a := by
    have ha : (a.num : ℚ) = a * a.den := (Rat.mul_den_eq_num a).symm
    push_cast
    rw [ha, hd]
    ring
  have hB : ((b.num * b.den ^ 5 * a.den ^ 6 : ℤ) : ℚ) = d ^ 6 * b := by
    have hb : (b.num : ℚ) = b * b.den := (Rat.mul_den_eq_num b).symm
    push_cast
    rw [hb, hd]
    ring
  set A := a.num * a.den ^ 3 * b.den ^ 4
  set B := b.num * b.den ^ 5 * a.den ^ 6
  have hAB : discriminantForm A B ≠ 0 := by
    have : (discriminantForm A B : ℚ) = d ^ 12 * (4 * a ^ 3 + 27 * b ^ 2) := by
      simp only [discriminantForm]
      push_cast
      rw [hA, hB]
      ring
    exact_mod_cast this ▸ mul_ne_zero (pow_ne_zero _ hdNonneg) hab
  obtain ⟨A', B', hr, hd', hc⟩ := primitive_model_of_integral_short A B hAB
  refine ⟨A', B', hr, hd', hc.trans ?_⟩
  rw [← curve_class_variable_change C E, hW, ← short_curve_class_scale a b hdNonneg, ← hA, ← hB]
  rfl

end ArithmeticResults.ConductorCount2
