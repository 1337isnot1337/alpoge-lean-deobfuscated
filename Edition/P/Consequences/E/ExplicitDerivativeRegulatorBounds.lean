/- Reading edition
Combines parameterized derivative, period, torsion and regulator estimates using the
identity that replacing n by 2n + 1 halves the reciprocal exponent.
-/

module

public import P.Consequences.E.ExplicitArithmeticCorollaryStatements

@[expose] public section

namespace ArithmeticResults

open Real

private theorem one_le_log_invariant_size (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) :
    1 ≤ log (invariantSize (W.map (Int.castRingHom ℂ))) := by
  have hrel : (1728 : ℝ) * W.Δ = (W.c₄ : ℝ) ^ 3 - (W.c₆ : ℝ) ^ 2 := by
    exact_mod_cast W.c_relation
  have hDeltaAbs : (1 : ℝ) ≤ |(W.Δ : ℝ)| := by
    have h : (1 : ℤ) ≤ |W.Δ| := Int.one_le_abs hΔ
    exact_mod_cast h
  have hsize : invariantSize (W.map (Int.castRingHom ℂ)) =
      max (|(W.c₄ : ℝ)| ^ 3) (|(W.c₆ : ℝ)| ^ 2) := by
    simp [invariantSize, WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₆, Complex.norm_intCast]
  have hDiscLower : (864 : ℝ) ≤ invariantSize (W.map (Int.castRingHom ℂ)) := by
    rw [hsize]
    have h1 : (1728 : ℝ) ≤ |(W.c₄ : ℝ) ^ 3 - (W.c₆ : ℝ) ^ 2| := by
      rw [← hrel, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1728)]
      linarith
    have h2 := abs_sub ((W.c₄ : ℝ) ^ 3) ((W.c₆ : ℝ) ^ 2)
    rw [abs_pow, abs_pow] at h2
    by_contra h
    rw [not_le, max_lt_iff] at h
    linarith [h.1, h.2]
  rw [le_log_iff_exp_le (by linarith)]
  linarith [Real.exp_one_lt_d9]

open scoped Classical in
private theorem torsion_count_le (W : WeierstrassCurve ℚ) {A B : ℤ}
    (e : W.toAffine.Point ≃+ ShortCurvePoint A B) (N : ℕ)
    (hN : ∀ s : Finset (ShortCurvePoint A B), (∀ P ∈ s, IsOfFinAddOrder P) → s.card ≤ N) :
    rationalTorsionCard W ≤ N := by
  unfold rationalTorsionCard
  by_cases hfin : Finite (AddCommGroup.torsion W.toAffine.Point)
  · obtain ⟨_⟩ := nonempty_fintype (AddCommGroup.torsion W.toAffine.Point)
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
    have hinj : Function.Injective
        (fun x : AddCommGroup.torsion W.toAffine.Point => e (x : W.toAffine.Point)) :=
      e.injective.comp Subtype.val_injective
    rw [← Finset.card_image_of_injective _ hinj]
    apply hN
    intro P hP
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hP
    obtain ⟨n, hn, hx⟩ := (x.2 : IsOfFinAddOrder (x : W.toAffine.Point)).exists_nsmul_eq_zero
    exact isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨n, hn, by rw [← map_nsmul, hx, map_zero]⟩
  · have : Infinite (AddCommGroup.torsion W.toAffine.Point) := not_finite_iff_infinite.1 hfin
    rw [Nat.card_eq_zero_of_infinite]
    exact Nat.zero_le _

private theorem recip_succ_two_mul_add_one (n : ℕ) :
    1 / (((2 * n + 1 : ℕ) : ℝ) + 1) = 1 / ((n : ℝ) + 1) / 2 := by
  push_cast
  field_simp
  ring

theorem explicit_derivative_regulator_bound : LevelDerivativeBoundFromInputs := by
  intro C P R s t hIntegralScale hCoeff hConductorBound hSzpiro hPeriod hMinimal hTorsionCard hWeight r k n W L M f G θ
    hCurveData hG hθ Q hQ
  obtain ⟨hΔ, hMinModel, -, hM, hf⟩ := hCurveData
  have hE := hIntegralScale W hΔ hMinModel
  have hSzpiroW := hSzpiro r (2 * n + 1) M f _ G θ hM hf hE.2.1 (hCoeff W _ hE) hG hθ
  have hdvd := hConductorBound W M f _ hΔ hE hf
  obtain ⟨A, B, e, hdisc, -, -, -⟩ := hMinimal W hΔ hMinModel
  have hT : rationalTorsionCard (W.baseChange ℚ) ≤ t := torsion_count_le _ e t (hTorsionCard A B hdisc)
  have hPeriodW := (hPeriod (2 * n + 1) W hΔ hMinModel).1
  have hR := hWeight k W hΔ hMinModel Q hQ
  have hBaseAux := one_le_log_invariant_size W hΔ
  rw [recip_succ_two_mul_add_one] at hSzpiroW hPeriodW
  set δ : ℝ := 1 / ((n : ℝ) + 1) with hδ
  have hDeltaNonneg : 0 ≤ δ := by rw [hδ]; positivity
  have hMPos2 : 0 < M := hM
  have hMReal : (0 : ℝ) < M := by exact_mod_cast hMPos2
  have hRadPos : (0 : ℝ) < curveWeightedRadical W := by exact_mod_cast Nat.pos_of_dvd_of_pos hdvd hMPos2
  have hNM : (curveWeightedRadical W : ℝ) ≤ M := by exact_mod_cast Nat.le_of_dvd hMPos2 hdvd
  have hRpowLe : (M : ℝ) ^ (-(1 / 2 + δ / 2)) ≤ (curveWeightedRadical W : ℝ) ^ (-(1 / 2 + δ / 2)) :=
    Real.rpow_le_rpow_of_nonpos hRadPos hNM (by linarith)
  have hsplit :
      (M : ℝ) ^ (1 / 2 + θ + δ) = (M : ℝ) ^ (θ + δ / 2) * (M : ℝ) ^ (1 / 2 + δ / 2) := by
    rw [← Real.rpow_add hMReal]
    congr 1
    ring
  have hinv : (M : ℝ) ^ (1 / 2 + δ / 2) * (M : ℝ) ^ (-(1 / 2 + δ / 2)) = 1 := by
    rw [← Real.rpow_add hMReal, add_neg_cancel, Real.rpow_zero]
  have hPeriodLower : 1 ≤ (P (2 * n + 1) : ℝ) * realPeriod (W.map (Int.castRingHom ℝ)) *
      (M : ℝ) ^ (1 / 2 + δ / 2) := by
    calc (1 : ℝ) = (M : ℝ) ^ (1 / 2 + δ / 2) * (M : ℝ) ^ (-(1 / 2 + δ / 2)) := hinv.symm
      _ ≤ (M : ℝ) ^ (1 / 2 + δ / 2) *
            ((P (2 * n + 1) : ℝ) * realPeriod (W.map (Int.castRingHom ℝ))) :=
          mul_le_mul_of_nonneg_left (hRpowLe.trans hPeriodW) (by positivity)
      _ = _ := by ring
  have hR1 : 1 ≤ (R k : ℝ) * heightPairingDet2 (W.baseChange ℚ) Q := (one_le_pow₀ hBaseAux).trans hR
  have hfac : (1 : ℝ) ≤ r.factorial := by exact_mod_cast Nat.factorial_pos r
  have h1 : ‖iteratedDeriv r G 1‖ / r.factorial ≤
      (C r (2 * n + 1) : ℝ) * (M : ℝ) ^ (θ + δ / 2) :=
    (div_le_self (norm_nonneg _) hfac).trans hSzpiroW
  have h2 : (rationalTorsionCard (W.baseChange ℚ) : ℝ) ^ 2 ≤ (t : ℝ) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hT) 2
  have hx : 0 ≤ (C r (2 * n + 1) : ℝ) * (M : ℝ) ^ (θ + δ / 2) * (t : ℝ) ^ 2 := by positivity
  calc ‖iteratedDeriv r G 1‖ / r.factorial * (rationalTorsionCard (W.baseChange ℚ) : ℝ) ^ 2
      ≤ (C r (2 * n + 1) : ℝ) * (M : ℝ) ^ (θ + δ / 2) * (t : ℝ) ^ 2 :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
    _ ≤ (C r (2 * n + 1) : ℝ) * (M : ℝ) ^ (θ + δ / 2) * (t : ℝ) ^ 2 *
          (((P (2 * n + 1) : ℝ) * realPeriod (W.map (Int.castRingHom ℝ)) *
            (M : ℝ) ^ (1 / 2 + δ / 2)) * ((R k : ℝ) * heightPairingDet2 (W.baseChange ℚ) Q)) :=
        le_mul_of_one_le_right hx (one_le_mul_of_one_le_of_one_le hPeriodLower hR1)
    _ = _ := by
        rw [hsplit]
        unfold levelDerivativeConstant
        push_cast
        ring

end ArithmeticResults
