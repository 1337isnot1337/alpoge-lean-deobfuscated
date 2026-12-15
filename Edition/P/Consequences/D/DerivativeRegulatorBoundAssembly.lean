/- Reading edition
Combines L-series derivative estimates, period and regulator lower bounds, and uniform
torsion control transferred through short Weierstrass models.
-/

module

public import P.Consequences.E.EllipticLSeriesAndRegulatorBoundCriteria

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

theorem assemble_derivative_regulator_bound : DerivativeRegulatorBoundAssembly := by
  intro hIntegralScale hCoeff hConductorBound hSzpiro hPeriod hMinimal hTorsionCard hWeight r k δ hδ
  obtain ⟨C₁, hC₁⟩ := hSzpiro r (δ / 2) (by linarith)
  obtain ⟨c₂, hc₂, hC₂⟩ := hPeriod (δ / 2) (by linarith)
  obtain ⟨c₃, hc₃, hc3Bound⟩ := hWeight k
  obtain ⟨N₀, hN₀⟩ := hTorsionCard
  obtain ⟨_, _, hSM⟩ := hMinimal
  have hMaxNonneg : 0 ≤ max C₁ 0 := le_max_right _ _
  refine ⟨max C₁ 0 * (N₀ : ℝ) ^ 2 / (c₂ * c₃), ?_⟩
  intro W L M f G θ hCurveData hG hθ P hP
  obtain ⟨hΔ, hMinModel, -, hM, hf⟩ := hCurveData
  have hE := hIntegralScale W hΔ hMinModel
  have hCOneApply := hC₁ M f _ G θ hM hf hE.2.1 (hCoeff W _ hE) hG hθ
  have hdvd := hConductorBound W M f _ hΔ hE hf
  obtain ⟨A, B, e, hdisc, -, -, -⟩ := hSM W hΔ hMinModel
  have hT : rationalTorsionCard (W.baseChange ℚ) ≤ N₀ := torsion_count_le _ e N₀ (hN₀ A B hdisc)
  have hC2Prop := (hC₂ W hΔ hMinModel).1
  have hR := hc3Bound W hΔ hMinModel P hP
  have hCurve := one_le_log_invariant_size W hΔ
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
  have hp1 : 0 < (M : ℝ) ^ (θ + δ / 2) := Real.rpow_pos_of_pos hMReal _
  have hPeriodLower : c₂ * (M : ℝ) ^ (-(1 / 2 + δ / 2)) ≤ realPeriod (W.map (Int.castRingHom ℝ)) :=
    (mul_le_mul_of_nonneg_left hRpowLe hc₂.le).trans hC2Prop
  have hR' : c₃ ≤ heightPairingDet2 (W.baseChange ℚ) P := by
    have h1 : (1 : ℝ) ≤ log (invariantSize (W.map (Int.castRingHom ℂ))) ^ k := one_le_pow₀ hCurve
    nlinarith
  have hA : c₂ * (M : ℝ) ^ (θ + δ / 2) ≤
      (M : ℝ) ^ (1 / 2 + θ + δ) * realPeriod (W.map (Int.castRingHom ℝ)) := by
    calc c₂ * (M : ℝ) ^ (θ + δ / 2)
        = (M : ℝ) ^ (θ + δ / 2) * (M : ℝ) ^ (1 / 2 + δ / 2) *
            (c₂ * (M : ℝ) ^ (-(1 / 2 + δ / 2))) := by
          rw [show (M : ℝ) ^ (θ + δ / 2) * (M : ℝ) ^ (1 / 2 + δ / 2) *
              (c₂ * (M : ℝ) ^ (-(1 / 2 + δ / 2))) = (M : ℝ) ^ (θ + δ / 2) * c₂ *
              ((M : ℝ) ^ (1 / 2 + δ / 2) * (M : ℝ) ^ (-(1 / 2 + δ / 2))) by ring, hinv]
          ring
      _ ≤ _ := by
          rw [hsplit]
          exact mul_le_mul_of_nonneg_left hPeriodLower (by positivity)
  have hMainIneq : c₂ * c₃ * (M : ℝ) ^ (θ + δ / 2) ≤
      (M : ℝ) ^ (1 / 2 + θ + δ) * realPeriod (W.map (Int.castRingHom ℝ)) *
        heightPairingDet2 (W.baseChange ℚ) P := by
    have hNonnegRHS : 0 ≤ c₂ * (M : ℝ) ^ (θ + δ / 2) := by positivity
    calc c₂ * c₃ * (M : ℝ) ^ (θ + δ / 2) = (c₂ * (M : ℝ) ^ (θ + δ / 2)) * c₃ := by ring
      _ ≤ _ := mul_le_mul hA hR' hc₃.le (hNonnegRHS.trans hA)
  have hfac : (1 : ℝ) ≤ r.factorial := by exact_mod_cast Nat.factorial_pos r
  have h1 : ‖iteratedDeriv r G 1‖ / r.factorial ≤ max C₁ 0 * (M : ℝ) ^ (θ + δ / 2) :=
    (div_le_self (norm_nonneg _) hfac).trans
      (hCOneApply.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hp1.le))
  have h2 : (rationalTorsionCard (W.baseChange ℚ) : ℝ) ^ 2 ≤ (N₀ : ℝ) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hT) 2
  have hc23Pos : 0 < c₂ * c₃ := mul_pos hc₂ hc₃
  calc ‖iteratedDeriv r G 1‖ / r.factorial * (rationalTorsionCard (W.baseChange ℚ) : ℝ) ^ 2
      ≤ max C₁ 0 * (M : ℝ) ^ (θ + δ / 2) * (N₀ : ℝ) ^ 2 :=
        mul_le_mul h1 h2 (by positivity) (mul_nonneg hMaxNonneg hp1.le)
    _ = max C₁ 0 * (N₀ : ℝ) ^ 2 / (c₂ * c₃) * (c₂ * c₃ * (M : ℝ) ^ (θ + δ / 2)) := by
        rw [div_mul_eq_mul_div, eq_div_iff hc23Pos.ne']
        ring
    _ ≤ max C₁ 0 * (N₀ : ℝ) ^ 2 / (c₂ * c₃) * ((M : ℝ) ^ (1 / 2 + θ + δ) *
          realPeriod (W.map (Int.castRingHom ℝ)) * heightPairingDet2 (W.baseChange ℚ) P) :=
        mul_le_mul_of_nonneg_left hMainIneq (div_nonneg (mul_nonneg hMaxNonneg (sq_nonneg _)) hc23Pos.le)
    _ = _ := by ring

end ArithmeticResults
