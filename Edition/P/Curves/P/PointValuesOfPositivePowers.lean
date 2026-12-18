/- Reading edition
Shows that regular functions admit unique values, characterizes nonzero values by local
invertibility and applies multiplication and power identities to positive exponents.
-/

import P.Curves.L.LogHeightEstimateAssembly

namespace ArithmeticCore.SmoothCurveData.MainAssembly
open CategoryTheory AlgebraicGeometry Module NumberField Height Filter WeightedCopyFamily NodalFamily2

namespace PositivePowerValues
variable {X : Scheme.{0}} [IsIntegral X] {L : Type} [Field L] {p : Spec (.of L) ⟶ X} {f g : X.functionField} {a b : L}

theorem has_value_at_unique (hV : PointEvaluationProperties) (h : HasValueAt p f a) (h' : HasValueAt p f b) : a = b := by
  obtain ⟨ψ, hψ, -⟩ := (hV X L p).1
  obtain ⟨_, rfl⟩ := (hψ f a).1 h
  obtain ⟨_, rfl⟩ := (hψ f b).1 h'
  rfl

theorem value_ne_zero_iff_isUnitAt2 (hV : PointEvaluationProperties) (h : HasValueAt p f a) : a ≠ 0 ↔ IsUnitAt2 (pointImage p) f := by
  obtain ⟨ψ, hψ, h2⟩ := (hV X L p).1
  obtain ⟨_, rfl⟩ := (hψ f a).1 h
  exact h2 _

theorem exists_value_of_mem_localRing (h : f ∈ localRing2 (pointImage p)) : ∃ a, HasValueAt p f a :=
  let ⟨u, hu⟩ := h
  ⟨_, u, hu, rfl⟩

theorem has_value_at_mul (h : HasValueAt p f a) (h' : HasValueAt p g b) : HasValueAt p (f * g) (a * b) := by
  obtain ⟨u, rfl, rfl⟩ := h
  obtain ⟨v, rfl, rfl⟩ := h'
  exact ⟨u * v, map_mul _ _ _, map_mul _ _ _⟩

theorem has_value_at_pow (h : HasValueAt p f a) (n : ℕ) : HasValueAt p (f ^ n) (a ^ n) := by
  obtain ⟨u, rfl, rfl⟩ := h
  exact ⟨u ^ n, map_pow _ _ _, map_pow _ _ _⟩

end PositivePowerValues
open PositivePowerValues

theorem positive_power_value_reduction : DerivativeUnitScaleInput := by
  intro hK Φ P U a m hm hAux hu N
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one.2 hm
  obtain ⟨d, hd⟩ := hK.coordinateOrder _ _ P.δ P.dualising a
  refine ⟨d + 1, N, fun E _ _ φ τ κ H hH hHBound _ => ?_⟩
  by_cases hU : pointImage φ.q ∈ U
  swap
  · exact ⟨∅, by simp, by simp, fun β η η' _ hb _ => absurd hb.1 hU⟩
  obtain ⟨t, ρ, hres⟩ := (hK.chartCoordinates2 Φ E φ P.toAffineChartData).1 (hAux hU)
  obtain ⟨hgen, -⟩ := (hK.chartCoordinates2 Φ E φ P.toAffineChartData).2 t ρ hres
  have hV := hK.placeResidueProperties
  have hPUnit := P.unit _ (hAux hU)
  obtain ⟨he, hc⟩ := div_ne_zero_iff.1 hPUnit.1
  obtain ⟨ε, hε⟩ := exists_value_of_mem_localRing hPUnit.2.1
  have hε0 := (value_ne_zero_iff_isUnitAt2 hV hε).2 hPUnit
  have hδ := (value_ne_zero_iff_isUnitAt2 hV (hres.2.2 (P.δ a))).2 (hu _ hU)
  have hκ : κ ≠ 0 := fun h => hHBound.1 (by rw [h, zero_smul])
  have hEpsBound := has_value_at_mul (hres.2.2 (P.δ a)) hε
  refine ⟨{(ρ a, ρ (P.δ a) * ε * κ, 1)}, by simp, fun z hz => ?_,
    fun β η η' hβ hb hη => ⟨_, Finset.mem_singleton_self _, Or.inr ?_⟩⟩
  · obtain rfl := Finset.mem_singleton.1 hz
    refine ⟨?_, mul_ne_zero (mul_ne_zero hδ hε0) hκ, (hd E _ t ρ hgen hδ).2.trans d.le_succ, one_ne_zero, by simpa⟩
    refine (hHBound.2 _ _ _ _ ?_ (hres.2.2 a) hEpsBound).trans (smul_smul _ _ _)
    rw [HasDifferentialCoefficient, mul_assoc, div_mul_cancel₀ _ hc]
    exact P.slope a
  · obtain ⟨u, hu1, hu2⟩ := hb.2 _ (Set.mem_insert _ _)
    obtain rfl := has_value_at_unique hV (hres.2.2 a) hu2
    obtain ⟨w, hw1, hw2⟩ := hb.2 _ (Set.mem_insert_of_mem _ rfl)
    have h1 : w * (ρ (P.δ a) * ε) ^ (m + 1) = η' * ρ a ^ m := by
      refine has_value_at_unique hV (has_value_at_mul hw2 (has_value_at_pow hEpsBound _)) ?_
      convert has_value_at_mul hη (has_value_at_pow hu2 m) using 1
      have := (hu _ hU).1
      rw [Nat.add_sub_cancel, mul_pow, mul_pow, div_pow]
      field_simp
    have h2 : η' * κ ^ (m + 1) * (ρ a / (ρ (P.δ a) * ε * κ)) ^ (m + 1) = w * ρ a := by
      rw [div_pow, mul_pow _ κ, ← mul_div_assoc,
        div_eq_iff (mul_ne_zero (pow_ne_zero _ (mul_ne_zero hδ hε0)) (pow_ne_zero _ hκ))]
      linear_combination (-κ ^ (m + 1) * ρ a) * h1
    dsimp only
    rw [h2]
    refine ⟨hβ.mono _ _ hu1, hβ.mul _ _ _ hw1 _ hu1, hβ.mono _ _ ?_⟩
    by_cases h0 : ρ a = 0
    · rwa [h0, div_zero, ← h0]
    · rwa [mul_div_cancel_right₀ _ h0]

end ArithmeticCore.SmoothCurveData.MainAssembly
