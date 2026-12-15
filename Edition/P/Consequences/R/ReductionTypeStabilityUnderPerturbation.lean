/- Reading edition
Shows that a Weierstrass model's reduction type persists when a4 and a6 are perturbed by
high powers of p with equal discriminant valuation, using divisibility transfer through
quotients.
-/

module
public import P.Consequences.T.TateReductionAndConductorSpecifications

@[expose] public section

namespace ArithmeticResults.ConductorCount2

open WeierstrassCurve

private lemma dvd_iff_of_quotient_eq {R : Type*} [CommRing R] {q d a b : R} (hq : q ∣ d)
    (h : Ideal.Quotient.mk (Ideal.span {d}) a = Ideal.Quotient.mk (Ideal.span {d}) b) :
    q ∣ a ↔ q ∣ b := by
  have hab : q ∣ a - b := hq.trans (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp h))
  exact ⟨fun ha => by simpa using dvd_sub ha hab, fun hb => by simpa using dvd_add hb hab⟩

private lemma pow_dvd_iff_of_valuation_eq {p : ℕ} [Fact p.Prime] {x y : ℤ_[p]} (hx : x ≠ 0)
    (hy : y ≠ 0) (h : x.valuation = y.valuation) (j : ℕ) :
    (p : ℤ_[p]) ^ j ∣ x ↔ (p : ℤ_[p]) ^ j ∣ y := by
  rw [← Ideal.mem_span_singleton, ← Ideal.mem_span_singleton,
    PadicInt.mem_span_pow_iff_le_valuation x hx, PadicInt.mem_span_pow_iff_le_valuation y hy, h]

theorem reduction_type_stable_of_close : TateFormCongruenceStability := by
  intro p _ W W' κ T hT hStarEq h₁ h₂ h₃ h₄ h₆ hDeltaAux hWitness hΔ hW
  set f := Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p]) ^ T})
  have haFour : f W'.a₄ = f W.a₄ := Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr h₄)
  have haSix : f W'.a₆ = f W.a₆ := Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr h₆)
  have hMapEq12 : W'.map f = W.map f := by
    ext <;> simp [h₁, h₂, h₃, haFour, haSix]
  have hb₂ : W'.b₂ = W.b₂ := by simp [b₂, h₁, h₂]
  have hB6_2 : f W'.b₆ = f W.b₆ := by simpa using congrArg b₆ hMapEq12
  have hbEight : f W'.b₈ = f W.b₈ := by simpa using congrArg b₈ hMapEq12
  have hc₄ : f W'.c₄ = f W.c₄ := by simpa using congrArg c₄ hMapEq12
  have hdisc : f (cubicDisc2 W') = f (cubicDisc2 W) := by
    simp only [cubicDisc2, map_sub, map_add, map_mul, map_pow, map_ofNat, h₂, haFour, haSix]
  have hQuadraticForm : f (W'.a₄ ^ 2 - 4 * W.a₂ * W'.a₆) = f (W.a₄ ^ 2 - 4 * W.a₂ * W.a₆) := by
    simp only [map_sub, map_mul, map_pow, map_ofNat, haFour, haSix]
  have tr := fun {a b : ℤ_[p]} (h : f a = f b) {q : ℤ_[p]} (hq : q ∣ (p : ℤ_[p]) ^ T) =>
    dvd_iff_of_quotient_eq hq h
  have hEvalNeZero4 := pow_dvd_iff_of_valuation_eq hDeltaAux hΔ hWitness
  cases κ
  case importedTypeIStar n =>
    have hn := hStarEq n rfl
    cases n <;>
      simp (disch := first | exact pow_dvd_pow _ (by omega) | exact dvd_pow_self _ (by omega))
        only [IsTateForm2, HasStarOrders2, SatisfiesStarCondition2, HasCoefficientOrders2, h₁, h₂, h₃,
          tr haFour, tr haSix, tr hB6_2, tr hQuadraticForm, tr hdisc] at hW ⊢ <;>
      exact hW
  all_goals
    simp (disch := first | exact pow_dvd_pow _ (by omega) | exact dvd_pow_self _ (by omega))
      only [IsTateForm2, HasCuspAtOrigin2, HasCoefficientOrders2, h₁, h₂, h₃, hb₂, hEvalNeZero4,
        tr haFour, tr haSix, tr hB6_2, tr hbEight, tr hc₄] at hW ⊢
    exact hW

end ArithmeticResults.ConductorCount2
