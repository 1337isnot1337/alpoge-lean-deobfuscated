/- Reading edition
Shows that a homogeneous form over an integer polynomial ring has zero discriminant when a
normalized zero annihilates every partial derivative outside the distinguished coordinate.
-/

import P.GeometricBounds.P.PlaneCurveHeightReductionFramework

noncomputable section

open MvPolynomial

namespace ArithmeticCore.MilnorWood2.PlaneCurveHeights.ChartSingularDiscriminant

theorem value_map3 {R S : Type} [CommRing R] [CommRing S] (Δ : MvPolynomial (Fin 3 →₀ ℕ) ℤ) (φ : R →+* S)
    (G : CoordDual R) : coeffInvariant Δ (map φ G) = φ (coeffInvariant Δ G) := by
  simp only [coeffInvariant, coeff_map, MvPolynomial.aeval_def]
  rw [MvPolynomial.eval₂_comp_left]
  congr 1
  exact Subsingleton.elim _ _

private theorem eval_comp_map_eq_map_eval {ι : Type} {S : Type} [CommRing S] (ψ : MvPolynomial ι ℤ →+* S)
    (p : Fin 3 → MvPolynomial ι ℤ) (q : CoordDual (MvPolynomial ι ℤ)) :
    eval (ψ ∘ p) (map ψ q) = ψ (eval p q) := by
  rw [MvPolynomial.eval_map, MvPolynomial.eval, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_comp_left]
  rfl

theorem discriminant_zero_of_chart_singular {δ : ℕ} {Δ : MvPolynomial (Fin 3 →₀ ℕ) ℤ} (hΔ : IsPlaneDiscriminant δ Δ)
    {ι : Type} (F : CoordDual (MvPolynomial ι ℤ)) (p : Fin 3 → MvPolynomial ι ℤ) (i : Fin 3)
    (hF : F.IsHomogeneous δ) (hp : p i = 1) (h0 : eval p F = 0)
    (h1 : ∀ k, k ≠ i → eval p (pderiv k F) = 0) : coeffInvariant Δ F = 0 := by
  have h2 : ∀ k, eval p (pderiv k F) = 0 := by
    intro k
    by_cases hk : k = i
    · subst hk
      have he := congrArg (eval p) hF.sum_X_mul_pderiv
      simp only [map_sum, map_mul, eval_X, map_nsmul, h0, nsmul_zero] at he
      rw [Finset.sum_eq_single k (fun b _ hb => by rw [h1 b hb, mul_zero]) (by simp), hp, one_mul] at he
      exact he
    · exact h1 k hk
  apply MvPolynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective
  apply MvPolynomial.funext
  intro z
  set ψ : MvPolynomial ι ℤ →+* ℂ := eval₂Hom (Int.castRingHom ℂ) z with hψ
  rw [map_zero, map_zero, MvPolynomial.eval_map]
  change ψ (coeffInvariant Δ F) = 0
  rw [← value_map3]
  refine ((hΔ.2.2 ℂ (map ψ F) (hF.map ψ)).2 ⟨ψ ∘ p, ?_, ?_⟩)
  · intro h
    have := congrFun h i
    simp [hp] at this
  · funext k
    simp only [evalGradient, Pi.zero_apply]
    change eval (ψ ∘ p) _ = 0
    rw [pderiv_map, eval_comp_map_eq_map_eval, h2 k, map_zero]

end ArithmeticCore.MilnorWood2.PlaneCurveHeights.ChartSingularDiscriminant
