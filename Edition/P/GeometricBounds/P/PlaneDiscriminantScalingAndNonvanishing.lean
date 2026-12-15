/- Reading edition
Proves that scaling a form scales its plane discriminant by the power 3(δ−1)² and that
smooth positive-degree forms in characteristic zero have nonzero discriminant.
-/

import P.GeometricBounds.P.PlaneCurveHeightReductionFramework

noncomputable section

open NumberField MvPolynomial Module
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.PlaneCurveHeights.PlaneDiscriminantProperties
open Genus2

theorem discriminant_C_mul {δ : ℕ} {Δ : MvPolynomial (Fin 3 →₀ ℕ) ℤ} (hΔ : IsPlaneDiscriminant δ Δ) {K : Type} [Field K]
    (a : K) (G : CoordDual K) : coeffInvariant Δ (C a * G) = a ^ (3 * (δ - 1) ^ 2) * coeffInvariant Δ G := by
  unfold coeffInvariant
  have hc : (fun m => (C a * G).coeff m) = fun m => a * G.coeff m := by
    funext m; simp [coeff_C_mul]
  rw [hc]
  simp only [aeval_def, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hSupp := hΔ.1 (mem_support_iff.mp hd)
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [← hSupp]
  simp [Finsupp.weight_apply, Finsupp.sum]
  ring

theorem discriminant_ne_zero_of_smooth {δ : ℕ} {Δ : MvPolynomial (Fin 3 →₀ ℕ) ℤ} (hδ : 1 ≤ δ) (hΔ : IsPlaneDiscriminant δ Δ)
    {K : Type} [Field K] [CharZero K] (G : CoordDual K) (hG : G.IsHomogeneous δ) (hs : DefinesSmoothPlaneCurve G) :
    coeffInvariant Δ G ≠ 0 := by
  intro h0
  set L := AlgebraicClosure K
  have hValueMap : coeffInvariant Δ (map (algebraMap K L) G) = algebraMap K L (coeffInvariant Δ G) := by
    unfold coeffInvariant
    rw [← MvPolynomial.aeval_algebraMap_apply]
    congr 1
  obtain ⟨x, hx, hRoot⟩ := ((hΔ.2.2 L (map (algebraMap K L) G) (hG.map _)).1 (by rw [hValueMap, h0, map_zero]))
  have hpd : ∀ i, (pderiv i G).eval₂ (algebraMap K L) x = 0 := by
    intro i
    have := congrFun hRoot i
    simp only [evalGradient, Pi.zero_apply] at this
    rw [pderiv_map, aeval_map_algebraMap] at this
    simpa [aeval_def] using this
  apply hx
  refine hs L (algebraMap K L) x ?_ hpd
  have he := congrArg (eval₂ (algebraMap K L) x) hG.sum_X_mul_pderiv
  simp only [eval₂_sum, eval₂_mul, eval₂_X, hpd, mul_zero, Finset.sum_const_zero, nsmul_eq_mul, eval₂_natCast] at he
  have hDeltaNe : (δ : L) ≠ 0 := by exact_mod_cast (show δ ≠ 0 by omega)
  exact (mul_eq_zero.mp he.symm).resolve_left hDeltaNe

end ArithmeticCore.MilnorWood2.PlaneCurveHeights.PlaneDiscriminantProperties
