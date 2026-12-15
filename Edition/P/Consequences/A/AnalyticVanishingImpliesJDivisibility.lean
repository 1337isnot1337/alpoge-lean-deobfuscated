/- Reading edition
Converts a lower bound on the analytic vanishing order of a polynomial composed with j
into polynomial divisibility away from 0 and 1728.
-/

module
public import P.Consequences.S.SerreUniformityReductionStatements
public import P.Consequences.J.JInvariantRamificationOrders
public import P.Consequences.H.HeckeProductVanishingOrders

@[expose] public section

namespace ArithmeticResults.DegreeTheory


open Polynomial UpperHalfPlane

theorem linear_pow_dvd_of_j_analytic_order {E : Type*} [Field E] (ι : E →+* ℂ) (c : E[X]) (τ : ℍ)
    (x : E) (hx : ι x = modularJ τ) (h0 : modularJ τ ≠ 0) (h1728 : modularJ τ ≠ 1728) (m : ℕ)
    (hm : (m : ℕ∞) ≤ analyticOrderAt (fun z : ℂ => (c.map ι).eval (modularJ (ofComplex z))) (τ : ℂ)) :
    (X - C x) ^ m ∣ c := by
  rcases eq_or_ne c 0 with rfl | hc
  · exact dvd_zero _
  obtain ⟨q, hcFactor, hq⟩ := c.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hc x
  have hqEvalNe : q.eval x ≠ 0 := fun h => hq (dvd_iff_isRoot.mpr h)
  have hJDeriv := analytic_at_j_sub j_ramification_order τ
  have hOrderOne : analyticOrderAt (fun z : ℂ => modularJ (ofComplex z) - modularJ τ) (τ : ℂ) = 1 := by
    rw [analytic_order_j_sub_eq j_ramification_order τ]
    simp [jRamificationIndex, h0, h1728]
  have hj : AnalyticAt ℂ (fun z : ℂ => modularJ (ofComplex z)) (τ : ℂ) := by
    convert hJDeriv.add (analyticAt_const (v := modularJ τ)) using 1
    funext z
    simp
  have hQa : AnalyticAt ℂ (fun z : ℂ => (q.map ι).eval (modularJ (ofComplex z))) (τ : ℂ) := by
    simpa [coe_aeval_eq_eval] using hj.aeval_polynomial (q.map ι)
  have hOrderZero : analyticOrderAt (fun z : ℂ => (q.map ι).eval (modularJ (ofComplex z))) (τ : ℂ) = 0 := by
    rw [analyticOrderAt_eq_zero]
    right
    rw [ofComplex_apply, eval_map, ← hx, eval₂_at_apply]
    exact (map_ne_zero ι).mpr hqEvalNe
  have hsplit : (fun z : ℂ => (c.map ι).eval (modularJ (ofComplex z))) =
      (fun z : ℂ => modularJ (ofComplex z) - modularJ τ) ^ c.rootMultiplicity x *
        fun z : ℂ => (q.map ι).eval (modularJ (ofComplex z)) := by
    funext z
    conv_lhs => rw [hcFactor]
    simp [Polynomial.map_mul, Polynomial.map_pow, hx]
  rw [hsplit, analyticOrderAt_mul (hJDeriv.pow _) hQa, analyticOrderAt_pow hJDeriv, hOrderOne, hOrderZero] at hm
  have hle : m ≤ c.rootMultiplicity x := by simpa using hm
  exact (pow_dvd_pow _ hle).trans (pow_rootMultiplicity_dvd c x)

end ArithmeticResults.DegreeTheory
