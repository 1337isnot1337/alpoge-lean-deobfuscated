/- Reading edition
Computes coefficients of the trace of the multiplication matrix in a monic basis, zero
below the pole order and equal to k at the top, and derives weighted leading discriminant
terms.
-/

import P.GeometricBounds.D.DegreeBoundsForPolynomialDeterminants
import P.GeometricBounds.P.PolynomialBasesFromPoleResidues
import P.GeometricBounds.P.PolynomialFiberGramDeterminants

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.LaurentBasics
open Genus2

section
variable {R : Type} [CommRing R] {k m e : ℕ} {φ y : R⸨X⸩} {n : Fin k → ℕ} {b : Fin k → R⸨X⸩}
  {N : Matrix (Fin k) (Fin k) R[X]}

theorem IsDistinctPoleFamily.trace_coeff_eq_zero_of_low_order (hb : IsDistinctPoleFamily n b) (hφ : IsMonicPole k φ) (hy : PoleOrderLe m y)
    (hN : ∀ l, y * b l = ∑ l', aeval φ (N l l') * b l') (he : m < e * k) : N.trace.coeff e = 0 := by
  rw [Matrix.trace, finsetSum_coeff]
  refine Finset.sum_eq_zero fun l _ => hb.coeff_eq_zero_of_lt_poleOrder (q := N l) (m := m + n l) hφ ?_ (by push_cast; omega)
  exact hN l ▸ hy.mul (hb.monic l).toPoleOrderLe2

theorem IsDistinctPoleFamily.trace_coeff_eq_degree (hb : IsDistinctPoleFamily n b) (hφ : IsMonicPole k φ) (hy : IsMonicPole (e * k) y)
    (hN : ∀ l, y * b l = ∑ l', aeval φ (N l l') * b l') : N.trace.coeff e = k := by
  have h : ∀ l, (N l l).coeff e = 1 := fun l => by
    have hm := hy.mul (hb.monic l)
    rw [hN l] at hm
    exact (hb.coeff_neg_eq_coeff_of_poleOrderLe (q := N l) hφ hm.toPoleOrderLe2).symm.trans hm.1
  simp [Matrix.trace, h]

end

theorem weighted_leading_term_holds : PlaneToWeightedLeading := by
  intro _ _ k m hk
  obtain ⟨c, hc, hCBound⟩ := exists_det_eq_const_mul_monic k m hk
  refine ⟨c, hc, fun A γ φ f h hA hφ hf hh => ?_⟩
  obtain ⟨n, b, hn, hb⟩ := exists_distinct_pole_poly_basis hA hk hφ hf
  choose N hN using fun a a' => hb.exists_matrix_expansion fun l => h a * h a' * b l
  have hN' : ∀ a a' l, ((h a).1 * (h a').1) * (b l).1 = ∑ l', aeval φ.1 (N a a' l l') * (b l').1 := fun a a' l => by
    simpa only [Subalgebra.coe_mul, AddSubmonoidClass.coe_finsetSum, coe_aeval2] using congrArg Subtype.val (hN a a' l)
  have hm : ∀ a a' : Fin k, IsMonicPole (2 * m + a + a') ((h a).1 * (h a').1) := fun a a' => by
    rw [show 2 * m + a + a' = m + a + (m + a') by omega]
    exact (hh a).mul (hh a')
  obtain ⟨D, hD, hd, hG⟩ := hCBound (Matrix.of fun a a' => (N a a').trace)
    (fun a a' e he => hn.trace_coeff_eq_zero_of_low_order hφ (hm a a').toPoleOrderLe2 (hN' a a') he)
    fun a a' e he => hn.trace_coeff_eq_degree hφ (he ▸ hm a a') (hN' a a')
  refine ⟨D, hD, hd, fun T hT => ?_⟩
  rw [← eval_C_mul, ← hG, ← coe_evalRingHom, RingHom.map_det, traceGramDet]
  congr 1
  ext a a'
  simpa using fiber_sum_eq_eval_trace2 hk hT (hb.fiber_gram_ne_zero hk hT) (hN a a')

end ArithmeticCore.MilnorWood2.LaurentBasics
