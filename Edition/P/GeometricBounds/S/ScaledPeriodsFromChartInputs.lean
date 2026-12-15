/- Reading edition
Proves the scaled periods statement from the standard filtration facts, producing a monic
polynomial in the parameter whose value clears denominators and whose base change matches
the basis-change determinant.
-/

import P.GeometricBounds.B.BasisChangeDeterminantCharpoly

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.LaurentBasics
open Genus2

theorem normPolynomialImplication_holds : NormPolynomialImplication := by
  intro hL g k R _ C φ hC hk hφ hm
  choose N Q hN using fun j : ActiveKeysBounded g C.order_nonpos_and_gap_encard_eq => exists_low_and_polynomial_expansion hL hC hk hφ hm (C.ring.mul_mem hφ (f_mem_ring5 C j.1))
  refine ⟨(Matrix.of N).charpoly, Matrix.charpoly_monic _, fun y hy => ?_, fun ρ φ' b M hφ' hb hM => ?_⟩
  · choose q hq using aeval_charpoly_mul_mem_span (φ := φ) (v := fun j : ActiveKeysBounded g C.order_nonpos_and_gap_encard_eq => C.f j.1)
      (h := fun a : Fin k => C.f (2 * g + a)) (N := Matrix.of N) (Q := Q) fun j => by
        simpa only [algebraMap_mul_eq_smul2, Matrix.of_apply] using hN j
    obtain ⟨r, p, rfl⟩ := exists_low_and_polynomial_expansion hL hC hk hφ hm hy
    refine ⟨fun a => ∑ j, Polynomial.C (r j) * q j a + (Matrix.of N).charpoly * p a, ?_⟩
    simp only [← algebraMap_mul_eq_smul2, mul_add, Finset.mul_sum, mul_left_comm _ (algebraMap R R⸨X⸩ _), hq, map_add, map_sum,
      map_mul, aeval_C, add_mul, Finset.sum_add_distrib, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
  · have hC' := ((hL g R C hC).2.2.2.2 ℂ ρ).1
    rw [← Matrix.charpoly_map]
    refine ⟨(Matrix.charpoly_natDegree_eq_dim _).trans (card_activeKeys_eq_genus hC), det_eq_const_mul_charpoly_of_standard hL hC' hk
      (hφ' ▸ hm.map ρ) (N := (Matrix.of N).map ρ) (Q := fun j a => (Q j a).map ρ) (fun j => ?_) hb hM⟩
    have e := congrArg (laurentMap4 ρ) (hN j)
    simp only [map_mul, map_add, map_sum, mapLattice_smul, laurentMap_aeval3] at e
    rw [hφ']
    exact e

end ArithmeticCore.MilnorWood2.LaurentBasics
