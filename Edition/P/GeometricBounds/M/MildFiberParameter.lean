/- Reading edition
Proves that a normal standard curve has a parameter of pole order k ≥ 2g+6 whose fibers
each miss at most one point, using transcendence avoidance and the degenerate fiber
classification.
-/

import P.GeometricBounds.S.SimultaneousAvoidanceOfKernelProducts
import P.GeometricBounds.N.NongapBasisAndFiniteCodimensionSpan
import P.GeometricBounds.P.PolynomialBasisFiberQuotients

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.LaurentBasics
open Genus2

theorem mild_parameter_exists_holds : MildParameterStep := by
  intro cl hClosedProp fl hFlProp dg g k C hC hn hk
  obtain ⟨e, he⟩ := exists_pair_det_eq_vanishingProduct cl hC
  have hA := hClosedProp.1 g C hC
  have hNotInGaps : ∀ j, 2 * g ≤ j → j ∉ C.order_nonpos_and_gap_encard_eq := fun j hj h => absurd (hC.range j h).2 (not_lt.2 hj)
  have hWeierstrass : ∀ j (hj : 2 * g ≤ j), IsMonicPole j (e ⟨j, hNotInGaps j hj⟩).1 := fun j hj => by
    simpa using isMonicPole_basis_add_lower cl hC e he hj (hNotInGaps j hj) 0
  obtain ⟨⟨b₀, hb₀⟩, -⟩ := fl _ g k _ _ hA (by omega) (hWeierstrass k (by omega)) (hWeierstrass (k + 1) (by omega))
  obtain ⟨a, ha⟩ := exists_coeffs_not_mem_ker_pow hFlProp e _ hb₀.exists_monic_eval_eq_zero ((Finset.range k).subtype (· ∉ C.order_nonpos_and_gap_encard_eq))
    ⟨k, hNotInGaps k (by omega)⟩
  have hφ := isMonicPole_basis_add_lower cl hC e he (by omega) (hNotInGaps k (by omega)) a
  refine ⟨_, hφ, fun β => ?_⟩
  by_contra hβ
  obtain ⟨⟨b, hb⟩, -⟩ := fl _ g k _ _ hA (by omega) hφ (hWeierstrass (k + 1) (by omega))
  obtain ⟨hr, hd⟩ := dg _ k _ b β hb hn
  obtain ⟨x, x', h | h⟩ := hd (by omega)
  · have h₃ : Module.rank ℂ (C.ring ⧸ RingHom.ker x ^ 3 * RingHom.ker x ^ 0) = (2 + 1 : ℕ) := by
      rw [pow_zero, mul_one]
      exact (hr x x).1
    exact ha x x 3 0 2 h₃ (by simp)
      (sup_span_initial_nongaps_eq_top cl hClosedProp hC e he _ (rank_quotient_scalar_mod_ideal h₃) (by omega) (by omega)) β (by simpa using h)
  · have h₄ : Module.rank ℂ (C.ring ⧸ RingHom.ker x ^ 2 * RingHom.ker x' ^ 2) = (3 + 1 : ℕ) := (hr x x').2
    exact ha x x' 2 2 3 h₄ ((ncard_insert_le _ _).trans_lt (by simp))
      (sup_span_initial_nongaps_eq_top cl hClosedProp hC e he _ (rank_quotient_scalar_mod_ideal h₄) (by omega) (by omega)) β h

end ArithmeticCore.MilnorWood2.LaurentBasics
