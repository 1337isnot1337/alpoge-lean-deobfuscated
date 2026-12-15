/- Reading edition
Shows the determinant of a polynomial basis-change matrix has degree equal to the
complementary dimension and equals a nonzero constant times the characteristic polynomial
of the multiplication action, including for standard curve rings.
-/

import P.GeometricBounds.S.StandardFiltrationPolynomialDecomposition
import P.GeometricBounds.C.CharpolyKillsModuloSpanAndDetDivisibility
import P.GeometricBounds.P.PolynomialSpanColengthByDeterminant

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.LaurentBasics
open Genus2

section
variable {A : Subalgebra ℂ ℂ⸨X⸩} {k : ℕ} {J : Type} [Fintype J] {φ : A} {b h : Fin k → A} {v : J → A}
  {M : Matrix (Fin k) (Fin k) ℂ[X]}

theorem IsPolyBasis.det_nat_degree_eq_card (hb : IsPolyBasis φ b)
    (hs : ∀ y, ∃ (r : J → ℂ) (q : Fin k → ℂ[X]), y = ∑ j, r j • v j + ∑ a, aeval φ (q a) * h a)
    (hi : ∀ (r : J → ℂ) (q : Fin k → ℂ[X]), ∑ j, r j • v j + ∑ a, aeval φ (q a) * h a = 0 → r = 0)
    (hM : ∀ a, h a = ∑ a', aeval φ (M a a') * b a') (hDetNe54 : M.det ≠ 0) : M.det.natDegree = Fintype.card J := by
  let L : (Fin k → ℂ[X]) →ₗ[ℂ] A :=
    ∑ a, LinearMap.mulRight ℂ (h a) ∘ₗ (aeval φ).toLinearMap ∘ₗ LinearMap.proj a
  have hL : ∀ q, L q = ∑ a, aeval φ (q a) * h a := fun q => by simp [L]
  have hr := hb.rank_quotient_poly_span_eq_det_degree hM hDetNe54 (LinearMap.range L) fun y => by simp only [LinearMap.mem_range, hL, eq_comm]
  have hbij : Function.Bijective ((LinearMap.range L).mkQ ∘ₗ Fintype.linearCombination ℂ v) := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun r hr => ?_, fun z => ?_⟩
    · obtain ⟨q, hq⟩ := (Submodule.Quotient.mk_eq_zero _).1 hr
      refine hi r (-q) ?_
      rw [← hL, map_neg, hq, Fintype.linearCombination_apply, add_neg_cancel]
    · obtain ⟨y, rfl⟩ := (LinearMap.range L).mkQ_surjective z
      obtain ⟨r, q, e⟩ := hs y
      refine ⟨r, ((Submodule.Quotient.eq _).2 (LinearMap.mem_range.2 ⟨q, ?_⟩)).symm⟩
      rw [hL, e, Fintype.linearCombination_apply, add_sub_cancel_left]
  rw [← (LinearEquiv.ofBijective _ hbij).rank_eq, rank_fun'] at hr
  exact Nat.cast_injective hr.symm

theorem det_eq_const_mul_charpoly [DecidableEq J] {N : Matrix J J ℂ} {Q : J → Fin k → ℂ[X]} (hb : IsPolyBasis φ b)
    (hs : ∀ y, ∃ (r : J → ℂ) (q : Fin k → ℂ[X]), y = ∑ j, r j • v j + ∑ a, aeval φ (q a) * h a)
    (hi : ∀ (r : J → ℂ) (q : Fin k → ℂ[X]), ∑ j, r j • v j + ∑ a, aeval φ (q a) * h a = 0 → r = 0)
    (hN : ∀ j, φ * v j = ∑ i, N j i • v i + ∑ a, aeval φ (Q j a) * h a)
    (hM : ∀ a, h a = ∑ a', aeval φ (M a a') * b a') : ∃ c ≠ (0 : ℂ), M.det = C c * N.charpoly := by
  choose P hP using fun j => (hb (v j)).exists
  choose U V hUV using fun a => hs (b a)
  have hcomp : ∀ {I : Type} [Fintype I] (r : I → ℂ[X]) (Z : I → Fin k → ℂ[X]), ∑ i, aeval φ (r i) *
      ∑ a, aeval φ (Z i a) * b a = ∑ a, aeval φ (∑ i, r i * Z i a) * b a := fun r Z => by
    simp only [map_sum, map_mul, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  have hEvalLinearCombination : ∀ r : J → ℂ[X], ∑ a, aeval φ (∑ i, r i * P i a) * b a = ∑ i, aeval φ (r i) * v i := fun r => by
    rw [← hcomp]
    exact Finset.sum_congr rfl fun i _ => by rw [← hP]
  have hh : ∀ r : Fin k → ℂ[X], ∑ a, aeval φ (∑ i, r i * M i a) * b a = ∑ i, aeval φ (r i) * h i := fun r => by
    rw [← hcomp r M]
    exact Finset.sum_congr rfl fun i _ => by rw [← hM]
  have hC : ∀ (c : ℂ) (y : A), aeval φ (C c) * y = c • y := fun c y => by rw [aeval_C, Algebra.smul_def]
  have h₁ : N.charmatrix * Matrix.of P = Matrix.of Q * M := funext fun j => hb.basis_coeffs_injective <| by
    simp only [Matrix.mul_apply, Matrix.of_apply, hEvalLinearCombination, hh]
    simp only [Matrix.charmatrix_apply, map_sub, sub_mul, Finset.sum_sub_distrib, hC]
    rw [Finset.sum_eq_single j (fun i _ hij => by simp [Matrix.diagonal_apply_ne' _ hij]) (by simp),
      Matrix.diagonal_apply_eq, aeval_X, hN, add_sub_cancel_left]
  have h₂ : (Matrix.of U).map C * Matrix.of P + Matrix.of V * M = 1 := funext fun a => hb.basis_coeffs_injective <| by
    simp only [Matrix.add_apply, map_add, add_mul, Finset.sum_add_distrib, Matrix.mul_apply, Matrix.map_apply,
      Matrix.of_apply, hEvalLinearCombination, hh, hC]
    rw [← hUV, Finset.sum_eq_single a (fun i _ hij => by simp [Matrix.one_apply_ne' hij]) (by simp)]
    simp
  have hdvd : M.det ∣ N.charpoly := det_dvd_det_of_intertwining h₁ h₂
  have hCharpolyNeZero := N.charpoly_monic.ne_zero
  have hDivisorSpec := hb.det_nat_degree_eq_card hs hi hM (ne_zero_of_dvd_ne_zero hCharpolyNeZero hdvd)
  obtain ⟨u, hu⟩ := (associated_of_dvd_of_natDegree_le hdvd hCharpolyNeZero
    (by rw [hDivisorSpec, Matrix.charpoly_natDegree_eq_dim])).symm
  obtain ⟨c, hc, e⟩ := Polynomial.isUnit_iff.1 u.isUnit
  exact ⟨c, hc.ne_zero, by rw [← hu, e, mul_comm]⟩

end

theorem det_eq_const_mul_charpoly_of_standard (hL : StandardFiltrationSpan) {g k : ℕ} {C : SaturatedFiltration ℂ g} (hC : C.IsStandard) (hk : 0 < k) {φ : C.ring}
    (hm : IsMonicPole k φ.1) {N : Matrix (ActiveKeysBounded g C.order_nonpos_and_gap_encard_eq) (ActiveKeysBounded g C.order_nonpos_and_gap_encard_eq) ℂ} {Q : ActiveKeysBounded g C.order_nonpos_and_gap_encard_eq → Fin k → ℂ[X]}
    (hN : ∀ j : ActiveKeysBounded g C.order_nonpos_and_gap_encard_eq, φ.1 * C.f j.1 = ∑ i, N j i • C.f i.1 + ∑ a, aeval φ.1 (Q j a) * C.f (2 * g + a))
    {b : Fin k → C.ring} (hb : IsPolyBasis φ b) {M : Matrix (Fin k) (Fin k) ℂ[X]}
    (hM : ∀ a : Fin k, C.f (2 * g + a) = ∑ a', aeval φ.1 (M a a') * (b a').1) :
    ∃ c ≠ (0 : ℂ), M.det = Polynomial.C c * N.charpoly := by
  let v : ActiveKeysBounded g C.order_nonpos_and_gap_encard_eq → C.ring := fun j => ⟨C.f j.1, f_mem_ring5 C _⟩
  let h : Fin k → C.ring := fun a => ⟨C.f (2 * g + a), f_mem_ring5 C _⟩
  have hcoe : ∀ (r : ActiveKeysBounded g C.order_nonpos_and_gap_encard_eq → ℂ) (q : Fin k → ℂ[X]), (∑ j, r j • v j + ∑ a, aeval φ (q a) * h a).1 =
      ∑ j, r j • C.f j.1 + ∑ a, aeval φ.1 (q a) * C.f (2 * g + a) := fun r q => by
    simp only [Subalgebra.coe_add, AddSubmonoidClass.coe_finsetSum, coe_smul4, Subalgebra.coe_mul, coe_aeval2, v, h]
  refine det_eq_const_mul_charpoly (v := v) (h := h) (Q := Q) hb (fun y => ?_) (fun r q e => ?_)
    (fun j => Subtype.ext ((hN j).trans (hcoe _ _).symm)) fun a => Subtype.ext ?_
  · obtain ⟨r, q, e⟩ := exists_low_and_polynomial_expansion hL hC hk φ.2 hm y.2
    exact ⟨r, q, Subtype.ext (e.trans (hcoe r q).symm)⟩
  · exact (low_and_polynomial_eq_zero hL hC hm ((hcoe r q).symm.trans (congrArg Subtype.val e))).1
  · simpa only [AddSubmonoidClass.coe_finsetSum, Subalgebra.coe_mul, coe_aeval2] using hM a

end ArithmeticCore.MilnorWood2.LaurentBasics
