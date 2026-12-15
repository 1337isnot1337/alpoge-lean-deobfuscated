/- Reading edition
Computes the complex codimension of a polynomial span as the degree of its nonzero
coordinate determinant relative to a polynomial basis.
-/

import P.GeometricBounds.P.PolynomialMatrixCokernelRank
import P.GeometricBounds.F.FiberEvaluationMatricesAndDeterminants

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.LaurentBasics
open Genus2

variable {A : Subalgebra ℂ ℂ⸨X⸩} {γ k d : ℕ} {φ f : A} {b : Fin k → A} {u : WeightedPlaneAndMonicCoefficients k d}

theorem IsPolyBasis.rank_quotient_poly_span_eq_det_degree (hb : IsPolyBasis φ b) {h : Fin k → A} {M : Matrix (Fin k) (Fin k) ℂ[X]}
    (hM : ∀ a, h a = ∑ a', aeval φ (M a a') * b a') (hDetNe54 : M.det ≠ 0) (N : Submodule ℂ A)
    (hN : ∀ y, y ∈ N ↔ ∃ q : Fin k → ℂ[X], y = ∑ a, aeval φ (q a) * h a) :
    Module.rank ℂ (A ⧸ N) = M.det.natDegree := by
  let L : (Fin k → ℂ[X]) →ₗ[ℂ] A :=
    { toFun := fun q => ∑ a, aeval φ (q a) * b a
      map_add' := fun q q' => by simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c q => by
        simp only [Pi.smul_apply, map_smul, smul_mul_assoc, RingHom.id_apply, Finset.smul_sum] }
  let e : (Fin k → ℂ[X]) ≃ₗ[ℂ] A :=
    LinearEquiv.ofBijective L ⟨fun _ _ => hb.basis_coeffs_injective, fun y => (hb y).exists.imp fun _ h => h.symm⟩
  have hL : ∀ q, e (M.vecMulLinear q) = ∑ a, aeval φ (q a) * h a := fun q => by
    change ∑ a, aeval φ (∑ a', q a' * M a' a) * b a = _
    simp only [hM, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  have hRangeMapEq : ((LinearMap.range M.vecMulLinear).restrictScalars ℂ).map (e : (Fin k → ℂ[X]) →ₗ[ℂ] A) = N := by
    ext y
    rw [hN]
    exact ⟨fun ⟨_, ⟨q, hq⟩, hy⟩ => ⟨q, by rw [← hL, hq]; exact hy.symm⟩,
      fun ⟨q, hq⟩ => ⟨_, ⟨q, rfl⟩, (hL q).trans hq.symm⟩⟩
  rw [← rank_coker_vecMul_eq_det_natDegree M hDetNe54, ← (Submodule.Quotient.equiv _ _ e hRangeMapEq).rank_eq,
    (Submodule.Quotient.restrictScalarsEquiv ℂ _).rank_eq]

end ArithmeticCore.MilnorWood2.LaurentBasics
