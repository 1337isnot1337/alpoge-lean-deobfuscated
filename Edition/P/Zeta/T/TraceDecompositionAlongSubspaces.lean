/- Reading edition
Decomposes the trace of a finite dimensional complex endomorphism into the traces of its
restriction to an invariant subspace and its induced quotient map.
-/

module

public import P.Zeta.R.RegularActionAndFixedSubspaces
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.LinearAlgebra.Dimension.Constructions

@[expose] public section

namespace ZetaTheory.ZetaQuotients

theorem trace_eq_restrict_add_quotient {X : Type*} [AddCommGroup X] [Module ℂ X]
    [FiniteDimensional ℂ X] (f : X →ₗ[ℂ] X) (U : Submodule ℂ X) (hU : ∀ x ∈ U, f x ∈ U) :
    LinearMap.trace ℂ X f =
      LinearMap.trace ℂ U (f.restrict hU) + LinearMap.trace ℂ (X ⧸ U) (U.mapQ U f hU) := by
  classical
  let basisU := Module.Free.chooseBasis ℂ U
  let bQ := Module.Free.chooseBasis ℂ (X ⧸ U)
  let b := basisU.sumQuot bQ
  rw [LinearMap.trace_eq_matrix_trace ℂ b, LinearMap.trace_eq_matrix_trace ℂ basisU,
    LinearMap.trace_eq_matrix_trace ℂ bQ]
  simp only [Matrix.trace, Matrix.diag, Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    have hi : f (basisU i : X) ∈ U := hU _ (basisU i).2
    simp only [LinearMap.toMatrix_apply, b, Module.Basis.sumQuot_inl]
    rw [Module.Basis.sumQuot_repr_inl_of_mem _ _ _ hi]
    rfl
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp only [LinearMap.toMatrix_apply, b, Module.Basis.sumQuot_repr_inr]
    rw [← Module.Basis.sumQuot_inr basisU bQ j, Submodule.mapQ_apply]
    rfl

end ZetaTheory.ZetaQuotients
