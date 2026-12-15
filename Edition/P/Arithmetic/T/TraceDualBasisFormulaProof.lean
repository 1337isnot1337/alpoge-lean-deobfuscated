/- Reading edition
Proves that for a separable primitive element θ, f′(θ)·y expands in powers of θ with
coefficients given by traces of y times coefficients of the minimal polynomial quotient.
-/

module
public import P.Arithmetic.T.TraceAndReductionStatements

@[expose] public section

open Polynomial

namespace ArithmeticCore.UniformSelection.ExplicitInequalities2

theorem trace_dual_basis_formula : TraceDualBasisFormula := by
  intro K L _ _ _ _ _ θ hθ y
  have hint : IsIntegral K θ := Algebra.IsIntegral.isIntegral θ
  have hadj : Algebra.adjoin K {θ} = ⊤ := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic, hθ]
    exact IntermediateField.top_toSubalgebra
  set pb := PowerBasis.ofAdjoinEqTop hint hadj
  have hgen : pb.gen = θ := PowerBasis.ofAdjoinEqTop_gen hint hadj
  have hdim : pb.dim = Module.finrank K L := pb.finrank.symm
  have hd : aeval θ (derivative (minpoly K θ)) ≠ 0 :=
    (Algebra.IsSeparable.isSeparable K θ).aeval_derivative_ne_zero (minpoly.aeval K θ)
  set z := aeval θ (derivative (minpoly K θ)) * y with hz
  have hReprTrace : ∀ i : Fin pb.dim, pb.basis.repr z i =
      Algebra.trace K L (y * (minpolyDiv K θ).coeff i) := by
    intro i
    have h := Module.Basis.traceDual_repr_apply pb.basis.traceDual z i
    rw [Module.Basis.traceDual_traceDual] at h
    rw [h, Algebra.traceForm_apply, Module.Basis.traceDual_powerBasis_eq, hgen, hz]
    congr 1
    field_simp
  have key := pb.basis.sum_repr z
  rw [← key, ← hdim, ← Fin.sum_univ_eq_sum_range
    (fun i => algebraMap K L (Algebra.trace K L (y * (minpolyDiv K θ).coeff i)) * θ ^ i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hReprTrace, Algebra.smul_def, PowerBasis.coe_basis, hgen]

end ArithmeticCore.UniformSelection.ExplicitInequalities2
