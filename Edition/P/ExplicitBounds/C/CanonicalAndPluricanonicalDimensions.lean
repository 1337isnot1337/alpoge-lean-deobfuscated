/- Reading edition
Shows that a separating element defines a canonical divisor of degree 2g − 2 and computes
pluricanonical dimensions for genus and exponent at least two.
-/

import P.ExplicitBounds.R.ResidueSumLinearFunctional

section

noncomputable section

open coordinateData.V IntermediateField
open scoped WithZero

namespace ArithBounds.FunctionFields2

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [hasGraphSizeBound k F]

theorem differential_divisor_is_canonical {x : F} (hx : isSeparatingParameter k x) : IsCanonicalDivisor (differentialDivisor k x) := by
  obtain ⟨ω, hω, -⟩ := exists_residue_sum_differential hx
  exact hω.is_canonical_divisor

theorem canonical_degree_and_dimension {x : F} (hx : isSeparatingParameter k x) :
    (differentialDivisor k x).degree = 2 * (genus2 k F : ℤ) - 2 ∧ divisorSpaceDimension (differentialDivisor k x) = genus2 k F :=
  (differential_divisor_is_canonical hx).indexWeight

theorem pluricanonical_finrank {x : F} (hx : isSeparatingParameter k x) {n : ℕ} (hn : 2 ≤ n) (hg : 2 ≤ genus2 k F) :
    (Module.finrank k (pluricanonicalSpace k x n) : ℤ) = (2 * n - 1) * ((genus2 k F : ℤ) - 1) := by
  obtain ⟨hXSpec, -⟩ := canonical_degree_and_dimension hx
  have hIntSmulSpec := differential_divisor_is_canonical hx ((n : ℤ) • differentialDivisor k x)
  have hsub : differentialDivisor k x - (n : ℤ) • differentialDivisor k x = (1 - (n : ℤ)) • differentialDivisor k x := by
    rw [sub_smul, one_smul]
  have hneg : (differentialDivisor k x - (n : ℤ) • differentialDivisor k x).degree < 0 := by
    rw [hsub, map_zsmul, hXSpec, smul_eq_mul]
    have h1 : (1 : ℤ) - n < 0 := by omega
    have h2 : (0 : ℤ) < 2 * (genus2 k F : ℤ) - 2 := by omega
    nlinarith
  have hSubSmulVanish : divisorSpaceDimension (differentialDivisor k x - (n : ℤ) • differentialDivisor k x) = 0 := by
    rw [divisorSpaceDimension, riemann_roch_eq_bot_of_degree_neg hneg, finrank_bot]
  rw [hSubSmulVanish, map_zsmul, hXSpec, smul_eq_mul] at hIntSmulSpec
  change (divisorSpaceDimension ((n : ℤ) • differentialDivisor k x) : ℤ) = _
  push_cast at hIntSmulSpec
  linear_combination hIntSmulSpec

end ArithBounds.FunctionFields2

end

end
