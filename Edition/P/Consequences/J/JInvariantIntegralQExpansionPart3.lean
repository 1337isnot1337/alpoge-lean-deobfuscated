/- Reading edition
Packages the modular j-invariant's integral q-expansion with leading coefficient 1 and
holomorphicity into the project's integral expansion specification.
-/

module
public import P.Consequences.F.FrickeFunctionStatementsDuplicatePart2
public import P.AdditionalResults.I.IntegralJInvariantQExpansion

@[expose] public section

namespace ArithmeticResults

open UpperHalfPlane Real Complex Filter Topology
open scoped MatrixGroups

theorem j_integral_expansion : jIntegralExpansion := by
  obtain ⟨c, hc0, -, hc⟩ := ModularForm.exists_integral_q_times_j_expansion
  refine ⟨c, hc0, ?_, fun τ => ?_⟩
  · exact ((ModularFormClass.holo ModularForm.E₄).pow 3).div CuspForm.discriminant.holo'
      ModularForm.discriminant_ne_zero
  · simpa [pow_one, modularJ, ModularForm.jInvariant] using hc τ

end ArithmeticResults
