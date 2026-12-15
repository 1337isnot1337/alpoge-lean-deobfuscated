/- Reading edition
Derives the uniform bounded decomposition statement for degree-bounded closed sets in
finitely many coordinates by specializing the general decomposition result.
-/

import P.AdditionalResults.U.UniformBoundsDeductionPipeline
import P.AdditionalResults.U.UniformIrreducibleDecomposition
import P.AdditionalResults.U.UniformEliminationDegreeBounds
import P.AdditionalResults.U.UniformSpecializationDegreeWitnesses

set_option autoImplicit false
namespace UniformBounds2.BoundedDecomposition
open MvPolynomial

theorem bounded_irreducible_decomposition_statement : UniformBounds2.UniformIrredComponents := by
  intro k _ _ _ N δ
  obtain ⟨B, hB⟩ := comp (k := k) (ι := Fin N) (Diophantine3.UniformElimination.pow_bound_le_counting_bound Diophantine3.SpecializationDegreeWitnesses.finite_specialization_test) δ
  refine ⟨B, ?_⟩
  rintro Z ⟨T, hT, e⟩
  obtain ⟨𝒵, h1, h2, h3⟩ := hB Z fun x hx => e.ge fun A hA => hx A (hT A hA) fun y hy => e.le hy A hA
  refine ⟨𝒵, h1, h2, fun W hW => ⟨⟨⟨{A | ∀ y ∈ W, eval y A = 0}, Set.Subset.antisymm (fun x hx => ⟨h2.le ⟨W, hW, hx⟩, fun A hA => hA x hx⟩)
    fun x hx => (h3 W hW).2 x fun A _ hA => hx.2 A hA⟩, (h3 W hW).1⟩, {A | A.totalDegree ≤ B ∧ ∀ y ∈ W, eval y A = 0}, fun A hA => hA.1,
    Set.Subset.antisymm (fun x hx A hA => hA.2 x hx) fun x hx => (h3 W hW).2 x fun A a b => hx A ⟨a, b⟩⟩⟩

end UniformBounds2.BoundedDecomposition
