/- Reading edition
Combines the coupling laws, height and prime laws and an auxiliary hypothesis bundle to
establish the full conjunction of symmetrization laws.
-/

import P.ExplicitBounds.D.DoublingIterationBounds
import P.ExplicitBounds.I.IndependentApproxLemmas
import P.ExplicitBounds.N.NearFixedClosureLaws

namespace ArithBounds.Symmetrization

theorem symmetrization_laws_hold (hV : CouplingLaws) (hW : HeightPrimeLaws) (hR :
    TowerApproximation2.generalApproximationStatements) : SymmetrizationLaws :=
  ⟨swap_indep_law, indep_dist_equal, exists_orthogonal_renaming, doubling_step hR, numerical_error_bound hR, near_indep_mono,
    exists_indep_mod_approx hV, near_indep_of_approx hW, near_fixed_pullback hV, near_fixed_add hR, near_fixed_smul, near_fixed_of_dist,
    near_fixed_mono hW, near_fixed_comp⟩

end ArithBounds.Symmetrization
