/- Reading edition
Combines a variation estimate with several auxiliary results to establish the stated
conclusion of the finiteness branch.
-/

import P.SpecialSubvarieties.F.FinitenessBranchFromSchemeExistence
import P.SpecialSubvarieties.F.FinitenessStatementAssembly

theorem ZilberPinkAssembly2.finiteness_branch_of_auxiliary_results : PureShimura2.QuotientClosure :=
  PureShimura2.FiniteCoords.finiteness_step_of_nonempty_scheme ZilberPinkAssembly2.norm_sq_variation_bounds (ZilberPinkAssembly2.degree_structure_data ⟨⟩) (ZilberPinkAssembly2.atom_side_factor ⟨⟩) (ZilberPinkAssembly2.aux_generator_finiteness_frame ⟨⟩) (ZilberPinkAssembly2.rank_structure ⟨⟩)
