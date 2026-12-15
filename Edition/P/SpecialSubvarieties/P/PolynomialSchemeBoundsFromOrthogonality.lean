/- Reading edition
Uses two components of joint orthogonality to bound a witness polynomially in the field
degree and parameter for every scheme and establish existence of such a scheme.
-/

import P.SpecialSubvarieties.A.AnalyticInputObligationDischarge

theorem FinitenessBranchBridge.scheme_bound_of_orthogonality (h : AnalyticNumberTheoryInputs.OrthogonalToBoth) (S : PureShimura2.Scheme2) : PureShimura2.uniformKernelLevelBound S := FinitenessBranchBridge.flag_branch_scheme ⟨h.finite_coord_valuations_below_one, h.ch⟩ S
theorem FinitenessBranchBridge.exists_scheme_bound_of_orthogonality (h : AnalyticNumberTheoryInputs.OrthogonalToBoth) : ∃ S, PureShimura2.uniformKernelLevelBound S :=
  Nonempty.elim (FinitenessBranchBridge.rank_structure ⟨h.finite_coord_valuations_below_one, h.ch⟩) fun S => ⟨S, FinitenessBranchBridge.scheme_bound_of_orthogonality h S⟩
