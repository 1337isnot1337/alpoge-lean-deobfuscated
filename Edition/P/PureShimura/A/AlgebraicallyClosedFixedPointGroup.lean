/- Reading edition
Shows over algebraically closed fields that Lie automorphisms fixing designated vectors
lie in the group, and combines growth algebra inputs for an analytic function field
statement.
-/

import P.PureShimura.A.AutomorphismGroupAsPolynomialStabilizer
import P.PureShimura.C.ChevalleyGroupBruhatDecomposition

set_option autoImplicit false
noncomputable section
namespace PureShimura2.LatticeModel.Reduction25
open Matrix

theorem fixed_points_in_group_alg_closed : matrixSubring2.FixedVectorStabilizerInGroup := fun _ _ _ σ => by
  obtain ⟨c, -, c1⟩ := σ.std_properties
  refine ⟨c, fun k _ _ ok ψ a f => ?_⟩
  obtain ⟨γ, δ⟩ := c1 c le_rfl _ ok.unit'
  obtain ⟨h, d, hd, h0, -, d2⟩ := γ.reg2
  refine FiniteGrowthAlgebra.T_le_G (δ.tor a.2 a.1.exists_right_inv.choose_spec (fun i j t => ?_) fun _ => trivial)
  have e := congrFun₂ (a.2 h) i j
  rw [f h h0, hd, mul_diagonal, diagonal_mul, mul_comm, eq_comm, ← sub_eq_zero, ← sub_mul] at e
  exact (d2 i j (sub_ne_zero.1 t)).mul_right_eq_zero.1 e
theorem analytic_function_field_of_inputs (hR : FiniteGrowthAlgebra.BoundedSeminormKernelGenerators) (hB : FiniteGrowthAlgebra.boundedCommonFieldExtension) (hFiniteness4 : FiniteGrowthAlgebra.BruhatDecomposition) (hA : FiniteGrowthAlgebra.domainAutomorphismProperties) (hI : FiniteGrowthAlgebra.InvariantsSeparateCartanOrbits) : matrixSubring2.existsInvariantPolynomials := matrixSubring2.algebraic_group_main_assembly hR hB hFiniteness4 hA hI fixed_points_in_group_alg_closed

end PureShimura2.LatticeModel.Reduction25
