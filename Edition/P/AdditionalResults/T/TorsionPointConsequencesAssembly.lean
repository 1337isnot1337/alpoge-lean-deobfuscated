/- Reading edition
Combines shared and relational consequences for torsion points with joint and common
inputs, numerical bounds, and an auxiliary hypothesis to obtain the required conclusion.
-/

import P.Heights.T.ThetaUniformizationAndHeightStatements
import P.Heights.C.ComplexDescentAndTraceBounds
import P.Heights.B.BoundedTraceEndomorphismGenerators
import P.Heights.I.IntegralMatricesInPeriodCoordinates
set_option autoImplicit false

open CanonicalHeights2.P.PeriodEndomorphisms Matrix Module in
theorem CanonicalHeights2.P.consequence_of_torsion_point_inputs (level_four_theta_of_hermitian_lifts : CanonicalHeights2.ThetaGaloisLawOnTorsion) (sharedConsequence2 : TorsionPoints2.kernelBoundTransfer) (minimalSpanBound : TorsionPoints2.MinimalSubspaceSpanBound) (consequence_of_common_and_shared : TorsionPoints2.SiegelProjectionStatement) (jointInput3 : TorsionPoints2.ReducedFormGeneratorBound) (adj : TorsionPoints2.IntegralAdjointsAndTraceNondegeneracy)
    (nm : TorsionPoints2.NumericalBounds) : CanonicalHeights2.BoundedPeriodEndomorphismGeneration := by
  intro h e W c ε θ hWeight k fd lv y hy hl
  obtain ⟨a, rfl⟩ := exists_matrix_of_preserves_lattice y hl
  rcases h with _ | n
  · rw [Subsingleton.elim (integralMatrixAction a) 0]
    exact zero_mem _
  obtain ⟨R, sc, hb⟩ := nm.2.2 n
  have q := (k.equivMap e.toRatAlgHom).toLinearEquiv
  have s : W ∈ Siegel2.siegelProof (n + 1) := hWeight.sg
  have le : n + 1 ≤ 32 * (n + 1) ^ 2 := (Nat.le_self_pow two_ne_zero _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos 31))
  have g := gen sharedConsequence2 minimalSpanBound consequence_of_common_and_shared jointInput3 adj nm (R := R) ⟨sc.1, fun h' l => sc.2 h' (l.trans le)⟩ q.finiteDimensional
    (overHomOfComp hWeight k fun s N n0 => (lv s N n0).imp fun U u =>
      ⟨u.1, fun a ha => (level_four_theta_of_hermitian_lifts _ e W c ε θ hWeight k lv).2 s N U a n0 u.1 u.2.1 ha⟩) a (mul_eq_smul_one_of_reverse s hy)
  rw [← q.finrank_eq] at g
  have d0 : 0 < finrank ℚ k := finrank_pos
  have hC : TorsionPoints2.scale2 99 R (finrank ℚ k) ≤ (2 * finrank ℚ k) ^ ack 7 (n + 1) :=
    (hb _ d0).trans (discriminant_estimates_le_bound 5 n _ (Nat.le_add_right 3 2) d0)
  generalize TorsionPoints2.scale2 99 R (finrank ℚ k) = X at g hC
  generalize (2 * finrank ℚ k) ^ ack 7 (n + 1) = C at hC ⊢
  refine (AddSubgroup.closure_le (AddSubgroup.comap integralMatrixActionHom (AddSubgroup.closure
    {y' | CanonicalHeights2.IsIsogenyBounded W W C y' ∧ ∀ l ∈ Torsion5.intLattice _, y' l ∈ Torsion5.intLattice _}))).2
    (fun b hb => AddSubgroup.mem_comap.2 (AddSubgroup.subset_closure ⟨?_, integral_matrix_preserves_lattice b⟩)) g
  obtain ⟨N, hN⟩ := exists_complex_matrix_of_commute (TorsionPoints2.P.SymplecticLift.period_mul_complex_structure s) (period_matrix_real_injective s) period_matrix_mul_inclusion hb.1
  have pd := ((Siegel2.complex_structure_properties _).1 W s).2.2.1
  refine ⟨N, joint_consequence_of_inputs s hb.1 hN fun x => (normalize_to_quadric pd (gram_pullback_eq_symplectic_product s hb.1) x).trans (mul_le_mul_of_nonneg_right ?_ ?_)⟩
  · have t := hb.2.trans (Nat.cast_le.2 hC)
    generalize J (Fin (n + 1)) ℤ * (bᵀ * -J (Fin (n + 1)) ℤ * b) = M at t
    have : (TorsionPoints2.intMatrixCast4 ℝ M).trace = (M.trace : ℤ) := by simp only [trace, diag, map_apply, Int.cast_sum]
    rw [this]
    exact_mod_cast t
  · simpa using pd.posSemidef.dotProduct_mulVec_nonneg x
