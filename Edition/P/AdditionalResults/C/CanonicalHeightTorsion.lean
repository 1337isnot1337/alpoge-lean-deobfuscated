/- Reading edition
Combines seven hypotheses, including growth estimates and a finiteness condition, to
establish the torsion condition for canonical heights.
-/

import P.Heights.T.TransportOfThetaUniformizations
set_option autoImplicit false

open CategoryTheory CanonicalHeights2.P.ThetaCoordinateProperties in
theorem CanonicalHeights2.P.tor (slot_degree_growth_bounds : CanonicalHeights2.TowerGrowthBounds) (mod : CanonicalHeights2.DefiningMatrixHeightBound) (is_galois_of_algebraic_alg_closed : CanonicalHeights2.GaloisActionOnDomainPoints) (vr : CanonicalHeights2.AbelianVarietyOfProjectiveGroup) (exists_period_and_coordinate_data : CanonicalHeights2.CoordinateRankEmbeddingExists) (fin : CanonicalHeights2.ThetaTorsionAndClosedSubgroupBounds) (projective_chart_result_of_embedding : CanonicalHeights2.EmbeddingCoordinateProperties) : CanonicalHeights2.ConditionalRationalTorsionBound := by
  intro co ι T D _ _ _ k R β x ξ τ M hFieldData
  have : NumberField k := @NumberField.mk k _ _ M.fd
  obtain ⟨A, c, θ, h, Λ, u, H, ϑ, f⟩ := CanonicalHeights2.P.ThetaUniformizationTransport.coord3 mod is_galois_of_algebraic_alg_closed vr exists_period_and_coordinate_data M (IsAlgClosed.lift (R := ℚ) (S := CanonicalHeights2.Q) (M := ℂ)).toRingHom
  have d : A.dim ≤ R := cellsFromWires ((fin _ _ _ _ _ _ _ _ _ f).2.ge.trans (hFieldData.2 2 two_pos))
  have t := (co R _ k ⟨@Grp.mk _ _ _ A.toOver A.grp, A.proper, A.integral⟩ ⟨@Grp.mk _ _ _ A.toOver A.grp, A.proper, A.integral⟩ le_rfl d d).2.2.2.2.1.2
  simp only [isOfFinOrder_iff_pow_eq_one] at t
  have r : 2 ≤ R := by have := M.le; omega
  have a : ack 6 (R + 9) ≤ CanonicalHeights2.slotDegree 8 (ack 6 (CanonicalHeights2.slotDegree 9 R)) :=
    (ack_le_ack le_rfl ((Nat.add_le_add_left (by omega) R).trans (slot_degree_growth_bounds.2.1 9 R))).trans ((Nat.le_add_right _ _).trans (slot_degree_growth_bounds.2.1 8 _))
  exact ((count2 (θ.toAddMonoidHom.comp (CanonicalHeights2.up A)) (θ.injective.comp (projective_chart_result_of_embedding k A _ c).2.1) h).trans t).trans (Nat.cast_le.2
    (mul_pow_le_two_mul_pow_of_factorial_le ((r.trans (Nat.le_add_right R 9)).trans (lt_ack_right 6 _).le) ((slot_degree_growth_bounds.2.2.1 8 _ _ a).trans (slot_degree_growth_bounds.2.2.2.2.2 6 R (by omega) r).2) Module.finrank_pos))
