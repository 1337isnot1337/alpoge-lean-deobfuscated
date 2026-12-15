/- Reading edition
Combines lattice map compatibility and canonical height estimates with the right
intermediate consequence to derive a further canonical height statement.
-/

import P.Heights.T.ThetaEmbeddingsAndSmallPointBounds
import P.Heights.H.HermitianFormRigidityOnLattices
set_option autoImplicit false

open CanonicalHeights2 AbelianVarietyArithmetic ThetaArithmetic.T Transcendence.K Torsion5 Jacobian2 diagonalEqualizer diagonalEqualizer.stepFiber in
theorem CanonicalHeights2.P.height_consequence_of_right_step (lattice_maps_and_height_additivity : CanonicalHeights2.ThetaPullbackAndHeightAdditivity) (theta_height_consequence_of_comparison : CanonicalHeights2.ThetaCanonicalHeightApproximation) (sub : CanonicalHeights2.DensePeriodSubspaceIsTop) : CanonicalHeights2.FormEqualityOfHeightsOnDenseSubgroup := by
  intro g I G _ _ e Λ u H ϑ x f W ρ I' _ H' z Γ b s d st hSt q
  have hScheme : Scheme2 e Λ u H x := ⟨ϑ, f.hTheta30, f.ne, f.val⟩
  obtain ⟨exWitness, t, n, -⟩ := s.ex
  exact HermitianFormRigidity.reduction_main (R := fun K a => ∃ (J : Type) (_ : Fintype J) (y : G → J → Q), Scheme2 e Λ u K y ∧ a = canonicalHeight3 (ht ∘ y)) f.base f.hTheta30.hHerm2 t.hHerm2
    (fun ⟨J, _, y, p, v⟩ ⟨J', _, y', p', v'⟩ => v.trans (((lattice_maps_and_height_additivity.2 g G e Λ u f.base J J' _ _ y y' p p').2.1 rfl).trans v'.symm))
    (fun ⟨J, _, y, p, v⟩ ⟨J', _, y', p', v'⟩ => ⟨_, inferInstance, _, (lattice_maps_and_height_additivity.2 g G e Λ u f.base J J' _ _ y y' p p').1,
      (congrArg₂ _ v v').trans (funext fun a => ((lattice_maps_and_height_additivity.2 g G e Λ u f.base J J' _ _ y y' p p').2.2 a).symm)⟩)
    ⟨I, inferInstance, x, hScheme, rfl⟩ ⟨I', inferInstance, z, s, rfl⟩ (theta_height_consequence_of_comparison g G e Λ u f.base I H x hScheme).1.2
    (fun N m => (lattice_maps_and_height_additivity.1 g I G e Λ u H ϑ x f g I G e Λ u H ϑ x f rfl N m).imp fun k w => ⟨w.1, I, inferInstance, x ∘ k, w.2, HermitianFormRigidity.height_transform_comp_add_hom _ k⟩)
    (HermitianFormRigidity.exists_lattice_map_mul_eq_sixteen_smul b.localShiftPoint b.form fun _ a _ c => HermitianFormRigidity.int t (n 0) a c) st hSt q
    fun U m m0 r w => sub g G e Λ u f.base I H ϑ x U m f.hTheta30 f.ne f.val f.inj m0 r fun c k p v => d c k p fun a o => v a (w a o)
