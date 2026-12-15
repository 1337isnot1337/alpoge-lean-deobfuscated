/- Reading edition
Transfers a uniform order bound to geometric points whose cyclic subgroup is stable under
the subgroup fixing a finite intermediate field, using its absolute degree.
-/

module
public import P.Consequences.S.SerreUniformityReductionStatements
public import P.Consequences.A.AffinePointMapToEqualCurve

@[expose] public section

namespace ArithmeticResults.DegreeTheory

open ArithmeticResults StatementData NumberField Module Matrix
open scoped MatrixGroups Classical

private theorem map_base_change_algebraic_closure {F : Type} [Field F]
    (F' : IntermediateField F (AlgebraicClosure F)) (W : WeierstrassCurve F)
    (φ : AlgebraicClosure F ≃ₐ[F'] AlgebraicClosure F') :
    (W.baseChange (AlgebraicClosure F)).map (φ : AlgebraicClosure F →+* AlgebraicClosure F') =
      (W.baseChange F').baseChange (AlgebraicClosure F') := by
  simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_map]
  congr 1
  ext x
  simp only [RingHom.coe_comp, Function.comp_apply, RingHom.coe_coe]
  rw [IsScalarTower.algebraMap_apply F F' (AlgebraicClosure F) x]
  exact φ.commutes _

theorem order_le_bound_of_fixing_subgroup {B : ℕ → ℕ} (hB : stableCyclicTorsionBound B) {F : Type} [Field F]
    [NumberField F] {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) (hW : NoComplexMultiplication W)
    (F' : IntermediateField F (AlgebraicClosure F)) [FiniteDimensional F F'] (T : GeometricPoints W)
    (hT : ∀ σ ∈ F'.fixingSubgroup, galoisAction W σ T ∈ AddSubgroup.zmultiples T) {m : ℕ}
    (hm : finrank ℚ F * finrank F F' ≤ m) : addOrderOf T ≤ B m := by
  let : NumberField F' := NumberField.of_module_finite F F'
  have : IsAlgClosure F' (AlgebraicClosure F) := ⟨inferInstance, inferInstance⟩
  let φ : AlgebraicClosure F ≃ₐ[F'] AlgebraicClosure F' :=
    IsAlgClosure.equiv F' (AlgebraicClosure F) (AlgebraicClosure F')
  let W' : WeierstrassCurve F' := W.baseChange F'
  let P : GeometricPoints W →+ GeometricPoints W' :=
    mapAffinePointTo (φ : AlgebraicClosure F →+* AlgebraicClosure F') (map_base_change_algebraic_closure F' W φ)
  have hBaseChangeDeltaNeZero : W'.Δ ≠ 0 := by
    simp only [W', WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
    exact (map_ne_zero _).2 hΔ
  have hW' : NoComplexMultiplication W' := by
    change NoComplexMultiplication (W.map (algebraMap F F'))
    intro τ L hL α hα
    rw [WeierstrassCurve.map_map] at hL
    exact hW (τ.comp (algebraMap F F')) L hL α hα
  have hFinrankLeM : finrank ℚ F' ≤ m := by
    rwa [Module.finrank_mul_finrank ℚ F F'] at hm
  have hact : ∀ τ, galoisAction W' τ (P T) ∈ AddSubgroup.zmultiples (P T) := by
    intro τ
    let σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F :=
      (φ.trans (τ.trans φ.symm)).restrictScalars F
    have hσ : σ ∈ F'.fixingSubgroup := by
      rw [IntermediateField.mem_fixingSubgroup_iff]
      intro x hx
      change φ.symm (τ (φ (algebraMap F' (AlgebraicClosure F) ⟨x, hx⟩))) =
        algebraMap F' (AlgebraicClosure F) ⟨x, hx⟩
      rw [AlgEquiv.commutes, AlgEquiv.commutes, AlgEquiv.commutes]
    have hcomm : ∀ Q, galoisAction W' τ (P Q) = P (galoisAction W σ Q) := by
      rintro (_ | ⟨x, y, h⟩)
      · change galoisAction W' τ (P 0) = P (galoisAction W σ 0)
        simp only [map_zero]
      · obtain ⟨h₁, e₁⟩ := map_affine_point_to_some (φ : AlgebraicClosure F →+* AlgebraicClosure F')
          (map_base_change_algebraic_closure F' W φ) h
        simp only [P, galoisAction, WeierstrassCurve.Affine.Point.map_some, e₁]
        generalize_proofs _ _ _ _ _ h₂
        obtain ⟨_, e₂⟩ := map_affine_point_to_some (φ : AlgebraicClosure F →+* AlgebraicClosure F')
          (map_base_change_algebraic_closure F' W φ) h₂
        rw [e₂, WeierstrassCurve.Affine.Point.some.injEq]
        exact ⟨(φ.apply_symm_apply _).symm, (φ.apply_symm_apply _).symm⟩
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (hT σ hσ)
    exact AddSubgroup.mem_zmultiples_iff.mpr ⟨k, by rw [hcomm, ← hk, map_zsmul]⟩
  have hP := hB F' W' (P T) m hBaseChangeDeltaNeZero hW' hFinrankLeM hact
  rwa [addOrderOf_injective P (map_affine_point_to_injective _ _) T] at hP

end ArithmeticResults.DegreeTheory
