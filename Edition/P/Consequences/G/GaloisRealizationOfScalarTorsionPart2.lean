/- Reading edition
Constructs a Galois number field containing a prescribed algebraic element and realizing a
geometric torsion embedding with scalar Galois action.
-/

module
public import P.Consequences.F.FiniteGaloisFieldContainingFiniteSetPart2

@[expose] public section

namespace ArithmeticResults

open IsDedekindDomain NumberField WeierstrassCurve Module

open Classical in
private noncomputable def pointCoordinates {F : Type} [Field F] {W : WeierstrassCurve F} :
    GeometricPoints W → Finset (AlgebraicClosure F)
  | .zero => ∅
  | .some x y _ => {x, y}

open Classical in
private lemma point_mem_range_of_coordinates_mem {F : Type} [Field F] {W : WeierstrassCurve F}
    (L : IntermediateField F (AlgebraicClosure F)) (T : GeometricPoints W)
    (hT : ∀ x ∈ pointCoordinates T, x ∈ L) : T ∈ (Affine.Point.map (W' := W) L.val).range := by
  rcases T with _ | ⟨x, y, h⟩
  · exact ⟨0, rfl⟩
  have hx : x ∈ L := hT x (by simp [pointCoordinates])
  have hy : y ∈ L := hT y (by simp [pointCoordinates])
  have hL : (W.baseChange L).toAffine.Nonsingular ⟨x, hx⟩ ⟨y, hy⟩ :=
    (Affine.baseChange_nonsingular W L.val.injective _ _).mp h
  exact ⟨.some _ _ hL, rfl⟩

open Classical in
theorem exists_galois_scalar_torsion_model (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F)
    (p : ℕ) [Fact p.Prime] (e : (Fin 2 → ZMod p) →+ GeometricPoints W) (he : Function.Injective e)
    (hs : ∀ σ, ∃ c : ZMod p, ∀ a, galoisAction W σ (e a) = e (c • a)) (u : AlgebraicClosure F) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra F L) (_ : IsGalois F L)
      (ι : L →ₐ[F] AlgebraicClosure F) (uLift : L)
      (eL : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point),
      ι uLift = u ∧ (∀ a, Affine.Point.map (W' := W) ι (eL a) = e a) ∧ Function.Injective eL ∧
      ∀ σ : L ≃ₐ[F] L, ∃ c : ZMod p, c ≠ 0 ∧
        ∀ a, Affine.Point.map (W' := W) (σ : L →ₐ[F] L) (eL a) = eL (c • a) := by
  classical
  obtain ⟨extensionField, hfin, hGalois, hS⟩ := exists_finite_galois_field_containing_finset F
    (insert u (Finset.univ.biUnion fun a ↦ pointCoordinates (e a)))
  have : NumberField extensionField := NumberField.of_module_finite F extensionField
  let _ : DecidableEq extensionField := fun a b ↦ Classical.propDecidable (a = b)
  have hrange : ∀ a, e a ∈ (Affine.Point.map (W' := W) extensionField.val).range := fun a ↦
    point_mem_range_of_coordinates_mem extensionField (e a) fun x hx ↦
      hS x (Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨a, Finset.mem_univ _, hx⟩))
  have hinj : Function.Injective (Affine.Point.map (W' := W) extensionField.val) :=
    Affine.Point.map_injective _
  choose g hg using hrange
  let eL : (Fin 2 → ZMod p) →+ (W.baseChange extensionField).toAffine.Point :=
    { toFun := g
      map_zero' := hinj (by rw [hg, map_zero, map_zero])
      map_add' := fun a b ↦ hinj (by rw [map_add, hg, hg, hg, map_add]) }
  have hMapLift : ∀ a, Affine.Point.map (W' := W) extensionField.val (eL a) = e a := hg
  have heLInjective : Function.Injective eL := fun a b hab ↦ he (by rw [← hMapLift, ← hMapLift, hab])
  refine ⟨extensionField, inferInstance, inferInstance, inferInstance, hGalois, extensionField.val,
    ⟨u, hS u (Finset.mem_insert_self _ _)⟩, eL, rfl, hMapLift, heLInjective, fun σ ↦ ?_⟩
  let τ := σ.liftNormal (AlgebraicClosure F)
  have hτ : (τ : AlgebraicClosure F →ₐ[F] AlgebraicClosure F).comp extensionField.val =
      extensionField.val.comp (σ : extensionField →ₐ[F] extensionField) := by
    ext x
    exact σ.liftNormal_commutes (AlgebraicClosure F) x
  obtain ⟨c, hc⟩ := hs τ
  have key : ∀ a, Affine.Point.map (W' := W) (σ : extensionField →ₐ[F] extensionField) (eL a) = eL (c • a) := fun a ↦
    hinj (by
      rw [Affine.Point.map_map, ← hτ, ← Affine.Point.map_map, hMapLift, hMapLift]
      exact hc a)
  refine ⟨c, fun hc0 ↦ ?_, key⟩
  obtain ⟨a, ha⟩ := exists_ne (0 : Fin 2 → ZMod p)
  have hMapInjective : Function.Injective (Affine.Point.map (W' := W) (σ : extensionField →ₐ[F] extensionField)) :=
    Affine.Point.map_injective _
  exact ha (heLInjective (hMapInjective (by rw [key, hc0, zero_smul, map_zero, map_zero])))

end ArithmeticResults
