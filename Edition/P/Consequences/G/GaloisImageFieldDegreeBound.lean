/- Reading edition
Compares Galois actions on base-changed curve points through field isomorphisms and
multiplies degrees in a field tower, deriving a degree-bounded field over which Galois
acts through a restricted matrix set.
-/

module
public import P.Consequences.U.UniformizationAndGaloisStatements

@[expose] public section

namespace ArithmeticResults.EllipticTorsionTheory.AnalyticTorsion

open StatementData Module Matrix WeierstrassCurve
open scoped Classical

variable {F : Type} [Field F]

private lemma point_some_congr3 {K : Type} [Field K] {C : WeierstrassCurve K} {x y x' y' : K}
    (h : C.toAffine.Nonsingular x y) (h' : C.toAffine.Nonsingular x' y') (hx : x = x') (hy : y = y') :
    Affine.Point.some x y h = Affine.Point.some x' y' h' := by
  subst hx hy
  rfl

private lemma galois_map_point_relation [Algebra F AlgebraicNumbers2] (W : WeierstrassCurve F)
    (σ : AlgebraicNumbers2 ≃ₐ[ℚ] AlgebraicNumbers2) (sigmaAlg2 : AlgebraicNumbers2 ≃ₐ[F] AlgebraicNumbers2) (hσ : ∀ x, sigmaAlg2 x = σ x)
    (P : (W.baseChange AlgebraicNumbers2).toAffine.Point) :
    GaloisPointRelated σ P (Affine.Point.map (W' := W) (sigmaAlg2 : AlgebraicNumbers2 →ₐ[F] AlgebraicNumbers2) P) := by
  rcases P with _ | ⟨x, y, hxy⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · rw [Affine.Point.map_some]
    have H := (Affine.baseChange_nonsingular (W := W.toAffine)
      (f := (sigmaAlg2 : AlgebraicNumbers2 →ₐ[F] AlgebraicNumbers2)) sigmaAlg2.injective x y).mpr hxy
    exact Or.inr ⟨x, y, hxy, by simpa [hσ] using H, rfl, point_some_congr3 _ _ (by simp [hσ]) (by simp [hσ])⟩

private lemma point_map_alg_equiv {K L : Type} [Field K] [Field L] [Algebra F K] [Algebra F L]
    (W : WeierstrassCurve F) (τ : K ≃ₐ[F] L) (P : (W.baseChange K).toAffine.Point) :
    Affine.Point.map (W' := W) (τ.symm : L →ₐ[F] K) (Affine.Point.map (W' := W) (τ : K →ₐ[F] L) P) =
      P := by
  rcases P with _ | ⟨x, y, hxy⟩
  · rfl
  · exact point_some_congr3 _ _ (by simp) (by simp)

private lemma map_point_conj_comp {K L : Type} [Field K] [Field L] [Algebra F K] [Algebra F L]
    (W : WeierstrassCurve F) (τ : K ≃ₐ[F] L) (σ₀ : K ≃ₐ[F] K) (sigmaAlg2 : L ≃ₐ[F] L)
    (h : ((τ : K →ₐ[F] L).comp (σ₀ : K →ₐ[F] K)).comp (τ.symm : L →ₐ[F] K) = sigmaAlg2)
    (P : (W.baseChange L).toAffine.Point) :
    Affine.Point.map (W' := W) (τ : K →ₐ[F] L) (Affine.Point.map (W' := W) (σ₀ : K →ₐ[F] K)
      (Affine.Point.map (W' := W) (τ.symm : L →ₐ[F] K) P)) =
      Affine.Point.map (W' := W) (sigmaAlg2 : L →ₐ[F] L) P := by
  rw [Affine.Point.map_map, Affine.Point.map_map, h]

private lemma finrank_tower_restrict_scalars [NumberField F] [Algebra F AlgebraicNumbers2]
    [IsScalarTower ℚ F AlgebraicNumbers2] (L : IntermediateField F AlgebraicNumbers2) [FiniteDimensional F L] :
    FiniteDimensional ℚ (L.restrictScalars ℚ) ∧
      finrank ℚ (L.restrictScalars ℚ) = finrank ℚ F * finrank F L := by
  let φ : L.restrictScalars ℚ ≃ₗ[ℚ] L :=
    { toFun := fun x => ⟨x.1, x.2⟩
      invFun := fun x => ⟨x.1, x.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have : FiniteDimensional ℚ L := Module.Finite.trans F L
  exact ⟨φ.symm.finiteDimensional, φ.finrank_eq.trans (Module.finrank_mul_finrank ℚ F L).symm⟩

theorem galois_image_field_bound_holds : GaloisImageFieldBoundFromHyp := by
  intro hInvariant F _ _ ι W p _ e hp he hSpan hPowLe
  let _ : Algebra F AlgebraicNumbers2 := ι.toAlgebra
  have : IsScalarTower ℚ F AlgebraicNumbers2 := IsScalarTower.of_algebraMap_eq fun q => by simp
  have : Algebra.IsAlgebraic F AlgebraicNumbers2 :=
    Algebra.IsAlgebraic.extendScalars (algebraMap ℚ F).injective
  have : IsAlgClosure F AlgebraicNumbers2 := ⟨IsAlgClosure.isAlgClosed ℚ, inferInstance⟩
  let τ : AlgebraicClosure F ≃ₐ[F] AlgebraicNumbers2 := IsAlgClosure.equiv F _ _
  let geometricPointMap : (W.map ι).toAffine.Point →+ GeometricPoints W :=
    Affine.Point.map (W' := W) (τ.symm : AlgebraicNumbers2 →ₐ[F] AlgebraicClosure F)
  let toA : GeometricPoints W →+ (W.map ι).toAffine.Point :=
    Affine.Point.map (W' := W) (τ : AlgebraicClosure F →ₐ[F] AlgebraicNumbers2)
  have hto : ∀ P : (W.map ι).toAffine.Point, toA (geometricPointMap P) = P := point_map_alg_equiv W τ.symm
  have hLeftInv : ∀ P, geometricPointMap (toA P) = P := point_map_alg_equiv W τ
  let e₀ : (Fin 2 → ZMod p) →+ GeometricPoints W := geometricPointMap.comp e
  have htBound5 : IsTorsionBasis W p e₀ := by
    refine ⟨(Affine.Point.map_injective _).comp he, fun T hT => ?_⟩
    obtain ⟨a, ha⟩ := hSpan (toA T) (by rw [← map_nsmul, hT, map_zero])
    exact ⟨a, show geometricPointMap (e a) = T by rw [ha, hLeftInv]⟩
  obtain ⟨K₀, A, hfd, hdeg, hA, hact⟩ := hInvariant F W p e₀ hp htBound5 hPowLe
  let L : IntermediateField F AlgebraicNumbers2 := K₀.map (τ : AlgebraicClosure F →ₐ[F] AlgebraicNumbers2)
  have hLK : finrank F L = finrank F K₀ :=
    (IntermediateField.equivMap K₀ (τ : AlgebraicClosure F →ₐ[F] AlgebraicNumbers2)).toLinearEquiv.finrank_eq.symm
  have : FiniteDimensional F L :=
    (IntermediateField.equivMap K₀ (τ : AlgebraicClosure F →ₐ[F] AlgebraicNumbers2)).toLinearEquiv.finiteDimensional
  obtain ⟨hFieldAux18, hrk⟩ := finrank_tower_restrict_scalars L
  have hmem : ∀ x ∈ K₀, τ x ∈ L.restrictScalars ℚ := fun x hx =>
    (IntermediateField.mem_restrictScalars ℚ).mpr ⟨x, hx, rfl⟩
  have hι : ∀ t, ι t ∈ L.restrictScalars ℚ := fun t => by
    have h := hmem _ (K₀.algebraMap_mem t)
    rwa [AlgEquiv.commutes] at h
  refine ⟨L.restrictScalars ℚ, A, hι, hFieldAux18, ?_, hA, fun σ hσ => ?_⟩
  · rw [hrk, hLK, mul_comm]
    exact Nat.mul_le_mul_right _ hdeg
  rw [IntermediateField.mem_fixingSubgroup_iff] at hσ
  let sigmaAlg2 : AlgebraicNumbers2 ≃ₐ[F] AlgebraicNumbers2 :=
    AlgEquiv.ofRingEquiv (f := σ.toRingEquiv) fun t => hσ _ (hι t)
  let σ₀ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F := (τ.trans sigmaAlg2).trans τ.symm
  have hSigmaZero : σ₀ ∈ K₀.fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    have : sigmaAlg2 (τ x) = τ x := hσ _ (hmem x hx)
    simp [σ₀, this]
  obtain ⟨g, hgA, hgu, hg⟩ := hact σ₀ hSigmaZero
  refine ⟨g, hgA, hgu, fun a => ?_⟩
  have h1 : toA (galoisAction W σ₀ (geometricPointMap (e a))) = e (a ᵥ* g) := by
    rw [show galoisAction W σ₀ (geometricPointMap (e a)) = e₀ (a ᵥ* g) from hg a]
    exact hto _
  have hcomp : ((τ : AlgebraicClosure F →ₐ[F] AlgebraicNumbers2).comp
      (σ₀ : AlgebraicClosure F →ₐ[F] AlgebraicClosure F)).comp (τ.symm : AlgebraicNumbers2 →ₐ[F] AlgebraicClosure F) =
        (sigmaAlg2 : AlgebraicNumbers2 →ₐ[F] AlgebraicNumbers2) := AlgHom.ext fun x => by simp [σ₀]
  have h2 : toA (galoisAction W σ₀ (geometricPointMap (e a))) =
      Affine.Point.map (W' := W) (sigmaAlg2 : AlgebraicNumbers2 →ₐ[F] AlgebraicNumbers2) (e a) :=
    map_point_conj_comp W τ σ₀ sigmaAlg2 hcomp (e a)
  rw [← h1, h2]
  exact galois_map_point_relation W σ sigmaAlg2 (fun _ => rfl) (e a)

end ArithmeticResults.EllipticTorsionTheory.AnalyticTorsion
