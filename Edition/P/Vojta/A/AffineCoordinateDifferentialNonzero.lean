/- Reading edition
Under integrality of the projective line and nonemptiness of the first chart, maps its
function field to ℚ(X0,X1) sending the affine coordinate to X1/X0, and uses the nonzero
differential of X1/X0 there to prove the affine coordinate differential is nonzero.
Note: HomogeneousFractionField is the full fraction ring of ℚ[X0,X1], not the
degree-zero homogeneous fraction field.
-/

module
public import P.Vojta.P.ProjectiveLineStatements

@[expose] public section

namespace ArithmeticCore.V.SchemeSetting2

open AlgebraicGeometry CategoryTheory MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

private def HomogeneousFractionField : Type := FractionRing (MvPolynomial (Fin 2) ℚ)

private noncomputable instance : Field HomogeneousFractionField :=
  inferInstanceAs (Field (FractionRing _))

private noncomputable instance : Algebra (MvPolynomial (Fin 2) ℚ) HomogeneousFractionField :=
  inferInstanceAs (Algebra _ (FractionRing _))

private instance : IsFractionRing (MvPolynomial (Fin 2) ℚ) HomogeneousFractionField :=
  inferInstanceAs (IsFractionRing _ (FractionRing _))

private instance : CharZero HomogeneousFractionField :=
  charZero_of_injective_algebraMap
    (IsFractionRing.injective (MvPolynomial (Fin 2) ℚ) HomogeneousFractionField)

private instance : IsScalarTower ℚ (MvPolynomial (Fin 2) ℚ) HomogeneousFractionField :=
  IsScalarTower.of_algebraMap_eq fun q => by
    rw [eq_ratCast (algebraMap ℚ HomogeneousFractionField), ← RingHom.comp_apply, eq_ratCast]

private instance : Algebra.FormallyEtale (MvPolynomial (Fin 2) ℚ) HomogeneousFractionField :=
  Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors _)

private theorem differential_coord_ratio_ne_zero :
    KaehlerDifferential.D ℚ HomogeneousFractionField
      (algebraMap (MvPolynomial (Fin 2) ℚ) HomogeneousFractionField (X 1) /
        algebraMap (MvPolynomial (Fin 2) ℚ) HomogeneousFractionField (X 0)) ≠ 0 := by
  set S := MvPolynomial (Fin 2) ℚ
  set L := HomogeneousFractionField
  let b := (KaehlerDifferential.isBaseChange_of_formallyEtale ℚ S L).basis
    (KaehlerDifferential.mvPolynomialBasis ℚ (Fin 2))
  have hb : ∀ i, b i = KaehlerDifferential.D ℚ L (algebraMap S L (X i)) := fun i => by
    rw [IsBaseChange.basis_apply, KaehlerDifferential.mvPolynomialBasis_apply,
      KaehlerDifferential.map_D]
  have h0 : algebraMap S L (X 0) ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ (IsFractionRing.injective S L)]
    exact X_ne_zero 0
  intro hD
  have h1 : algebraMap S L (X 1) =
      (algebraMap S L (X 1) / algebraMap S L (X 0)) * algebraMap S L (X 0) :=
    (div_mul_cancel₀ _ h0).symm
  have key : b 1 = (algebraMap S L (X 1) / algebraMap S L (X 0)) • b 0 := by
    rw [hb 1, hb 0, h1, Derivation.leibniz, ← h1, hD, smul_zero, add_zero]
  have := congr_arg (fun v => b.repr v 1) key
  simp at this

private theorem exists_injective_away_coord_ratio :
    ∃ ψ : HomogeneousLocalization.Away gradedPieces (X 0) →+* HomogeneousFractionField,
      Function.Injective ψ ∧
      ψ (HomogeneousLocalization.Away.mk gradedPieces (X_mem_degree_one 0) 1 (X 1)
          (by simpa using X_mem_degree_one 1)) =
        algebraMap (MvPolynomial (Fin 2) ℚ) HomogeneousFractionField (X 1) /
          algebraMap (MvPolynomial (Fin 2) ℚ) HomogeneousFractionField (X 0) := by
  set S := MvPolynomial (Fin 2) ℚ
  set L := HomogeneousFractionField
  have hinj : Function.Injective (algebraMap S L) := IsFractionRing.injective S L
  have h0 : algebraMap S L (X 0) ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ hinj]
    exact X_ne_zero 0
  have hunit : ∀ s : Submonoid.powers (X 0 : S), IsUnit (algebraMap S L s) := by
    rintro ⟨_, n, rfl⟩
    rw [isUnit_iff_ne_zero, map_pow]
    exact pow_ne_zero _ h0
  let φ : Localization.Away (X 0 : S) →+* L :=
    IsLocalization.lift (S := Localization.Away (X 0 : S)) hunit
  have hφ : Function.Injective φ := by
    refine (IsLocalization.lift_injective_iff (M := Submonoid.powers (X 0 : S))
      (S := Localization.Away (X 0 : S)) (hg := hunit)).mpr fun x y => ?_
    constructor
    · intro h
      rw [← IsLocalization.lift_eq (S := Localization.Away (X 0 : S)) hunit x, h,
        IsLocalization.lift_eq (S := Localization.Away (X 0 : S)) hunit y]
    · intro h
      rw [hinj h]
  refine ⟨φ.comp (algebraMap (HomogeneousLocalization.Away gradedPieces (X 0))
    (Localization.Away (X 0 : S))), fun a c h => HomogeneousLocalization.val_injective _ (hφ h), ?_⟩
  rw [RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply,
    HomogeneousLocalization.Away.val_mk, Localization.mk_eq_mk', IsLocalization.lift_mk'_spec]
  simp only [pow_one]
  rw [mul_div_cancel₀ _ h0]

private theorem exists_functionField_coord_ratio_map [IsIntegral projectiveLine]
    [Nonempty (chartOpen 0)] :
    ∃ ι : projectiveLine.functionField →+* HomogeneousFractionField,
      ι affineCoordinate =
        algebraMap (MvPolynomial (Fin 2) ℚ) HomogeneousFractionField (X 1) /
          algebraMap (MvPolynomial (Fin 2) ℚ) HomogeneousFractionField (X 0) := by
  obtain ⟨ψ, hψ, hPsiSpec⟩ := exists_injective_away_coord_ratio
  have hU : IsAffineOpen (chartOpen 0) :=
    Proj.isAffineOpen_basicOpen gradedPieces (X 0) (X_mem_degree_one 0) one_pos
  let _ := functionField_isFractionRing_of_isAffineOpen projectiveLine (chartOpen 0) hU
  let e := (Proj.basicOpenIsoAway gradedPieces (X 0) (X_mem_degree_one 0)
    one_pos).commRingCatIsoToRingEquiv
  refine ⟨IsFractionRing.lift (A := Γ(projectiveLine, chartOpen 0))
    (g := ψ.comp e.symm.toRingHom) (hψ.comp e.symm.injective), ?_⟩
  rw [← hPsiSpec]
  change IsFractionRing.lift _ (algebraMap Γ(projectiveLine, chartOpen 0)
    projectiveLine.functionField (e (HomogeneousLocalization.Away.mk gradedPieces
      (X_mem_degree_one 0) 1 (X 1) (by simpa using X_mem_degree_one 1)))) = _
  rw [IsFractionRing.lift_algebraMap, RingHom.comp_apply]
  exact congr_arg ψ (e.symm_apply_apply _)

theorem affine_coord_differential_ne_zero : affineCoordDifferentialNonzero := by
  intro _ _
  let := functionFieldAlgebra2
  obtain ⟨ι, hι⟩ := exists_functionField_coord_ratio_map
  let : Algebra projectiveLine.functionField HomogeneousFractionField := ι.toAlgebra
  have : IsScalarTower ℚ projectiveLine.functionField HomogeneousFractionField :=
    IsScalarTower.of_algebraMap_eq fun q => DFunLike.congr_fun (RingHom.ext_rat _
      ((algebraMap projectiveLine.functionField HomogeneousFractionField).comp
        (algebraMap ℚ projectiveLine.functionField))) q
  intro hD
  apply differential_coord_ratio_ne_zero
  rw [← hι]
  have := KaehlerDifferential.map_D ℚ ℚ projectiveLine.functionField HomogeneousFractionField
    affineCoordinate
  rw [hD, map_zero] at this
  exact this.symm

end ArithmeticCore.V.SchemeSetting2
