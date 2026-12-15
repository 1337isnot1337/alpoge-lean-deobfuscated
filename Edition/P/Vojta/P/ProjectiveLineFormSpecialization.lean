/- Reading edition
Shows that the projective coordinates and the two rational differential forms both
specialize to the pair (1,x) when the affine parameter has residue x.
-/

module
public import P.Vojta.P.ProjectiveLineAbcReductionStatements
public import P.Vojta.P.ProjectiveLineAffineCoordinateNonzero
public import P.Vojta.A.AffineCoordinateDifferentialNonzero

@[expose] public section

namespace ArithmeticCore.V.SchemeSetting2

open AlgebraicGeometry SmoothProjModel

attribute [-instance] SmoothProjModel.instCharZeroFunctionField

private lemma smul_exterior_of_dim_one {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {n : ℕ} (hn : n = 1) (c : R) (u : M) :
    c • exteriorPower.ιMulti R n (fun _ : Fin n => u) =
      exteriorPower.ιMulti R n (fun _ : Fin n => c • u) := by
  subst hn
  apply (exteriorPower.oneEquiv R M).injective
  simp [exteriorPower.oneEquiv_ιMulti]

private lemma exterior_ne_zero_of_dim_one {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {n : ℕ} (hn : n = 1) {u : M} (hu : u ≠ 0) :
    exteriorPower.ιMulti R n (fun _ : Fin n => u) ≠ 0 := by
  subst hn
  intro h
  apply hu
  simpa [exteriorPower.oneEquiv_ιMulti] using congrArg (exteriorPower.oneEquiv R M) h

theorem line_coordinates_and_forms_evaluation : LineCoordinatesAndFormsEvaluation := by
  intro F _ _ P s x hs hx
  have hLineNe : (lineParameter : projectiveLineModel.K) ≠ 0 := affine_coord_ne_zero
  have hD : KaehlerDifferential.D ℚ projectiveLineModel.K lineParameter ≠ 0 :=
    affine_coord_differential_ne_zero
  have hLineSubNe : (lineParameter : projectiveLineModel.K) - 1 ≠ 0 := by
    intro h
    apply hD
    rw [sub_eq_zero.mp h]
    exact Derivation.map_one_eq_zero _
  have hCoord : ∀ i, (![1, x] : Fin 2 → F) i =
      P.iso ((projectiveLineModel.X.residue P.pt).hom
        ((![1, s] : Fin 2 → projectiveLineModel.X.presheaf.stalk P.pt) i)) := by
    intro i
    fin_cases i
    · simp
    · simp [hx]
  have hunit : ∃ i, IsUnit ((![1, s] : Fin 2 → projectiveLineModel.X.presheaf.stalk P.pt) i) :=
    ⟨0, by simp⟩
  constructor
  · have hc : ∀ i : Fin 2, lineCoordinates i =
        algebraMap (projectiveLineModel.X.presheaf.stalk P.pt) projectiveLineModel.K
          ((![1, s] : Fin 2 → projectiveLineModel.X.presheaf.stalk P.pt) i) •
            (1 : projectiveLineModel.K) := by
      intro i
      fin_cases i
      · simp only [lineCoordinates, Fin.zero_eta, Matrix.cons_val_zero, map_one, one_smul]
        rfl
      · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul,
          mul_one]
        rw [hs]
        rfl
    exact ⟨1, ![1, s], one_ne_zero, hc, hunit, hCoord⟩
  · have hw : lineForms 0 ≠ 0 := by
      simp only [lineForms, Matrix.cons_val_zero]
      exact exterior_ne_zero_of_dim_one rfl (smul_ne_zero (inv_ne_zero (mul_ne_zero hLineNe hLineSubNe)) hD)
    refine ⟨lineForms 0, ![1, s], hw, ?_, hunit, hCoord⟩
    intro i
    fin_cases i
    · simp
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [hs]
      simp only [lineForms, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      rw [smul_exterior_of_dim_one (n := projectiveLineModel.dim) rfl, smul_smul]
      congr 3
      field_simp

end ArithmeticCore.V.SchemeSetting2
