/- Reading edition
Factors the partially scaled shear matrix as a translation matrix times a diagonal matrix,
proves it is a frame for unit scalars, and equates the corresponding frame combinations.
-/

module
public import P.Zeta.G.GradingEventualProperties
public import P.Zeta.S.ShellPointTriangularInvariance
public import P.Zeta.W.WittOrbitLineSpecifications
public import P.Zeta.C.CumulativeTorusProducts
public import P.Zeta.P.PascalShiftMatrixAlgebra
public import P.CoordinateModels.R.RestrictedCoordinateForms
public import P.PrimeCoordinates.D.DigitReductionAndAdaptedBases

@[expose] public section

open MeasureTheory Filter
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.ProjectiveLineShells.TranslationTorus
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone Matrix ZetaTheory.WittFrameConstruction ZetaTheory.ProjectiveLineShells

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} (S : Scheme2 D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} (ι : ℕ ↪ ℕ) {Ω : FiniteRankModel.{0} (PrimeFieldClosure p)} {X : TorusOrbits m Ω (logInner p (indicatorWeight U) (indicatorWeight U))}
  {φ : Ω.toSubmoduleModel.Hom W.M.toSubmoduleModel} (hφ : FiniteRankModel.PreservesDim φ)

theorem basis_coords_nondegenerate (m r : ℕ) : Uniform2 (fun ω (α : Fin (r + 1)) => coordForm ι (basisVector (α : ℕ) : LevelVector p m) ω) := by
  have h := coord_forms_nondegenerate (p := p) (ι := ι) (1 : LinearGroup p m) (r + 1)
  have e : (fun ω (l : Fin (r + 1)) => coordForm ι (PrimeCoordinates.survives (1 : LinearGroup p m) l) ω) =
      fun ω (α : Fin (r + 1)) => coordForm ι (basisVector (α : ℕ) : LevelVector p m) ω := by
    funext ω l
    rw [NatPrimes.unit_generator_basis_vector]
  rwa [e] at h

theorem is_frame_of_is_unit_det3 {n : ℕ} {w : Matrix (Fin n) (Fin n) (WittRing2 p)} (h : IsUnit w.det) :
    HasIndependentResidueRows w := by
  have e : (w.map (WittVector.constantCoeff : WittRing2 p →+* PrimeFieldClosure p)).det = WittVector.constantCoeff w.det :=
    (RingHom.map_det _ _).symm
  have hu : IsUnit (w.map (WittVector.constantCoeff : WittRing2 p →+* PrimeFieldClosure p)) := by
    rw [Matrix.isUnit_iff_isUnit_det, e]
    exact h.map _
  exact Matrix.linearIndependent_rows_iff_isUnit.2 hu

theorem scaled_shear_eq_translation_mul_diag (t : WittRing2 p) (j : ℕ) :
    scaledShearMatrix r t j = pascalShiftMatrix r (1 : WittRing2 p) *
      Matrix.diagonal (fun l : Fin (r + 1) => if (l : ℕ) < j then t ^ (l : ℕ) else 1) := by
  ext i l
  simp only [scaledShearMatrix, Matrix.of_apply, Matrix.mul_diagonal]
  split_ifs <;> ring

theorem scaled_shear_is_frame {t : WittRing2 p} (ht : IsUnit t) (j : ℕ) : HasIndependentResidueRows (scaledShearMatrix r t j) := by
  refine is_frame_of_is_unit_det3 ?_
  rw [scaled_shear_eq_translation_mul_diag, Matrix.det_mul, det_binomial_matrix, one_mul, Matrix.det_diagonal]
  refine Finset.prod_induction _ IsUnit (fun a b ha hb => ha.mul hb) isUnit_one fun l _ => ?_
  split_ifs
  · exact ht.pow _
  · exact isUnit_one

theorem frame_comb_scaled_shear_eq_translation {ξ : WittMatrixFiltrationFamily W (m + 1)} (hξ : IsLawfulSchemeCombination S U lam m ξ) {t : WittRing2 p} (ht : IsUnit t)
    (a : Fin (r + 1) × Fin (m + 1) → ℝ≥0) :
    ξ (fun l : Fin (r + 1) => coordForm ι (basisVector (l : ℕ) : LevelVector p m)) (scaledShearMatrix r t (r + 1)) a = ξ (fun l : Fin (r + 1) => coordForm ι (basisVector (l : ℕ) : LevelVector p m)) (pascalShiftMatrix r t) a := by
  have hw : scaledShearMatrix r t (r + 1) = Matrix.of fun (α l : Fin (r + 1)) => t ^ (α : ℕ) * pascalShiftMatrix r t α l := by
    ext i l
    simp only [scaledShearMatrix, Matrix.of_apply, pascalShiftMatrix, if_pos l.2, one_pow, mul_one]
    by_cases hIL : (i : ℕ) ≤ l
    · have e : t ^ (l : ℕ) = t ^ (i : ℕ) * t ^ ((l : ℕ) - i) := by rw [← pow_add, Nat.add_sub_cancel' hIL]
      rw [e]
      ring
    · simp [Nat.choose_eq_zero_of_lt (show (l : ℕ) < i by omega)]
  rw [hw]
  exact hξ.2.unit _ _ a (fun α => t ^ (α : ℕ)) (basis_coords_nondegenerate ι m r)
    (is_frame_of_is_unit_det3 (by rw [det_binomial_matrix]; exact isUnit_one)) fun α => ht.pow _

end ZetaTheory.ProjectiveLineShells.TranslationTorus
