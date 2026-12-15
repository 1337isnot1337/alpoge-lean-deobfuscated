/- Reading edition
Collects frame lemmas for unit determinants and unit diagonals, units congruent to one,
monotone tail sums, transvections as row updates, and a six-transvection factorization of
reciprocal diagonal matrices.
-/

module
public import P.Zeta.T.TeichmullerShearAndPrincipalUnitLaws
public import P.Zeta.D.DiagonalUnitRowInvarianceProof
public import P.Auxiliary.H.HeightModelWeightsAndGramDistances
public import P.Auxiliary.M.MetricConeGramBasics
public import P.PrimeCoordinates.T.TransportedFamilyWeightsAndGramIdentities
public import P.PrimeCoordinates.P.ProjectiveInterpolationClosedCones
public import P.Auxiliary.H.HeightModelAndLocalPointAxiomsPart2
public import P.Auxiliary.C.ConeMetricInnerProductLemmas

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.WittFrameConstruction.WittCoordinates2.WittVectors
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ZetaTheory.WittFrameConstruction
namespace PrincipalDiagonalBaseOfTeichmullerShears
variable {p : ℕ} [Fact p.Prime]

theorem is_frame_of_is_unit_det4 {ρ : Type} [Fintype ρ] [DecidableEq ρ] {M : Matrix ρ ρ (WittRing2 p)}
    (hM : IsUnit M.det) : HasIndependentResidueRows M := by
  have hDetUnit : IsUnit ((WittVector.constantCoeff : WittRing2 p →+* PrimeCoordinates.PrimeFieldClosure p).mapMatrix M).det := by
    rw [← RingHom.map_det]; exact hM.map _
  have key := Matrix.linearIndependent_rows_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).2 hDetUnit)
  unfold HasIndependentResidueRows
  convert key using 1
  funext α l
  simp [Matrix.row, WittVector.constantCoeff_apply]

theorem is_frame_diagonal_of_is_unit {ρ : Type} [Fintype ρ] [DecidableEq ρ] {d : ρ → WittRing2 p} (hd : ∀ r, IsUnit (d r)) :
    HasIndependentResidueRows (Matrix.diagonal d) :=
  is_frame_of_is_unit_det4 (by rw [Matrix.det_diagonal]; exact IsUnit.prod_univ_iff.mpr hd)

theorem is_unit_of_prime_dvd_sub_one {v : WittRing2 p} (hWitness : (p : WittRing2 p) ∣ v - 1) : IsUnit v := by
  apply WittVector.isUnit_of_coeff_zero_ne_zero
  obtain ⟨y, hy⟩ := hWitness
  have h0 : WittVector.constantCoeff (v - 1) = 0 := by
    rw [hy, map_mul, map_natCast, CharP.cast_eq_zero, zero_mul]
  rw [map_sub, map_one, sub_eq_zero, WittVector.constantCoeff_apply] at h0
  rw [h0]; exact one_ne_zero

theorem principal_congruence_subgroup_add_le {n : ℕ} (f : Fin n → ℝ≥0) (m c : ℕ) : level2 f (m + c) ≤ level2 f m := by
  unfold level2
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases h : m + c ≤ (j : ℕ)
  · simp [h, show m ≤ (j : ℕ) by omega]
  · simp [h]

theorem transvection_eq_update_row_one {ρ : Type} [Fintype ρ] [DecidableEq ρ] {x y : ρ} (hxy : x ≠ y) (s : WittRing2 p) :
    Matrix.transvection x y s =
      (1 : Matrix ρ ρ (WittRing2 p)).updateRow x (Pi.single x 1 + s • (Pi.single y 1 : ρ → WittRing2 p)) := by
  refine Matrix.ext fun r l => ?_
  by_cases hr : r = x
  · subst hr
    by_cases hl : l = r
    · subst hl; simp [Matrix.transvection, hxy.symm]
    · by_cases hLEqY : l = y
      · subst hLEqY; simp [Matrix.transvection, hxy]
      · simp [Matrix.transvection, hl, hLEqY, Ne.symm hl, Ne.symm hLEqY]
  · simp [Matrix.transvection, hr, Ne.symm hr]

def unitInversePair {ρ : Type} [DecidableEq ρ] (x y : ρ) (v : (WittRing2 p)ˣ) : ρ → WittRing2 p :=
  fun r => if r = x then (v : WittRing2 p) else if r = y then ((v⁻¹ : (WittRing2 p)ˣ) : WittRing2 p) else 1

theorem diagonal_unit_inverse_pair_eq_transvections {ρ : Type} [Fintype ρ] [DecidableEq ρ] {x y : ρ} (hxy : x ≠ y) (v : (WittRing2 p)ˣ) :
    Matrix.diagonal (unitInversePair x y v) = Matrix.transvection x y (v : WittRing2 p) *
      (Matrix.transvection y x (-((v⁻¹ : (WittRing2 p)ˣ) : WittRing2 p)) * (Matrix.transvection x y (v : WittRing2 p) *
        (Matrix.transvection x y (-1) * (Matrix.transvection y x 1 * Matrix.transvection x y (-1))))) := by
  rw [show Matrix.transvection x y (-1 : WittRing2 p) * (Matrix.transvection y x 1 * Matrix.transvection x y (-1)) =
      Matrix.transvection x y (-1) * (Matrix.transvection y x 1 * (Matrix.transvection x y (-1) * 1)) by rw [mul_one]]
  have hWitness : (v : WittRing2 p) * ((v⁻¹ : (WittRing2 p)ˣ) : WittRing2 p) = 1 := Units.mul_inv v
  refine Matrix.ext fun r l => ?_
  by_cases hrx : r = x
  · rw [hrx]
    simp only [Matrix.transvection_mul_apply_same, Matrix.transvection_mul_apply_of_ne _ _ _ _ hxy,
      Matrix.transvection_mul_apply_of_ne _ _ _ _ hxy.symm, Matrix.one_apply, unitInversePair, Matrix.diagonal_apply]
    by_cases hLEqX : l = x
    · rw [hLEqX]; simp [hxy.symm]
    · by_cases hLEqY : l = y
      · rw [hLEqY]; simp [hxy, hWitness]
      · simp [Ne.symm hLEqX, Ne.symm hLEqY]
  · by_cases hReduced8 : r = y
    · rw [hReduced8]
      simp only [Matrix.transvection_mul_apply_same, Matrix.transvection_mul_apply_of_ne _ _ _ _ hxy,
        Matrix.transvection_mul_apply_of_ne _ _ _ _ hxy.symm, Matrix.one_apply, unitInversePair, Matrix.diagonal_apply]
      by_cases hLEqX : l = x
      · rw [hLEqX]; simp [hxy.symm]
      · by_cases hLEqY : l = y
        · rw [hLEqY]; simp [hxy, hxy.symm]
        · simp [Ne.symm hLEqX, Ne.symm hLEqY]
    · simp only [Matrix.transvection_mul_apply_of_ne _ _ _ _ hrx, Matrix.transvection_mul_apply_of_ne _ _ _ _ hReduced8,
        unitInversePair, Matrix.diagonal_apply, Matrix.one_apply, hrx, hReduced8, ite_false]

end PrincipalDiagonalBaseOfTeichmullerShears
end ZetaTheory.WittFrameConstruction.WittCoordinates2.WittVectors
