/- Reading edition
Factors Witt vector units into Teichmüller representatives and principal units, shows
principal-unit diagonal scaling preserves frames, and proves unit row invariance from the
diagonal transport laws.
-/

module

public import P.Zeta.T.TransportConsequenceStatements
public import P.PrimeCoordinates.T.TransportedFamilyWeightsAndGramIdentities

@[expose] public section

open scoped NNReal
noncomputable section
namespace ZetaTheory.WittFrameConstruction.WittCoordinates2.WittVectors
open AuxiliaryTheory ZetaTheory.WittFrameConstruction

namespace UnitRowScalingOfDiagonalBase

variable {p : ℕ} [Fact p.Prime]

theorem prime_dvd_of_coeff_zero_eq_zero2 {x : WittRing2 p} (hx : x.coeff 0 = 0) : (p : WittRing2 p) ∣ x := by
  have hXKer : x ∈ RingHom.ker (WittVector.constantCoeff : WittRing2 p →+* PrimeCoordinates.PrimeFieldClosure p) := by
    rw [RingHom.mem_ker, WittVector.constantCoeff_apply, hx]
  rwa [WittVector.ker_constantCoeff, Ideal.mem_span_singleton] at hXKer

def constantCoeffUnit {u : WittRing2 p} (hu : IsUnit u) : (PrimeCoordinates.PrimeFieldClosure p)ˣ :=
  (hu.map (WittVector.constantCoeff : WittRing2 p →+* PrimeCoordinates.PrimeFieldClosure p)).unit

theorem coe_constant_coeff_unit {u : WittRing2 p} (hu : IsUnit u) : (constantCoeffUnit hu : PrimeCoordinates.PrimeFieldClosure p) = u.coeff 0 := by
  simp [constantCoeffUnit, WittVector.constantCoeff_apply]

def normalizeWittUnit {u : WittRing2 p} (hu : IsUnit u) : WittRing2 p :=
  WittVector.teichmuller p (((constantCoeffUnit hu)⁻¹ : (PrimeCoordinates.PrimeFieldClosure p)ˣ) : PrimeCoordinates.PrimeFieldClosure p) * u

theorem teichmuller_mul_principal_unit_part {u : WittRing2 p} (hu : IsUnit u) :
    WittVector.teichmuller p (constantCoeffUnit hu : PrimeCoordinates.PrimeFieldClosure p) * normalizeWittUnit hu = u := by
  rw [normalizeWittUnit, ← mul_assoc, ← map_mul, Units.mul_inv, map_one, one_mul]

theorem principal_unit_part_coeff_zero {u : WittRing2 p} (hu : IsUnit u) : (normalizeWittUnit hu).coeff 0 = 1 := by
  rw [← WittVector.constantCoeff_apply, normalizeWittUnit, map_mul, WittVector.constantCoeff_apply,
    WittVector.teichmuller_coeff_zero, WittVector.constantCoeff_apply, ← coe_constant_coeff_unit hu, Units.inv_mul]

theorem prime_dvd_principal_unit_part_sub_one {u : WittRing2 p} (hu : IsUnit u) : (p : WittRing2 p) ∣ normalizeWittUnit hu - 1 := by
  apply prime_dvd_of_coeff_zero_eq_zero2
  rw [← WittVector.constantCoeff_apply, map_sub, map_one, WittVector.constantCoeff_apply, principal_unit_part_coeff_zero, sub_self]

theorem is_unit_principal_unit_part {u : WittRing2 p} (hu : IsUnit u) : IsUnit (normalizeWittUnit hu) :=
  ((constantCoeffUnit hu)⁻¹.isUnit.map (WittVector.teichmuller p)).mul hu

theorem is_frame_diagonal_mul_of_coeff_zero_eq_one {A σ : Type} [DecidableEq σ] [Fintype σ] {v : σ → WittRing2 p}
    (hWitness : ∀ α, (v α).coeff 0 = 1) {w : Matrix σ A (WittRing2 p)} (hw : HasIndependentResidueRows w) : HasIndependentResidueRows (Matrix.diagonal v * w) := by
  have hrows : (fun α l => ((Matrix.diagonal v * w) α l).coeff 0) = fun α l => (w α l).coeff 0 := by
    funext α l
    rw [Matrix.diagonal_mul, ← WittVector.constantCoeff_apply, map_mul, WittVector.constantCoeff_apply, hWitness, one_mul,
      WittVector.constantCoeff_apply]
  unfold HasIndependentResidueRows
  rw [hrows]
  exact hw

end UnitRowScalingOfDiagonalBase

open UnitRowScalingOfDiagonalBase in
theorem unit_row_scaling_of_diagonal_base : UnitRowScalingOfDiagonalBase := by
  intro hNLe hVectorCard hExtensionAux hAux p _ _ W n ζ ξ κ hn hp2 hex hTorsion hT A σ _ _ _ Z w a u fibreInterpInt hw hu
  classical
  set t : σ → (PrimeCoordinates.PrimeFieldClosure p)ˣ := fun α => constantCoeffUnit (hu α)
  set v : σ → WittRing2 p := fun α => normalizeWittUnit (hu α)
  have hMatrixFactor : (Matrix.of fun α l => u α * w α l) =
      Matrix.diagonal (fun α => WittVector.teichmuller p (t α : PrimeCoordinates.PrimeFieldClosure p)) * (Matrix.diagonal v * w) := by
    ext α l
    rw [Matrix.of_apply, Matrix.diagonal_mul, Matrix.diagonal_mul, ← mul_assoc, teichmuller_mul_principal_unit_part]
  have hTeichDetUnit : IsUnit (Matrix.diagonal fun α => WittVector.teichmuller p (t α : PrimeCoordinates.PrimeFieldClosure p)).det := by
    rw [Matrix.det_diagonal]
    exact IsUnit.prod_univ_iff.mpr fun α => (t α).isUnit.map (WittVector.teichmuller p)
  have hVDetUnit : IsUnit (Matrix.diagonal v).det := by
    rw [Matrix.det_diagonal]
    exact IsUnit.prod_univ_iff.mpr fun α => is_unit_principal_unit_part (hu α)
  rw [hMatrixFactor, hVectorCard hNLe p W n ζ ξ κ hn hp2 hex hTorsion hT _ a hTeichDetUnit
      (fun E hE => hExtensionAux hNLe p W n ζ ξ κ hn hp2 hex hTorsion hT E a t hE) Z _ fibreInterpInt
      (is_frame_diagonal_mul_of_coeff_zero_eq_one (fun α => principal_unit_part_coeff_zero (hu α)) hw),
    hVectorCard hNLe p W n ζ ξ κ hn hp2 hex hTorsion hT _ a hVDetUnit
      (fun E hE => hAux hNLe p W n ζ ξ κ hn hp2 hex hTorsion hT E a v hE fun α => prime_dvd_principal_unit_part_sub_one (hu α)) Z w fibreInterpInt hw]

end ZetaTheory.WittFrameConstruction.WittCoordinates2.WittVectors
