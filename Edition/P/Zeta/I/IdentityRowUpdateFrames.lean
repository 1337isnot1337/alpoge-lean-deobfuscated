/- Reading edition
Shows that replacing one row of the identity matrix by a vector with unit diagonal entry
yields a frame whose frame combination equals the identity one for row constant weights.
-/

module
public import P.Zeta.S.ShellPointTriangularInvariance
public import P.Zeta.S.ScaledConeTelescoping
public import P.Zeta.W.WittOrbitLineSpecifications
public import P.ZeroEstimates.S.SingleCoordinateLayeredDigitSumProperties
public import P.Zeta.P.PrincipalUnitDiagonalReduction

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.ProjectiveLineShells.IdentityRowUpdate
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone Matrix ZetaTheory.WittFrameConstruction

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} (S : Scheme2 D)

variable {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} {ξ : WittMatrixFiltrationFamily W (m + 1)} {Z : Fin (r + 1) → SampleDomain → ZMod (p ^ (m + 1))}

theorem sum_smul_identity_rows (u : Fin (r + 1) → WittRing2 p) :
    ∑ k, u k • (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (WittRing2 p)) k = u := by
  funext l
  simp [Finset.sum_apply, Matrix.one_apply]

theorem update_row_identity_is_frame (i : Fin (r + 1)) (u : Fin (r + 1) → WittRing2 p) (hu : u i = 1) :
    HasIndependentResidueRows ((1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (WittRing2 p)).updateRow i u) := by
  apply ZetaTheory.WittFrameConstruction.WittCoordinates2.WittVectors.PrincipalDiagonalBaseOfTeichmullerShears.is_frame_of_is_unit_det4
  have h := Matrix.det_updateRow_sum (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (WittRing2 p)) i u
  rw [sum_smul_identity_rows] at h
  rw [h, hu, Matrix.det_one, one_smul]
  exact isUnit_one

theorem frame_comb_update_row_identity (hξ : IsLawfulSchemeCombination S U lam m ξ) (hDataZ : Uniform2 fun ω α => Z α ω) (i : Fin (r + 1))
    (v : Fin (r + 1) → WittRing2 p) (hWitness : v i = 1) (a : Fin (r + 1) × Fin (m + 1) → ℝ≥0)
    (ha : ∀ l j, a (l, j) = a (i, j)) :
    ξ Z ((1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (WittRing2 p)).updateRow i v) a = ξ Z 1 a ∧
      HasIndependentResidueRows ((1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (WittRing2 p)).updateRow i v) := by
  have key : ∀ s : Finset (Fin (r + 1)), i ∉ s →
      ξ Z ((1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (WittRing2 p)).updateRow i ((1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (WittRing2 p)) i + ∑ γ ∈ s, v γ • (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (WittRing2 p)) γ)) a = ξ Z 1 a := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _
      simp [Matrix.updateRow_eq_self]
    | @insert γ s hγs ih =>
      intro hi
      have hGammaNeI : γ ≠ i := fun h => hi (h ▸ Finset.mem_insert_self γ s)
      have his : i ∉ s := fun h => hi (Finset.mem_insert_of_mem h)
      obtain ⟨M, hM⟩ : ∃ M, M = (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (WittRing2 p)).updateRow i ((1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (WittRing2 p)) i + ∑ γ ∈ s, v γ • (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (WittRing2 p)) γ) := ⟨_, rfl⟩
      have hframe : HasIndependentResidueRows M := by
        rw [hM]
        refine update_row_identity_is_frame i _ ?_
        simp [Finset.sum_apply, Matrix.one_apply, his]
      have hRowsEq : (fun j => a (γ, j)) = fun j => a (i, j) := funext (ha γ)
      have hFrameStep := hξ.2.shearMatrix Z M a i γ 0 (v γ) hGammaNeI.symm hDataZ hframe (fun m => by simp only [hRowsEq, add_zero, le_refl])
      have hUpdateRow : (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (WittRing2 p)).updateRow i ((1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (WittRing2 p)) i + ∑ x ∈ insert γ s, v x • (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (WittRing2 p)) x) =
          M.updateRow i (M i + ((p : WittRing2 p) ^ 0 * v γ) • M γ) := by
        rw [hM, Matrix.updateRow_idem, Matrix.updateRow_self, Matrix.updateRow_ne hGammaNeI,
          Finset.sum_insert hγs, pow_zero, one_mul]
        congr 1
        abel
      have h2 : ξ Z M a = ξ Z 1 a := by
        rw [hM]
        exact ih his
      rw [hUpdateRow]
      exact hFrameStep.trans h2
  have hv' : (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (WittRing2 p)) i + ∑ γ ∈ Finset.univ.erase i, v γ • (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (WittRing2 p)) γ = v := by
    conv_rhs => rw [← sum_smul_identity_rows v]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hWitness, one_smul]
  refine ⟨?_, update_row_identity_is_frame i v hWitness⟩
  rw [← hv']
  exact key _ (by simp)

end ZetaTheory.ProjectiveLineShells.IdentityRowUpdate
