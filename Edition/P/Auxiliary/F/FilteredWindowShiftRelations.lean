/- Reading edition
Defines filtered windows as images of sigma tensors under symmetric power matrices, shows
they depend only on the first chart row, and relates consecutive window sizes through
shift matrices.
-/

module
public import P.Auxiliary.S.SymmetricPowerMatricesAndFrobeniusShifts
public import P.Auxiliary.C.CoordinateFiltrationsAndIntegerSteps
import P.Auxiliary.G.GradedFamilySaturationByLinearProducts
import P.Auxiliary.T.TriangularMatricesPreserveTensorFlags

@[expose] public section

open Polynomial
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone
namespace LocalModels
namespace BoundedSubmoduleSystem
open SubmoduleModel SubmoduleModel.Sub
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} {g g' : Matrix (Fin 2) (Fin 2) K} {X X' : ℕ → M.Sub Unit}

def filteredWindow (g : Matrix (Fin 2) (Fin 2) K) (X : ℕ → M.Sub Unit) (e : ℕ) : M.Sub (Fin e) :=
  (productSub fun j : Fin e => X j).map (symPowMatrix g e)

theorem map_symPow_eq_comap_inv (hg : g.det ≠ 0) {e : ℕ} (A : M.Sub (Fin e)) :
    A.map (symPowMatrix g e) = A.comap2 (symPowMatrix g⁻¹ e) := by
  refine SubmoduleModel.Sub.map_eq_comap_of_inverse ?_ ?_ A <;> simp [← symPowMatrix_mul, hg, symPowMatrix_one]

theorem symPowFamily_top (hg : g.det ≠ 0) (hX : ∀ j, X j = ⊤) (e : ℕ) : filteredWindow g X e = ⊤ := by
  simp only [filteredWindow, hX, sigmaTensor_top, map_symPow_eq_comap_inv hg, SubmoduleModel.Sub.comap_top2]

private theorem symPowMatrix_eq_zero_of_lt {u : Matrix (Fin 2) (Fin 2) K} (hu : u 0 1 = 0) {e : ℕ} {i j : Fin e} (h : i < j) :
    symPowMatrix u e i j = 0 := by
  show (linearForm u 0 ^ (j : ℕ) * linearForm u 1 ^ (e - 1 - j)).coeff i = 0
  refine Polynomial.X_pow_dvd_iff.1 (dvd_mul_of_dvd_left ?_ _) i h
  simp [linearForm, hu, mul_pow]

private theorem symPowFamily_le_of_row_smul (hg : g.det ≠ 0) {c : K} (h : g' 0 = c • g 0) (hX : Monotone X) (e : ℕ) :
    filteredWindow g' X e ≤ filteredWindow g X e := by
  have hu := isUnit_iff_ne_zero.2 hg
  have hUpperRightZero : (g' * g⁻¹) 0 1 = 0 := by
    rw [Matrix.mul_apply]
    simp_rw [h, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, ← Matrix.mul_apply,
      Matrix.mul_nonsing_inv _ hu]
    simp
  rw [filteredWindow, filteredWindow, ← Matrix.nonsing_inv_mul_cancel_right g g' hu, symPowMatrix_mul, ← SubmoduleModel.Sub.map_map2]
  exact SubmoduleModel.Sub.map_mono2 _ (map_sigmaTensor_le_of_lowerTriangular (fun a b hab => hX hab) fun i j hij => symPowMatrix_eq_zero_of_lt hUpperRightZero hij)

theorem symPowFamily_eq_of_row_smul (hg : g.det ≠ 0) (hg' : g'.det ≠ 0) {c : K} (h : g' 0 = c • g 0) (hX : Monotone X) (e : ℕ) :
    filteredWindow g' X e = filteredWindow g X e := by
  have hc : c ≠ 0 := by
    rintro rfl
    exact hg' (Matrix.det_eq_zero_of_row_eq_zero 0 fun k => by simp [h])
  refine le_antisymm (symPowFamily_le_of_row_smul hg h hX e) (symPowFamily_le_of_row_smul hg' (c := c⁻¹) ?_ hX e)
  rw [h, smul_smul, inv_mul_cancel₀ hc, one_smul]

private theorem shiftMatrix_action_cons_zero {e : ℕ} (y : Fin e → M.W) : act2 M.W (shiftMatrix (1 : K) 0 e) y = Fin.cons 0 y := by
  funext k
  refine Fin.cases ?_ (fun j => ?_) k <;> simp [arithmeticAction_apply, shiftMatrix, Fin.val_inj]
  exact Finset.sum_eq_zero fun i _ => by split_ifs <;> simp_all

private theorem shiftMatrix_action_snoc_zero {e : ℕ} (y : Fin e → M.W) : act2 M.W (shiftMatrix (0 : K) 1 e) y = Fin.snoc y 0 := by
  funext k
  refine Fin.lastCases ?_ (fun j => ?_) k <;>
    simp [arithmeticAction_apply, shiftMatrix, Fin.val_inj, fun i : Fin e => i.isLt.ne']

private theorem sigmaTensor_cons_bot (h₀ : X' 0 = ⊥) (h : ∀ j, X' (j + 1) = X j) (e : ℕ) :
    (productSub fun j : Fin (e + 1) => X' j) = (productSub fun j : Fin e => X j).map (shiftMatrix 1 0 e) := by
  ext x
  rw [SubmoduleModel.Sub.mem_map2, mem_sigmaTensor_iff]
  simp_rw [shiftMatrix_action_cons_zero]
  constructor
  · intro hx
    have h0 : x 0 = 0 := congrFun (by simpa [h₀] using hx 0) ()
    refine ⟨Fin.tail x, (mem_sigmaTensor_iff _ _).2 fun j => by simpa [h, Fin.tail] using hx j.succ, ?_⟩
    rw [← h0, Fin.cons_self_tail]
  · rintro ⟨y, hy, rfl⟩ j
    refine Fin.cases ?_ (fun j => ?_) j
    · simp [h₀]
      rfl
    · simpa [h] using (mem_sigmaTensor_iff _ _).1 hy j

private theorem comap_sigmaTensor_snoc_zero (X : ℕ → M.Sub Unit) (e : ℕ) :
    (productSub fun j : Fin (e + 1) => X j).comap2 (shiftMatrix 0 1 e) = productSub fun j : Fin e => X j := by
  ext y
  rw [SubmoduleModel.Sub.mem_comap2, shiftMatrix_action_snoc_zero, mem_sigmaTensor_iff, mem_sigmaTensor_iff, Fin.forall_fin_succ']
  simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last, and_iff_left_iff_imp]
  exact fun _ => (X e).1.zero_mem

theorem symPowFamily_cons_bot (h₀ : X' 0 = ⊥) (h : ∀ j, X' (j + 1) = X j) (e : ℕ) :
    filteredWindow g X' (e + 1) = (filteredWindow g X e).map (shiftMatrix (g 0 0) (g 0 1) e) := by
  simp [filteredWindow, sigmaTensor_cons_bot h₀ h, SubmoduleModel.Sub.map_map2, LinearProducts.symPowMatrix_mul_shiftMatrix]

private theorem comap_symPowFamily_secondRow (hg : g.det ≠ 0) (e : ℕ) :
    (filteredWindow g X (e + 1)).comap2 (shiftMatrix (g 1 0) (g 1 1) e) = filteredWindow g X e := by
  have hu := isUnit_iff_ne_zero.2 hg
  have hm : symPowMatrix g⁻¹ (e + 1) * shiftMatrix (g 1 0) (g 1 1) e = shiftMatrix (0 : K) 1 e * symPowMatrix g⁻¹ e := by
    have h1 := congrFun (congrFun (Matrix.mul_nonsing_inv g hu) 1)
    simp only [Matrix.mul_apply, Fin.sum_univ_two] at h1
    simp [LinearProducts.symPowMatrix_mul_shiftMatrix, h1]
  rw [filteredWindow, filteredWindow, map_symPow_eq_comap_inv hg, map_symPow_eq_comap_inv hg, SubmoduleModel.Sub.comap_comap2, hm, ← SubmoduleModel.Sub.comap_comap2, comap_sigmaTensor_snoc_zero]

theorem comap_symPowFamily_shiftMatrix (hg : g.det ≠ 0) {α β : K} (h : g 0 0 * β ≠ g 0 1 * α) (hX : Monotone X) (e : ℕ) :
    (filteredWindow g X (e + 1)).comap2 (shiftMatrix α β e) = filteredWindow g X e := by
  have hg₁ : (!![g 0 0, g 0 1; α, β]).det ≠ 0 := by rw [Matrix.det_fin_two_of]; exact sub_ne_zero.2 h
  have hFirstRowEq : (!![g 0 0, g 0 1; α, β]) 0 = (1 : K) • g 0 := by ext k; fin_cases k <;> simp
  simpa [symPowFamily_eq_of_row_smul hg hg₁ hFirstRowEq hX] using comap_symPowFamily_secondRow (X := X) hg₁ e

end BoundedSubmoduleSystem
end LocalModels
end AuxiliaryTheory
