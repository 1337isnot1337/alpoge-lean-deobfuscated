/- Reading edition
Monotone U gives shift-stable product families and, for det g ≠ 0, symmetric-power images.
Exact shift pullbacks use β ≠ 0 and g₀₀β ≠ g₀₁α respectively. Truncation uses U q = ⊤.
-/

module

public import P.Auxiliary.E.EvaluationBoundsForGradedFamilies
public import P.Auxiliary.P.PolynomialTruncationProducts
import P.Auxiliary.L.LowerTriangularSigmaTensorInvariance

@[expose] public section

open Polynomial hiding map_map
open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory
namespace LocalModels
namespace MonotoneStepFamilies
open SubmoduleModel.Sub FiniteRankModel PolynomialTruncation
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

variable {U : ℕ → M.Sub Unit}

def productFamily (U : ℕ → M.Sub Unit) : GradedSubspaceFamily M := fun e => productSub fun j : Fin e => U j

theorem map_le_of_lower_triangular (hU : Monotone U) {e e' : ℕ} {T : Matrix (Fin e') (Fin e) K}
    (hT : ∀ (i : Fin e') (j : Fin e), (i : ℕ) < j → T i j = 0) : (productFamily U e).map T ≤ productFamily U e' := by
  rintro _ ⟨x, hx, rfl⟩
  refine (mem_productSub_iff _ _).2 fun i => ?_
  have sum : (fun _ : Unit => matrixAction M.W T x i) = ∑ j, T i j • fun _ : Unit => x j := by
    funext u
    simp [matrixAction_apply]
  rw [sum]
  refine Submodule.sum_mem _ fun j _ => ?_
  rcases lt_or_ge (i : ℕ) j with h | h
  · rw [hT i j h, zero_smul]
    exact Submodule.zero_mem _
  · exact Submodule.smul_mem _ _ (hU h ((mem_productSub_iff _ x).1 hx j))

theorem map_trunc_le (hU : Monotone U) (q e : ℕ) : (productFamily U e).map (trunc K q e) ≤ productFamily U q :=
  map_le_of_lower_triangular hU fun _ _ h => ite_eq_right h.ne

theorem isShiftStable_of_monotone (hU : Monotone U) : (productFamily U).IsShiftStable := fun α β e =>
  map_le_of_lower_triangular hU fun i j h => by simp [shiftMatrix, h.ne, show (i : ℕ) ≠ j + 1 by omega]

theorem comap_shiftMatrix_of_beta_ne_zero (hU : Monotone U) (α : K) {β : K} (hβ : β ≠ 0) (e : ℕ) :
    (productFamily U (e + 1)).comap2 (shiftMatrix α β e) = productFamily U e := by
  refine le_antisymm ?_ (map_le_iff_le_comap2.1 (isShiftStable_of_monotone hU α β e))
  refine (comap_mono2 _ (map_le_iff_le_comap2.1 (map_trunc_le hU e (e + 1)))).trans_eq ?_
  have entry : ∀ i j : Fin e, (trunc K e (e + 1) * shiftMatrix α β e) i j =
      (if (i : ℕ) = j + 1 then α else 0) + if (i : ℕ) = j then β else 0 := fun i j => by
    simp [mul_shiftMatrix_apply, trunc]
  rw [comap_comap2]
  refine comap_productSub_of_lowerTriangular (fun _ _ h => hU h) (fun i j h => ?_) fun i => by simpa [entry] using hβ
  have h' : (i : ℕ) < j := h
  simp [entry, h'.ne, show (i : ℕ) ≠ j + 1 by omega]

theorem eq_comap_trunc_of_step_top (hU : Monotone U) {q : ℕ} (hq : U q = ⊤) (e : ℕ) :
    productFamily U e = (productFamily U q).comap2 (trunc K q e) := by
  refine le_antisymm (map_le_iff_le_comap2.1 (map_trunc_le hU q e)) fun x hx => (mem_productSub_iff _ x).2 fun j => ?_
  rcases lt_or_ge (j : ℕ) q with h | h
  · have coeff : matrixAction M.W (trunc K q e) x ⟨j, h⟩ = x j := by simp [matrixAction_apply, trunc, Fin.val_inj]
    simpa only [coeff] using (mem_productSub_iff _ _).1 (mem_comap2.1 hx)      ⟨j, h⟩
  · exact hU h (hq.ge (mem_top2 _))

variable {g : Matrix (Fin 2) (Fin 2) K}

def symPowStepFamily (g : Matrix (Fin 2) (Fin 2) K) (U : ℕ → M.Sub Unit) : GradedSubspaceFamily M := fun e =>
    (productFamily U e).map (symPowMatrix g e)

theorem eq_comap_truncInvSymPow (hg : g.det ≠ 0) (hU : Monotone U) {q : ℕ} (hq : U q = ⊤) (e : ℕ) :
    symPowStepFamily g U e = (productFamily U q).comap2 (truncInvSymPow g q e) := by
  have unit := (det_symPowMatrix_ne_zero hg e).isUnit
  rw [symPowStepFamily, map_eq_comap_of_inverse (Matrix.mul_nonsing_inv _ unit) (Matrix.nonsing_inv_mul _ unit),
    eq_comap_trunc_of_step_top hU hq e, comap_comap2, truncInvSymPow]

theorem shiftMatrix_mul_symPowMatrix (hg : g.det ≠ 0) (α β : K) (e : ℕ) : shiftMatrix α β e * symPowMatrix g e = symPowMatrix g (e + 1) *
    shiftMatrix ((α * g 1 1 - β * g 1 0) / g.det) ((g 0 0 * β - g 0 1 * α) / g.det) e := by
  rw [GradedSaturation.symPowMatrix_mul_shiftMatrix]
  congr 2 <;> field_simp <;> rw [Matrix.det_fin_two] <;> ring

theorem isShiftStable_symPowMap (hg : g.det ≠ 0) (hU : Monotone U) : (symPowStepFamily g U).IsShiftStable := fun α β e => by
  rw [symPowStepFamily, symPowStepFamily, map_map2, shiftMatrix_mul_symPowMatrix hg, ← map_map2]
  exact map_mono2 _ (isShiftStable_of_monotone hU _ _ e)

theorem comap_shiftMatrix_symPowMap (hg : g.det ≠ 0) (hU : Monotone U) {α β : K} (h : g 0 0 * β - g 0 1 * α ≠ 0) (e : ℕ) :
    (symPowStepFamily g U (e + 1)).comap2 (shiftMatrix α β e) = symPowStepFamily g U e := by
  rw [← map_comap_of_det_ne_zero (det_symPowMatrix_ne_zero hg e) (comap2 _ _), comap_comap2,
      shiftMatrix_mul_symPowMatrix hg, ← comap_comap2, symPowStepFamily,
    comap_map_of_det_ne_zero (det_symPowMatrix_ne_zero hg _), comap_shiftMatrix_of_beta_ne_zero hU _ (div_ne_zero h hg), symPowStepFamily]

end MonotoneStepFamilies
end LocalModels
end AuxiliaryTheory
