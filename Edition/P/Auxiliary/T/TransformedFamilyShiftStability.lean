/- Reading edition
For monotone sequences of subobjects, shows the coordinatewise family is preserved by
lower triangular maps and shift matrices, and that symmetric power transforms remain shift
stable through an intertwining matrix identity.
-/

module
public import P.Auxiliary.D.DimensionBoundsViaLinearProducts
public import P.Auxiliary.S.StackedTruncationDimension
import P.Auxiliary.T.TriangularMatricesPreserveTensorFlags

@[expose] public section

open Polynomial hiding map_map
open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory
namespace LocalModels
namespace Determinant2
open SubmoduleModel.Sub FiniteRankModel Truncation
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

variable {U : ℕ → M.Sub Unit}

def transformedFamily (U : ℕ → M.Sub Unit) : StructuralData M := fun e => productSub fun j : Fin e => U j

theorem map_le_of_lower_triangular (hU : Monotone U) {e e' : ℕ} {T : Matrix (Fin e') (Fin e) K}
    (hT : ∀ (i : Fin e') (j : Fin e), (i : ℕ) < j → T i j = 0) : (transformedFamily U e).map T ≤ transformedFamily U e' := by
  rintro _ ⟨x, hx, rfl⟩
  refine (mem_sigmaTensor_iff _ _).2 fun i => ?_
  rw [show (fun _ : Unit => act2 M.W T x i) = ∑ j, T i j • fun _ : Unit => x j by funext; simp [act2]]
  refine Submodule.sum_mem _ fun j _ => (lt_or_ge (i : ℕ) j).elim (fun h => by simp [hT i j h]) fun h => ?_
  exact Submodule.smul_mem _ _ (hU h ((mem_sigmaTensor_iff _ x).1 hx j))

theorem map_trunc_le (hU : Monotone U) (q e : ℕ) : (transformedFamily U e).map (trunc K q e) ≤ transformedFamily U q :=
  map_le_of_lower_triangular hU fun _ _ h => by simp [trunc, h.ne]

theorem isShiftStable_of_monotone (hU : Monotone U) : (transformedFamily U).IsShiftStable := fun _ _ _ =>
  map_le_of_lower_triangular hU fun i j h => by simp [shiftMatrix, h.ne, show (i : ℕ) ≠ j + 1 by omega]

theorem comap_shiftMatrix_of_beta_ne_zero (hU : Monotone U) (α : K) {β : K} (hβ : β ≠ 0) (e : ℕ) :
    (transformedFamily U (e + 1)).comap2 (shiftMatrix α β e) = transformedFamily U e := by
  refine le_antisymm (fun x hx => ?_) (map_le_iff_le_comap2.1 (isShiftStable_of_monotone hU α β e))
  refine (comap_sigmaTensor_of_lowerTriangular (T := .of fun i j : Fin e => shiftMatrix α β e i.castSucc j) (fun _ _ h => hU h)
    (fun i j h => by simp [shiftMatrix, Fin.val_ne_of_ne h.ne, show (i : ℕ) ≠ j + 1 by omega])
      fun i => by simp [shiftMatrix, hβ]).le <| (mem_sigmaTensor_iff _ _).2 fun i => (mem_sigmaTensor_iff _ _).1 hx i.castSucc

theorem eq_comap_trunc_of_step_top (hU : Monotone U) {q : ℕ} (hq : U q = ⊤) (e : ℕ) :
    transformedFamily U e = (transformedFamily U q).comap2 (trunc K q e) := by
  refine le_antisymm (map_le_iff_le_comap2.1 (map_trunc_le hU q e)) fun x hx => (mem_sigmaTensor_iff _ _).2 fun j => ?_
  by_cases h : (j : ℕ) < q
  · simpa [arithmeticAction_apply, trunc, Fin.val_inj] using (mem_sigmaTensor_iff _ _).1 hx ⟨j, h⟩
  · simp [top_le_iff.1 (hq ▸ hU (not_lt.1 h))]

private theorem map_eq_comap_inv_of_isUnit_det {n : ℕ} {F : Matrix (Fin n) (Fin n) K} (hF : IsUnit F.det) (A : M.Sub (Fin n)) :
    A.map F = A.comap2 F⁻¹ := map_eq_comap_of_inverse (F.mul_nonsing_inv hF) (F.nonsing_inv_mul hF) A

variable {g : Matrix (Fin 2) (Fin 2) K}

def branchSpace (g : Matrix (Fin 2) (Fin 2) K) (U : ℕ → M.Sub Unit) : StructuralData M := fun e => (transformedFamily U e).map (symPowMatrix g e)

theorem eq_comap_truncInvSymPow (hg : g.det ≠ 0) (hU : Monotone U) {q : ℕ} (hq : U q = ⊤) (e : ℕ) :
    branchSpace g U e = (transformedFamily U q).comap2 (truncInvSymPow g q e) := by
  dsimp only [branchSpace]
  rw [map_eq_comap_inv_of_isUnit_det (isUnit_iff_ne_zero.2 (det_symPowMatrix_ne_zero hg e)), eq_comap_trunc_of_step_top hU hq e, comap_comap2]; rfl

theorem shiftMatrix_mul_symPowMatrix (hg : g.det ≠ 0) (α β : K) (e : ℕ) : shiftMatrix α β e * symPowMatrix g e = symPowMatrix g (e + 1) *
    shiftMatrix ((α * g 1 1 - β * g 1 0) / g.det) ((g 0 0 * β - g 0 1 * α) / g.det) e := by
  set a := (α * g 1 1 - β * g 1 0) / g.det
  set b := (g 0 0 * β - g 0 1 * α) / g.det
  have hL : C α * X + C β = linearForm g 0 * C a + linearForm g 1 * C b := by
    obtain ⟨h1, h2⟩ : a * g 0 0 + b * g 1 0 = α ∧ a * g 0 1 + b * g 1 1 = β := by
      constructor <;> (simp only [a, b]; field_simp; rw [Matrix.det_fin_two]; ring)
    rw [← h1, ← h2]
    simp only [linearForm, map_add, map_mul]
    ring
  ext i j
  rw [shiftMatrix_eq_multMatrix, show symPowMatrix g e = sigmaMatrices _ e from rfl, mulMatrix_mul_coeffMatrix _ (natDegree_coordChange_column_lt g)]
  have hm (k : Fin (e + 1)) : shiftMatrix a b e k j = (if k = j.succ then a else 0) + if k = j.castSucc then b else 0 := by
    simp [shiftMatrix, Fin.ext_iff]
  simp only [Matrix.mul_apply, hm, mul_add, mul_ite, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, sigmaMatrices, symPowMatrix]
  rw [← coeff_mul_C, ← coeff_mul_C, ← coeff_add, Fin.val_succ, Fin.val_castSucc,
    show e + 1 - 1 - (j + 1 : ℕ) = e - 1 - j by omega, show e + 1 - 1 - (j : ℕ) = e - 1 - j + 1 by omega, hL]
  ring_nf

theorem isShiftStable_symPowMap (hg : g.det ≠ 0) (hU : Monotone U) : (branchSpace g U).IsShiftStable := fun α β e => by
  rw [branchSpace, branchSpace, map_map2, shiftMatrix_mul_symPowMatrix hg, ← map_map2]
  exact map_mono2 _ (isShiftStable_of_monotone hU _ _ e)

theorem comap_shiftMatrix_symPowMap (hg : g.det ≠ 0) (hU : Monotone U) {α β : K} (h : g 0 0 * β - g 0 1 * α ≠ 0) (e : ℕ) :
    (branchSpace g U (e + 1)).comap2 (shiftMatrix α β e) = branchSpace g U e := by
  have hu := fun n => isUnit_iff_ne_zero.2 (det_symPowMatrix_ne_zero hg n)
  dsimp only [branchSpace]
  rw [map_eq_comap_inv_of_isUnit_det (hu _), map_eq_comap_inv_of_isUnit_det (hu _), comap_comap2,
    ← Matrix.mul_nonsing_inv_cancel_right _ (shiftMatrix α β e) (hu e), shiftMatrix_mul_symPowMatrix hg, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul_cancel_left _ _ (hu _), ← comap_comap2, comap_shiftMatrix_of_beta_ne_zero hU _ (div_ne_zero h hg)]

end Determinant2
end LocalModels
end AuxiliaryTheory
