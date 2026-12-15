/- Reading edition
Defines products of nonzero linear polynomials and uses them to build the saturation of a
graded subspace family, proving it is a directed supremum, contains the family, and is
saturated under GL2 symmetric powers.
-/

module
public import P.Auxiliary.P.PolynomialMultiplicationMatrixIdentities
public import P.Auxiliary.S.ScaledLeftInversesOfShiftMatrices

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory
namespace LocalModels
namespace LinearProducts
open SubmoduleModel.Sub FiniteRankModel Truncation
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

section Directed
variable {ι κ J : Type} [Fintype ι] [Fintype κ] [Nonempty J]

theorem comap_iSup_of_directed (t : Matrix κ ι K) {A : J → M.Sub κ} (h : Directed (· ≤ ·) A) :
    comap2 t (⨆ j, A j : M.Sub κ) = (⨆ j, (A j).comap2 t : M.Sub ι) := by
  refine CompleteValuedLattice.map_iSup_directed (f := fun B : M.Sub κ => (B.comap2 t : M.Sub ι))
    (fun _ _ hxy => SubmoduleModel.Sub.comap_mono2 t hxy) (C := 1) (fun x y hxy => ?_) h
  have h₁ := ENNReal.toReal_mono (FiniteRankModel.rel_ne_top x y) (M.rel_comap_le t x y)
  rw [FiniteRankModel.rel_toReal, FiniteRankModel.rel_toReal] at h₁
  simp only [ValuedLattice.rel, inf_eq_right.2 hxy, inf_eq_right.2 (SubmoduleModel.Sub.comap_mono2 t hxy)] at h₁
  linarith

theorem dim_iSup_le_of_directed {A : J → M.Sub ι} (h : Directed (· ≤ ·) A) {c : ℝ} (hc : ∀ j, size2 (A j) ≤ c) :
    size2 (⨆ j, A j : M.Sub ι) ≤ c :=
  (CompleteValuedLattice.isLUB_val_iSup h).2 (Set.forall_mem_range.2 hc)
end Directed

inductive IsLinearProduct : K[X] → ℕ → Prop
  | one : IsLinearProduct 1 0
  | cons {α β : K} (h : (α, β) ≠ 0) {q : K[X]} {m : ℕ} : IsLinearProduct q m → IsLinearProduct ((C α * X + C β) * q) (m + 1)

theorem IsLinearProduct.natDegree_le2 {q : K[X]} {m : ℕ} (h : IsLinearProduct q m) : q.natDegree ≤ m := by
  induction h with
  | one => simp
  | @cons α β _ q m _ ih => exact natDegree_mul_le.trans (by have := natDegree_linear_le_one α β; omega)

theorem IsLinearProduct.mul {q q' : K[X]} {m m' : ℕ} (h : IsLinearProduct q m) (h' : IsLinearProduct q' m') : IsLinearProduct (q * q') (m' + m) := by
  induction h with
  | one => simpa using h'
  | cons h₀ _ ih => rw [mul_assoc, ← Nat.add_assoc]; exact ih.cons h₀

theorem is_linear_product_finset_prod {m : ℕ} (l : Fin m → K × K) (hl : ∀ i, l i ≠ 0) :
    IsLinearProduct (∏ i, (C (l i).1 * X + C (l i).2)) m := by
  induction m with
  | zero => simpa using (IsLinearProduct.one : IsLinearProduct (1 : K[X]) 0)
  | succ m ih => rw [Fin.prod_univ_succ]; exact IsLinearProduct.cons (hl 0) (ih _ fun i => hl i.succ)

theorem IsLinearProduct.exists_factorization {q : K[X]} {m : ℕ} (h : IsLinearProduct q m) :
    ∃ l : Fin m → K × K, (∀ i, l i ≠ 0) ∧ q = ∏ i, (C (l i).1 * X + C (l i).2) := by
  induction h with
  | one => exact ⟨Fin.elim0, fun i => i.elim0, by simp⟩
  | @cons α β h₀ q m _ ih =>
    obtain ⟨l, hl, rfl⟩ := ih
    exact ⟨Fin.cons (α, β) l, fun i => Fin.cases h₀ hl i, by simp [Fin.prod_univ_succ]⟩

section Recurrence
variable {a : StructuralData M}

abbrev LinearProductIndex (K : Type) [Field K] := {x : K[X] × ℕ // IsLinearProduct x.1 x.2}

instance : Nonempty (LinearProductIndex K) := ⟨⟨(1, 0), IsLinearProduct.one⟩⟩

def final_consequence (a : StructuralData M) (e : ℕ) (x : LinearProductIndex K) : M.Sub (Fin e) := (a (e + x.1.2)).comap2 (multMatrix x.1.1 e (e + x.1.2))

theorem saturation_eq_iSup_comap (a : StructuralData M) (e : ℕ) : a.saturation2 e = ⨆ x, final_consequence a e x := by
  dsimp only [StructuralData.saturation2]
  refine le_antisymm (iSup_le fun m => iSup_le fun l => iSup_le fun hl => ?_) (iSup_le ?_)
  · exact le_iSup (final_consequence a e) ⟨(_, m), is_linear_product_finset_prod l hl⟩
  · rintro ⟨⟨q, m⟩, hq⟩
    obtain ⟨l, hl, rfl⟩ := IsLinearProduct.exists_factorization (q := q) (m := m) hq
    exact le_iSup_of_le m (le_iSup_of_le l (le_iSup_of_le hl le_rfl))

theorem comap_linear_product_le_saturation {q : K[X]} {m e e' : ℕ} (h : IsLinearProduct q m) (he : e' = e + m) :
    (a e').comap2 (multMatrix q e e') ≤ a.saturation2 e := by
  subst he
  rw [saturation_eq_iSup_comap]
  exact le_iSup (final_consequence a e) ⟨(q, m), h⟩

theorem le_saturation (a : StructuralData M) (e : ℕ) : a e ≤ a.saturation2 e := by
  have h := comap_linear_product_le_saturation (a := a) (IsLinearProduct.one (K := K)) (Nat.add_zero e).symm
  rwa [mulMatrix_one, SubmoduleModel.Sub.comap_one] at h

theorem comap_le_comap_mul (h : a.IsShiftStable) {q q' : K[X]} {e e' e'' : ℕ} (hq : q.natDegree + e ≤ e')
    (hq' : q'.natDegree + e' ≤ e'') : (a e').comap2 (multMatrix q e e') ≤ (a e'').comap2 (multMatrix (q' * q) e e'') := by
  rw [← mulMatrix_mul_mulMatrix q' hq e'', ← SubmoduleModel.Sub.comap_comap2]
  exact SubmoduleModel.Sub.comap_mono2 _ (SubmoduleModel.Sub.map_le_iff_le_comap2.1 (map_mult_matrix_le h fun j hj => by omega))

theorem directed_saturation_terms (h : a.IsShiftStable) (e : ℕ) : Directed (· ≤ ·) (final_consequence a e) := by
  rintro ⟨⟨q, m⟩, hq⟩ ⟨⟨q', m'⟩, hq'⟩
  have : q.natDegree ≤ m := hq.natDegree_le2
  have : q'.natDegree ≤ m' := hq'.natDegree_le2
  refine ⟨⟨(q' * q, m + m'), hq'.mul hq⟩, ?_, ?_⟩ <;> dsimp only [final_consequence]
  · exact comap_le_comap_mul h (by omega) (by omega)
  · simp only [mul_comm q' q]
    exact comap_le_comap_mul h (by omega) (by omega)

theorem saturation_isSaturated (h : a.IsShiftStable) : a.saturation2.IsSaturated2 := by
  intro α β e h₀
  have hle : (C α * X + C β).natDegree + e ≤ e + 1 := by have := natDegree_linear_le_one α β; omega
  refine le_antisymm ?_ ?_
  · rw [saturation_eq_iSup_comap a (e + 1), comap_iSup_of_directed _ (directed_saturation_terms h (e + 1))]
    refine iSup_le fun ⟨⟨q, m⟩, hq⟩ => ?_
    dsimp only [final_consequence]
    rw [SubmoduleModel.Sub.comap_comap2, shiftMatrix_eq_multMatrix, mulMatrix_mul_mulMatrix (e := e) (e' := e + 1) q hle (e + 1 + m), mul_comm q]
    exact comap_linear_product_le_saturation (hq.cons h₀) (by omega)
  · rw [saturation_eq_iSup_comap a e]
    refine iSup_le fun ⟨⟨q, m⟩, hq⟩ => ?_
    have := hq.natDegree_le2
    dsimp only [final_consequence] at *
    refine le_trans ?_ (SubmoduleModel.Sub.comap_mono2 (shiftMatrix α β e) (comap_linear_product_le_saturation (e := e + 1) hq rfl))
    rw [SubmoduleModel.Sub.comap_comap2, shiftMatrix_eq_multMatrix, mulMatrix_mul_mulMatrix (e := e) (e' := e + 1) q hle (e + 1 + m), mul_comm q]
    exact comap_le_comap_mul h (e' := e + m) (by omega) (by omega)

end Recurrence

theorem productSub_const {J : Type} [Fintype J] (S : M.Sub Unit) : (productSub fun _ : J => S) = S.pow J :=
  SubmoduleModel.Sub.ext fun x => (mem_sigmaTensor_iff _ x).trans SubmoduleModel.Sub.mem_step_iff_fixed.symm

private theorem isCoprime_of_pair_ne_zero {α β : K} (h : (α, β) ≠ 0) : IsCoprime α β := by
  by_cases hα : α = 0
  · have hβ : β ≠ 0 := fun hβ => h (by rw [hα, hβ]; rfl)
    exact ⟨0, β⁻¹, by simp [hβ]⟩
  · exact ⟨α⁻¹, 0, by simp [hα]⟩

theorem isSaturated_const (S : M.Sub Unit) : StructuralData.IsSaturated2 fun e => productSub fun _ : Fin e => S := by
  intro α β e h₀
  show (productSub fun _ : Fin (e + 1) => S).comap2 (shiftMatrix α β e) = productSub fun _ : Fin e => S
  rw [productSub_const, productSub_const]
  obtain ⟨s, hs⟩ := exists_leftInverse_shiftMatrix (isCoprime_of_pair_ne_zero h₀) e
  refine le_antisymm ?_ (SubmoduleModel.Sub.map_le_iff_le_comap2.1 (SubmoduleModel.Sub.map_pow_le _ S))
  calc _ = ((S.pow (Fin (e + 1))).comap2 (shiftMatrix α β e)).map (s * shiftMatrix α β e) := by
        rw [hs, SubmoduleModel.Sub.map_one2]
    _ ≤ (S.pow (Fin (e + 1))).map s := by
        rw [← SubmoduleModel.Sub.map_map2]; exact SubmoduleModel.Sub.map_mono2 s (SubmoduleModel.Sub.map_le_iff_le_comap2.2 le_rfl)
    _ = S.pow (Fin e) := SubmoduleModel.Sub.map_pow_of_mul_eq_one hs S

theorem symPowMatrix_mul_shiftMatrix (g : Matrix (Fin 2) (Fin 2) K) (α β : K) (e : ℕ) :
    symPowMatrix g (e + 1) * shiftMatrix α β e =
      shiftMatrix (α * g 0 0 + β * g 1 0) (α * g 0 1 + β * g 1 1) e * symPowMatrix g e := by
  ext r i
  rw [mul_shiftMatrix_apply, shiftMatrix_eq_multMatrix,
    show symPowMatrix g e = sigmaMatrices (fun j : Fin e => linearForm g 0 ^ (j : ℕ) * linearForm g 1 ^ (e - 1 - j)) e from rfl,
    mulMatrix_mul_coeffMatrix _ (natDegree_coordChange_column_lt g) (e + 1)]
  simp only [symPowMatrix, sigmaMatrices, Fin.val_succ, Fin.val_castSucc]
  rw [← coeff_mul_C, ← coeff_mul_C, ← coeff_add]
  congr 2
  have hi := i.isLt
  obtain ⟨k, hk⟩ : ∃ k, e - 1 - (i : ℕ) = k := ⟨_, rfl⟩
  rw [show e + 1 - 1 - ((i : ℕ) + 1) = k by omega, show e + 1 - 1 - (i : ℕ) = k + 1 by omega, hk]
  simp only [linearForm, C_add, C_mul]
  ring

theorem map_symPow_eq_comap_inv2 (γ : GL (Fin 2) K) {e : ℕ} (A : M.Sub (Fin e)) :
    A.map (symPowMatrix (γ : Matrix (Fin 2) (Fin 2) K) e) = A.comap2 (symPowMatrix (γ⁻¹ : GL (Fin 2) K) e) :=
  SubmoduleModel.Sub.map_eq_comap_of_inverse (by rw [← symPowMatrix_mul, Units.inv_mul, symPowMatrix_one])
    (by rw [← symPowMatrix_mul, Units.mul_inv, symPowMatrix_one]) A

private theorem row_mul_ne_zero_of_det_ne_zero {g : Matrix (Fin 2) (Fin 2) K} (hd : g.det ≠ 0) {α β : K} (h : (α, β) ≠ 0) :
    (α * g 0 0 + β * g 1 0, α * g 0 1 + β * g 1 1) ≠ 0 := by
  rw [Matrix.det_fin_two] at hd
  rw [Ne, Prod.mk_eq_zero] at h ⊢
  rintro ⟨h₁, h₂⟩
  refine h ⟨(mul_eq_zero.1 ?_).resolve_right hd, (mul_eq_zero.1 ?_).resolve_right hd⟩
  · linear_combination g 1 1 * h₁ - g 1 0 * h₂
  · linear_combination g 0 0 * h₂ - g 0 1 * h₁

theorem is_saturated_comap_symPow (γ : GL (Fin 2) K) {a : StructuralData M} (h : a.IsSaturated2) :
    StructuralData.IsSaturated2 fun e => (a e).comap2 (symPowMatrix (γ : Matrix (Fin 2) (Fin 2) K) e) := by
  intro α β e h₀
  dsimp only
  rw [SubmoduleModel.Sub.comap_comap2, symPowMatrix_mul_shiftMatrix, ← SubmoduleModel.Sub.comap_comap2,
    h _ _ _ (row_mul_ne_zero_of_det_ne_zero (Matrix.isUnits_det_units γ).ne_zero h₀)]

theorem is_saturated_map_symPow (γ : GL (Fin 2) K) {a : StructuralData M} (h : a.IsSaturated2) :
    StructuralData.IsSaturated2 fun e => (a e).map (symPowMatrix (γ : Matrix (Fin 2) (Fin 2) K) e) := by
  simpa only [map_symPow_eq_comap_inv2] using is_saturated_comap_symPow γ⁻¹ h

end LinearProducts
end LocalModels
end AuxiliaryTheory
