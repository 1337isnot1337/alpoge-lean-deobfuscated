/- Reading edition
Defines spaces of coordinatewise filtration steps and computes their inverse images under
shift matrices, including compatibility with symmetric power changes of coordinates.
-/

module

public import P.Auxiliary.C.CoordinateFiltrationsAndIntegerSteps
public import P.Auxiliary.G.GradedFamilySaturationByLinearProducts
public import P.Auxiliary.F.FilteredWindowShiftRelations

@[expose] public section

noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory

section Frame
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

def shiftedStepSpace (z : M.F) (c : ℤ) (e : ℕ) : M.Sub (Fin e) :=
  LocalModels.productSub fun i : Fin e => z.step ((c : ℝ) - (i : ℝ))

theorem mem_shifted_step_space_iff {z : M.F} {c : ℤ} {e : ℕ} {x : Fin e → M.W} :
    x ∈ (shiftedStepSpace z c e).1 ↔ ∀ j : Fin e, (fun _ : Unit => x j) ∈ (z.step ((c : ℝ) - (j : ℝ))).1 :=
  LocalModels.mem_sigmaTensor_iff _ _

theorem shift_matrix_action_apply (α β : K) {e : ℕ} (x : Fin e → M.W) (i : Fin (e + 1)) :
    act2 M.W (LocalModels.shiftMatrix α β e) x i =
      (if h : 0 < (i : ℕ) then α • x ⟨(i : ℕ) - 1, by omega⟩ else 0) +
        (if h : (i : ℕ) < e then β • x ⟨i, h⟩ else 0) := by
  rw [arithmeticAction_apply]
  simp only [LocalModels.shiftMatrix, add_smul, ite_smul, zero_smul, Finset.sum_add_distrib]
  congr 1
  · split_ifs with h
    · rw [Finset.sum_eq_single ⟨(i : ℕ) - 1, by omega⟩]
      · rw [if_pos (by simp; omega)]
      · intro b _ hb
        rw [if_neg]
        intro h'
        apply hb
        ext
        simp
        omega
      · intro h'
        exact absurd (Finset.mem_univ _) h'
    · rw [Finset.sum_eq_zero]
      intro j _
      rw [if_neg]
      omega
  · split_ifs with h
    · rw [Finset.sum_eq_single ⟨i, h⟩]
      · rw [if_pos rfl]
      · intro b _ hb
        rw [if_neg]
        intro h'
        apply hb
        ext
        simp
        omega
      · intro h'
        exact absurd (Finset.mem_univ _) h'
    · rw [Finset.sum_eq_zero]
      intro j _
      rw [if_neg]
      omega

end Frame

section OrderedLevels
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

theorem const_add_mem {S : M.Sub Unit} {u w : M.W} (hu : (fun _ : Unit => u) ∈ S.1)
    (hw : (fun _ : Unit => w) ∈ S.1) : (fun _ : Unit => u + w) ∈ S.1 :=
  S.1.add_mem hu hw

theorem const_smul_mem {S : M.Sub Unit} (c : K) {u : M.W} (hu : (fun _ : Unit => u) ∈ S.1) :
    (fun _ : Unit => c • u) ∈ S.1 :=
  S.1.smul_mem c hu

theorem const_sub_mem {S : M.Sub Unit} {u w : M.W} (hu : (fun _ : Unit => u) ∈ S.1)
    (hw : (fun _ : Unit => w) ∈ S.1) : (fun _ : Unit => u - w) ∈ S.1 :=
  S.1.sub_mem hu hw

theorem const_zero_mem (S : M.Sub Unit) : (fun _ : Unit => (0 : M.W)) ∈ S.1 :=
  S.1.zero_mem

theorem const_mem_step_of_le (z : M.F) {a b : ℝ} (h : a ≤ b) {u : M.W} (hu : (fun _ : Unit => u) ∈ (z.step b).1) :
    (fun _ : Unit => u) ∈ (z.step a).1 :=
  SubmoduleModel.Sub.le_iff_pointwise.1 (z.anti h) hu

theorem shifted_step_space_le_comap_shift (z : M.F) (c : ℤ) (e : ℕ) (α β : K) :
    shiftedStepSpace z c e ≤ SubmoduleModel.Sub.comap2 (LocalModels.shiftMatrix α β e) (shiftedStepSpace z c (e + 1)) := by
  rw [SubmoduleModel.Sub.le_iff_pointwise]
  intro x hx
  rw [mem_shifted_step_space_iff] at hx
  rw [SubmoduleModel.Sub.mem_comap2, mem_shifted_step_space_iff]
  intro i
  rw [shift_matrix_action_apply]
  apply const_add_mem
  · split_ifs with h
    · apply const_smul_mem
      refine const_mem_step_of_le z ?_ (hx ⟨(i : ℕ) - 1, by omega⟩)
      simp only [Fin.val_mk]
      rw [Nat.cast_sub (by omega)]
      push_cast
      linarith
    · exact const_zero_mem _
  · split_ifs with h
    · exact const_smul_mem β (hx ⟨i, h⟩)
    · exact const_zero_mem _

theorem comap_shift_one_zero_step_succ (z : M.F) (c : ℤ) (e : ℕ) :
    SubmoduleModel.Sub.comap2 (LocalModels.shiftMatrix (1 : K) 0 e) (shiftedStepSpace z (c + 1) (e + 1)) = shiftedStepSpace z c e := by
  apply le_antisymm
  · rw [SubmoduleModel.Sub.le_iff_pointwise]
    intro x hx
    rw [SubmoduleModel.Sub.mem_comap2, mem_shifted_step_space_iff] at hx
    rw [mem_shifted_step_space_iff]
    intro j
    have hShiftEq : act2 M.W (LocalModels.shiftMatrix (1 : K) 0 e) x ⟨(j : ℕ) + 1, by omega⟩ = x j := by
      rw [shift_matrix_action_apply, dif_pos (by simp)]
      simp
    have h1 := hx ⟨(j : ℕ) + 1, by omega⟩
    rw [hShiftEq] at h1
    convert h1 using 3
    simp only [Fin.val_mk]
    push_cast
    ring
  · rw [SubmoduleModel.Sub.le_iff_pointwise]
    intro x hx
    rw [mem_shifted_step_space_iff] at hx
    rw [SubmoduleModel.Sub.mem_comap2, mem_shifted_step_space_iff]
    intro i
    rw [shift_matrix_action_apply]
    apply const_add_mem
    · split_ifs with h
      · apply const_smul_mem
        have h2 := hx ⟨(i : ℕ) - 1, by omega⟩
        convert h2 using 3
        simp only [Fin.val_mk]
        rw [Nat.cast_sub (by omega)]
        push_cast
        ring
      · exact const_zero_mem _
    · split_ifs with h
      · rw [zero_smul]; exact const_zero_mem _
      · exact const_zero_mem _

end OrderedLevels

section IsAdapted
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

theorem comap_shift_step_of_beta_ne_zero (z : M.F) (c : ℤ) (e : ℕ) (α : K) {β : K} (hβ : β ≠ 0) :
    SubmoduleModel.Sub.comap2 (LocalModels.shiftMatrix α β e) (shiftedStepSpace z c (e + 1)) = shiftedStepSpace z c e := by
  refine le_antisymm ?_ (shifted_step_space_le_comap_shift z c e α β)
  rw [SubmoduleModel.Sub.le_iff_pointwise]
  intro x hx
  rw [SubmoduleModel.Sub.mem_comap2, mem_shifted_step_space_iff] at hx
  rw [mem_shifted_step_space_iff]
  have key : ∀ (j : ℕ) (hj : j < e), (fun _ : Unit => x ⟨j, hj⟩) ∈ (z.step ((c : ℝ) - (j : ℝ))).1 := by
    intro j
    induction j with
    | zero =>
      intro hj
      have h1 := hx ⟨0, by omega⟩
      rw [shift_matrix_action_apply, dif_neg (by simp), dif_pos (by simpa using hj), zero_add] at h1
      have h2 := const_smul_mem β⁻¹ h1
      simp only [smul_smul, inv_mul_cancel₀ hβ, one_smul] at h2
      simpa using h2
    | succ j ih =>
      intro hj
      have h1 := hx ⟨j + 1, by omega⟩
      rw [shift_matrix_action_apply, dif_pos (by simp), dif_pos (by simpa using hj)] at h1
      have hSmulMem : (fun _ : Unit => α • x ⟨j, by omega⟩) ∈
          (z.step ((c : ℝ) - (((⟨j + 1, by omega⟩ : Fin (e + 1)) : ℕ) : ℝ))).1 := by
        apply const_smul_mem
        refine const_mem_step_of_le z ?_ (ih (by omega))
        simp only [Fin.val_mk]
        push_cast
        linarith
      have h3 : (fun _ : Unit => β • x ⟨j + 1, hj⟩) ∈
          (z.step ((c : ℝ) - (((⟨j + 1, by omega⟩ : Fin (e + 1)) : ℕ) : ℝ))).1 := by
        have h4 := const_sub_mem h1 hSmulMem
        have hFunEq : (fun _ : Unit => β • x ⟨j + 1, hj⟩) =
            (fun _ : Unit => α • x ⟨j, by omega⟩ + β • x ⟨j + 1, hj⟩ - α • x ⟨j, by omega⟩) := by
          funext
          abel
        rw [hFunEq]
        exact h4
      have h5 := const_smul_mem β⁻¹ h3
      simp only [smul_smul, inv_mul_cancel₀ hβ, one_smul] at h5
      simpa using h5
  intro j
  exact key j j.2

end IsAdapted

section Transport
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

theorem comap_shift_map_sym_pow {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (α β : K) (e : ℕ)
    (D : M.Sub (Fin (e + 1))) :
    SubmoduleModel.Sub.comap2 (LocalModels.shiftMatrix α β e) (SubmoduleModel.Sub.map (LocalModels.symPowMatrix g (e + 1)) D) =
      SubmoduleModel.Sub.map (LocalModels.symPowMatrix g e)
        (SubmoduleModel.Sub.comap2 (LocalModels.shiftMatrix (α * g⁻¹ 0 0 + β * g⁻¹ 1 0) (α * g⁻¹ 0 1 + β * g⁻¹ 1 1) e) D) := by
  rw [LocalModels.BoundedSubmoduleSystem.map_symPow_eq_comap_inv hg, LocalModels.BoundedSubmoduleSystem.map_symPow_eq_comap_inv hg, SubmoduleModel.Sub.comap_comap2,
    SubmoduleModel.Sub.comap_comap2, LocalModels.LinearProducts.symPowMatrix_mul_shiftMatrix]

end Transport

end ZeroEstimates
