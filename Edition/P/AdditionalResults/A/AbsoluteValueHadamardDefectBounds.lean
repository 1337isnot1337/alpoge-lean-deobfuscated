/- Reading edition
Defines row supremum norms, a logarithmic Hadamard defect and archimedean-aware constants
for matrices under an absolute value, then combines minor selection and determinant bounds
to bound log ratios of eigenvalue products.
-/

import Mathlib

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace TwoEmbeddingInterpolation

open Matrix

namespace X

variable {L : Type} [Field L]

noncomputable def nu2 {ι κ : Type} [Fintype κ] (v : AbsoluteValue L ℝ) (M : Matrix ι κ L)
    (i : ι) : ℝ :=
  ⨆ l, v (M i l)

noncomputable def logDetDefect3 {ι : Type} [Fintype ι] [DecidableEq ι] (v : AbsoluteValue L ℝ)
    (M : Matrix ι ι L) : ℝ :=
  ∑ i, Real.log (nu2 v M i) - Real.log (v M.det)

noncomputable def detBoundFactor (v : AbsoluteValue L ℝ) (r : ℕ) : ℝ := by
  classical
  exact if IsNonarchimedean ⇑v then 1 else (r.factorial : ℝ) * (r : ℝ) ^ r

noncomputable def constantLift (v : AbsoluteValue L ℝ) (n : ℕ) : ℝ := by
  classical
  exact if IsNonarchimedean ⇑v then 1 else (n : ℝ)

lemma constantLift_eq_one_of_nonarch {v : AbsoluteValue L ℝ} (hWitness : IsNonarchimedean ⇑v) (n : ℕ) :
    constantLift v n = 1 := by
  simp [constantLift, hWitness]

lemma constantLift_eq_self_of_arch {v : AbsoluteValue L ℝ} (hWitness : ¬ IsNonarchimedean ⇑v) (n : ℕ) :
    constantLift v n = n := by
  simp [constantLift, hWitness]

lemma one_le_constantLift (v : AbsoluteValue L ℝ) {n : ℕ} (hn : 1 ≤ n) : 1 ≤ constantLift v n := by
  by_cases hWitness : IsNonarchimedean ⇑v
  · rw [constantLift_eq_one_of_nonarch hWitness]
  · rw [constantLift_eq_self_of_arch hWitness]
    exact_mod_cast hn

lemma hadamardConst_eq_lift_mul_pow (v : AbsoluteValue L ℝ) (r : ℕ) : detBoundFactor v r = constantLift v r.factorial * constantLift v r ^ r := by
  by_cases hWitness : IsNonarchimedean ⇑v
  · simp [detBoundFactor, constantLift, hWitness]
  · simp [detBoundFactor, constantLift, hWitness]

lemma hadamardConst_pos (v : AbsoluteValue L ℝ) {r : ℕ} (hr : 1 ≤ r) : 0 < detBoundFactor v r := by
  rw [hadamardConst_eq_lift_mul_pow]
  have h1 := one_le_constantLift v (Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero r))
  have h2 := one_le_constantLift v hr
  exact mul_pos (by linarith) (pow_pos (by linarith) _)

lemma rowSup_nonneg {ι κ : Type} [Fintype κ] (v : AbsoluteValue L ℝ) (M : Matrix ι κ L) (i : ι) :
    0 ≤ nu2 v M i :=
  Real.iSup_nonneg_of_nonnegHomClass v (M i)

lemma abs_entry_le_row_sup {ι κ : Type} [Fintype κ] (v : AbsoluteValue L ℝ) (M : Matrix ι κ L) (i : ι)
    (l : κ) : v (M i l) ≤ nu2 v M i :=
  Finite.le_ciSup_of_le l le_rfl

lemma rowSup_pos_of_det_ne_zero {ι : Type} [Fintype ι] [DecidableEq ι] (v : AbsoluteValue L ℝ)
    (M : Matrix ι ι L) (hM : M.det ≠ 0) (i : ι) : 0 < nu2 v M i := by
  by_contra h
  apply hM
  apply Matrix.det_eq_zero_of_row_eq_zero i
  intro l
  by_contra hl
  exact h (lt_of_lt_of_le (v.pos hl) (abs_entry_le_row_sup v M i l))

lemma abs_sum_le_of_forall_le {β : Type} (v : AbsoluteValue L ℝ) (s : Finset β) (f : β → L) (B : ℝ)
    (hB : 0 ≤ B) (h : ∀ x ∈ s, v (f x) ≤ B) :
    v (∑ x ∈ s, f x) ≤ constantLift v s.card * B := by
  by_cases hWitness : IsNonarchimedean ⇑v
  · rw [constantLift_eq_one_of_nonarch hWitness, one_mul]
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simpa using hB
    · exact (IsNonarchimedean.apply_sum_le_sup hWitness hs).trans (Finset.sup'_le hs _ h)
  · rw [constantLift_eq_self_of_arch hWitness]
    calc v (∑ x ∈ s, f x) ≤ ∑ x ∈ s, v (f x) := v.sum_le s f
      _ ≤ ∑ _x ∈ s, B := Finset.sum_le_sum h
      _ = s.card * B := by rw [Finset.sum_const, nsmul_eq_mul]

lemma abs_det_le_of_perm_prod_le {ι : Type} [Fintype ι] [DecidableEq ι] (v : AbsoluteValue L ℝ)
    (N : Matrix ι ι L) (B : ℝ) (hB : 0 ≤ B)
    (h : ∀ σ : Equiv.Perm ι, ∏ i, v (N i (σ i)) ≤ B) :
    v N.det ≤ constantLift v (Fintype.card ι).factorial * B := by
  rw [← Matrix.det_transpose, Matrix.det_apply]
  have key := abs_sum_le_of_forall_le v Finset.univ
    (fun σ : Equiv.Perm ι => Equiv.Perm.sign σ • ∏ i, Nᵀ (σ i) i) B hB (by
      intro σ _
      have hs : v (Equiv.Perm.sign σ • ∏ i, Nᵀ (σ i) i) = v (∏ i, Nᵀ (σ i) i) := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1 <;> simp [h1]
      rw [hs, map_prod]
      simpa [Matrix.transpose_apply] using h σ)
  simpa [Finset.card_univ, Fintype.card_perm] using key

lemma exists_injective_rows_det_ne_zero {α κ : Type} [Fintype κ] [DecidableEq κ] (u : α → κ → L)
    (hu : ∀ c : κ → L, (∀ x, ∑ b, u x b * c b = 0) → c = 0) :
    ∃ g : κ → α, Function.Injective g ∧ (Matrix.of fun a b => u (g a) b).det ≠ 0 := by
  classical
  have hSpanTop : Submodule.span L (Set.range u) = ⊤ := by
    by_contra hNonzero
    obtain ⟨φ, hφ, hMapEq12⟩ :=
      Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.mpr hNonzero) inferInstance
    apply hφ
    have hc : (fun b : κ => φ (fun j => if b = j then 1 else 0)) = 0 := by
      apply hu
      intro x
      have hx : φ (u x) = 0 := by
        have hmem : φ (u x) ∈ (Submodule.span L (Set.range u)).map φ :=
          Submodule.mem_map_of_mem (Submodule.subset_span ⟨x, rfl⟩)
        rw [hMapEq12] at hmem
        exact (Submodule.mem_bot L).mp hmem
      rw [LinearMap.pi_apply_eq_sum_univ φ (u x)] at hx
      simpa [smul_eq_mul] using hx
    apply LinearMap.ext
    intro y
    rw [LinearMap.pi_apply_eq_sum_univ φ y]
    simp [fun b => congrFun hc b]
  obtain ⟨κ', a, ha, hSpanEq, hli⟩ := exists_linearIndependent' L u
  have : Finite κ' := hli.finite
  have : Fintype κ' := Fintype.ofFinite κ'
  have hcard : Fintype.card κ' = Fintype.card κ := by
    rw [← finrank_span_eq_card hli, hSpanEq, hSpanTop, finrank_top, Module.finrank_fintype_fun_eq_card]
  let e : κ ≃ κ' := Fintype.equivOfCardEq hcard.symm
  refine ⟨a ∘ e, ha.comp e.injective, ?_⟩
  have hRowsIndep : LinearIndependent L (Matrix.of fun i b => u ((a ∘ e) i) b).row :=
    hli.comp e e.injective
  rw [Matrix.linearIndependent_rows_iff_isUnit, Matrix.isUnit_iff_isUnit_det] at hRowsIndep
  exact hRowsIndep.ne_zero

end X

variable {L : Type} [Field L]

theorem exists_bounded_normalized_minor {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (v : AbsoluteValue L ℝ) (S : Matrix ι κ L)
    (hS : LinearIndependent L (fun a : κ => fun l : ι => S l a)) :
    ∃ g : κ → ι, Function.Injective g ∧ (S.submatrix g id).det ≠ 0 ∧
      ∀ l a, v ((S * (S.submatrix g id)⁻¹) l a) ≤ 1 := by
  classical
  obtain ⟨minorRows, hg0, hMinorSpec⟩ := X.exists_injective_rows_det_ne_zero (fun l : ι => S l) (by
    intro c hc
    have h0 := (Fintype.linearIndependent_iff.mp hS) c (by
      funext l
      simpa [Finset.sum_apply, mul_comm] using hc l)
    funext b
    exact h0 b)
  let F : (κ ↪ ι) → ℝ := fun e => v (S.submatrix e id).det
  have : Nonempty (κ ↪ ι) := ⟨⟨minorRows, hg0⟩⟩
  obtain ⟨e0, he0⟩ := Finite.exists_max F
  have hpos : 0 < F e0 := lt_of_lt_of_le (v.pos hMinorSpec) (he0 ⟨minorRows, hg0⟩)
  have hA : (S.submatrix e0 id).det ≠ 0 := fun h => by simp [F, h] at hpos
  refine ⟨e0, e0.injective, hA, ?_⟩
  intro l a
  set A := S.submatrix e0 id with hADef
  set X := S * A⁻¹ with hLiftEq
  have hXMulA : X * A = S := by
    rw [hLiftEq, Matrix.mul_assoc, Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hA),
      Matrix.mul_one]
  have hRowExpand : S l = ∑ b, X l b • A b := by
    funext k
    rw [← hXMulA]
    simp [Matrix.mul_apply, Finset.sum_apply]
  have hDetUpdate : (A.updateRow a (S l)).det = X l a * A.det := by
    rw [hRowExpand, Matrix.det_updateRow_sum, smul_eq_mul]
  have hsub : A.updateRow a (S l) = S.submatrix (Function.update (⇑e0) a l) id := by
    ext i k
    by_cases h : i = a
    · subst h
      simp
    · simp [hADef, Matrix.updateRow_apply, h]
  have hle : v (A.updateRow a (S l)).det ≤ v A.det := by
    rw [hsub]
    by_cases hinj : Function.Injective (Function.update (⇑e0) a l)
    · exact he0 ⟨_, hinj⟩
    · obtain ⟨i, i', hii, hNonzero⟩ := Function.not_injective_iff.mp hinj
      rw [Matrix.det_zero_of_row_eq hNonzero (by funext k; simp [hii])]
      simp
  rw [hDetUpdate, map_mul] at hle
  have hDetPos8 : 0 < v A.det := v.pos hA
  by_contra hgt
  have hLtOfNotGe := lt_of_not_ge hgt
  nlinarith

namespace X

lemma cellsFromWires {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (v : AbsoluteValue L ℝ) (M' : Matrix ι ι L) (S T T1 : Matrix ι κ L) (A' : Matrix κ κ L)
    (la' : ι → L) (a' : ℝ) (g : κ → ι) (hg : Function.Injective g) (hι : 1 ≤ Fintype.card ι)
    (hTEntryLe : ∀ l b, v (T1 l b) ≤ 1) (hT : T = T1 * A')
    (hIntMem3 : M' * S = diagonal la' * M' * T)
    (hProdLe26 : ∀ I : Finset ι, I.card = Fintype.card κ → ∏ i ∈ I, v (la' i) ≤ a') :
    v M'.det * v (S.submatrix g id).det ≤
      detBoundFactor v (Fintype.card ι) * a' * (∏ i, nu2 v M' i) * v A'.det := by
  classical
  subst hT
  let C := {j : ι // j ∉ Set.range g}
  have hinj : Function.Injective (Sum.elim g (Subtype.val : C → ι)) :=
    Function.Injective.sumElim hg Subtype.val_injective (fun a j h => j.2 ⟨a, h⟩)
  have hsurj : Function.Surjective (Sum.elim g (Subtype.val : C → ι)) := by
    intro i
    by_cases h : i ∈ Set.range g
    · obtain ⟨a, rfl⟩ := h
      exact ⟨Sum.inl a, rfl⟩
    · exact ⟨Sum.inr ⟨i, h⟩, rfl⟩
  let e : κ ⊕ C ≃ ι := Equiv.ofBijective _ ⟨hinj, hsurj⟩
  have heInl : ∀ b, e (Sum.inl b) = g b := fun b => rfl
  have heInr : ∀ j : C, e (Sum.inr j) = j.1 := fun j => rfl
  have heSymmInl : ∀ b, e.symm (g b) = Sum.inl b := fun b => by
    rw [Equiv.symm_apply_eq]; rfl
  have heSymmInr : ∀ j : C, e.symm j.1 = Sum.inr j := fun j => by
    rw [Equiv.symm_apply_eq]; rfl
  let E : Matrix ι C L := Matrix.of fun l j => if l = j.1 then 1 else 0
  let P : Matrix ι (κ ⊕ C) L := fromCols S E
  have hP : (P.submatrix id e.symm).det = (S.submatrix g id).det := by
    rw [← Matrix.det_submatrix_equiv_self e]
    have hSubmatrixBlocks : (P.submatrix id e.symm).submatrix e e =
        fromBlocks (S.submatrix g id) 0 (S.submatrix Subtype.val id) (1 : Matrix C C L) := by
      ext (b | j) (b' | k)
      · simp [P, heInl, heSymmInl]
      · have hNonzero : g b ≠ k.1 := fun h => k.2 ⟨b, h⟩
        simp [P, E, heInl, hNonzero]
      · simp [P, heInr]
      · simp [P, E, heInr, heSymmInr, Matrix.one_apply]
        exact if_congr Subtype.ext_iff.symm rfl rfl
    rw [hSubmatrixBlocks, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one]
  let augmented : Matrix ι (κ ⊕ C) L := fromCols (diagonal la' * M' * T1) (M' * E)
  let B : Matrix (κ ⊕ C) (κ ⊕ C) L := fromBlocks A' 0 0 1
  have hProdEq : M' * P = augmented * B := by
    simp only [P, augmented, B, Matrix.mul_fromCols, Matrix.fromCols_mul_fromBlocks, hIntMem3]
    simp [Matrix.mul_assoc]
  have hDetProdEq : M'.det * (S.submatrix g id).det = (augmented.submatrix id e.symm).det * A'.det := by
    have h1 : M' * P.submatrix id e.symm = (M' * P).submatrix id e.symm := by
      ext i c
      simp [Matrix.mul_apply]
    have h2 : (augmented * B).submatrix id e.symm =
        augmented.submatrix id e.symm * B.submatrix e.symm e.symm :=
      Matrix.submatrix_mul augmented B id e.symm e.symm e.symm.bijective
    have h3 : (B.submatrix e.symm e.symm).det = A'.det := by
      rw [Matrix.det_submatrix_equiv_self e.symm B, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one,
        mul_one]
    rw [← hP, ← Matrix.det_mul, h1, hProdEq, h2, Matrix.det_mul, h3]
  have hentry : ∀ i c, v (augmented.submatrix id e.symm i c) ≤
      (if c ∈ Set.range g then v (la' i) * constantLift v (Fintype.card ι) else 1) * nu2 v M' i := by
    intro i c
    by_cases hc : c ∈ Set.range g
    · rw [if_pos hc]
      obtain ⟨b, rfl⟩ := hc
      have hSubmatrixEq : augmented.submatrix id e.symm i (g b) = la' i * (M' * T1) i b := by
        simp [augmented, heSymmInl, Matrix.mul_assoc, Matrix.diagonal_mul]
      rw [hSubmatrixEq, map_mul, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (v.nonneg _)
      have hs := abs_sum_le_of_forall_le v Finset.univ (fun l => M' i l * T1 l b) (nu2 v M' i)
        (rowSup_nonneg v M' i) (by
          intro l _
          rw [map_mul]
          calc v (M' i l) * v (T1 l b) ≤ nu2 v M' i * 1 :=
                mul_le_mul (abs_entry_le_row_sup v M' i l) (hTEntryLe l b) (v.nonneg _) (rowSup_nonneg v M' i)
            _ = nu2 v M' i := mul_one _)
      simpa [Matrix.mul_apply, Finset.card_univ] using hs
    · rw [if_neg hc, one_mul]
      have hSubmatrixEq : augmented.submatrix id e.symm i c = M' i c := by
        have h' := heSymmInr ⟨c, hc⟩
        simp [augmented, E, h', Matrix.mul_apply]
      rw [hSubmatrixEq]
      exact abs_entry_le_row_sup v M' i c
  have hCardFilter : ∀ σ : Equiv.Perm ι,
      (Finset.univ.filter (fun i => σ i ∈ Set.range g)).card = Fintype.card κ := by
    intro σ
    have hMapEq12 : Finset.univ.filter (fun i => σ i ∈ Set.range g) =
        (Finset.univ.map ⟨g, hg⟩).map σ.symm.toEmbedding := by
      ext i
      simp
    rw [hMapEq12, Finset.card_map, Finset.card_map, Finset.card_univ]
  have haNonneg : 0 ≤ a' :=
    le_trans (Finset.prod_nonneg fun i _ => v.nonneg _) (hProdLe26 _ (hCardFilter 1))
  have hc1 := one_le_constantLift v hι
  have hProdNuNonneg : 0 ≤ ∏ i, nu2 v M' i := Finset.prod_nonneg fun i _ => rowSup_nonneg v M' i
  have hLiftPowNonneg : 0 ≤ constantLift v (Fintype.card ι) ^ Fintype.card κ := pow_nonneg (by linarith) _
  have hPermProdLe : ∀ σ : Equiv.Perm ι, ∏ i, v (augmented.submatrix id e.symm i (σ i)) ≤
      a' * constantLift v (Fintype.card ι) ^ Fintype.card κ * ∏ i, nu2 v M' i := by
    intro σ
    calc ∏ i, v (augmented.submatrix id e.symm i (σ i))
        ≤ ∏ i, (if σ i ∈ Set.range g then v (la' i) * constantLift v (Fintype.card ι) else 1) *
            nu2 v M' i :=
          Finset.prod_le_prod₀ (fun i _ => v.nonneg _) (fun i _ => hentry i (σ i))
      _ = (∏ i ∈ Finset.univ.filter (fun i => σ i ∈ Set.range g), v (la' i)) *
            constantLift v (Fintype.card ι) ^ Fintype.card κ * ∏ i, nu2 v M' i := by
          rw [Finset.prod_mul_distrib, ← Finset.prod_filter, Finset.prod_mul_distrib,
            Finset.prod_const, hCardFilter σ]
      _ ≤ a' * constantLift v (Fintype.card ι) ^ Fintype.card κ * ∏ i, nu2 v M' i :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (hProdLe26 _ (hCardFilter σ)) hLiftPowNonneg) hProdNuNonneg
  have hB0 : 0 ≤ a' * constantLift v (Fintype.card ι) ^ Fintype.card κ * ∏ i, nu2 v M' i :=
    mul_nonneg (mul_nonneg haNonneg hLiftPowNonneg) hProdNuNonneg
  have hDetLe := abs_det_le_of_perm_prod_le v (augmented.submatrix id e.symm) _ hB0 hPermProdLe
  have hk : Fintype.card κ ≤ Fintype.card ι := Fintype.card_le_of_injective g hg
  have hLiftPowLe : constantLift v (Fintype.card ι) ^ Fintype.card κ ≤
      constantLift v (Fintype.card ι) ^ Fintype.card ι := pow_le_pow_right₀ hc1 hk
  have hf1 := one_le_constantLift v (Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero (Fintype.card ι)))
  have hbound : v (augmented.submatrix id e.symm).det ≤ detBoundFactor v (Fintype.card ι) * a' * ∏ i, nu2 v M' i := by
    rw [hadamardConst_eq_lift_mul_pow]
    calc v (augmented.submatrix id e.symm).det
        ≤ constantLift v (Fintype.card ι).factorial *
            (a' * constantLift v (Fintype.card ι) ^ Fintype.card κ * ∏ i, nu2 v M' i) := hDetLe
      _ ≤ constantLift v (Fintype.card ι).factorial *
            (a' * constantLift v (Fintype.card ι) ^ Fintype.card ι * ∏ i, nu2 v M' i) := by
          apply mul_le_mul_of_nonneg_left _ (by linarith)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLiftPowLe haNonneg) hProdNuNonneg
      _ = _ := by ring
  calc v M'.det * v (S.submatrix g id).det = v (augmented.submatrix id e.symm).det * v A'.det := by
        rw [← map_mul, ← map_mul, hDetProdEq]
    _ ≤ detBoundFactor v (Fintype.card ι) * a' * (∏ i, nu2 v M' i) * v A'.det :=
        mul_le_mul_of_nonneg_right hbound (v.nonneg _)

end X

theorem log_ratio_le_det_defects {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (v : AbsoluteValue L ℝ) (M M' : Matrix ι ι L) (S T : Matrix ι κ L)
    (hM : M.det ≠ 0) (hM' : M'.det ≠ 0)
    (hS : LinearIndependent L (fun a : κ => fun l : ι => S l a))
    (hT : LinearIndependent L (fun a : κ => fun l : ι => T l a))
    (la la' : ι → L) (hEigen20 : M * S = diagonal la * M * T)
    (hIntMem3 : M' * S = diagonal la' * M' * T) (a a' : ℝ) (ha : 0 < a)
    (hk : 1 ≤ Fintype.card κ)
    (hla : ∀ I : Finset ι, I.card = Fintype.card κ → a ≤ ∏ i ∈ I, v (la i))
    (hProdLe26 : ∀ I : Finset ι, I.card = Fintype.card κ → ∏ i ∈ I, v (la' i) ≤ a') :
    Real.log a - Real.log a' ≤
      X.logDetDefect3 v M + X.logDetDefect3 v M' + 2 * Real.log (X.detBoundFactor v (Fintype.card ι)) := by
  classical
  obtain ⟨g, hg, hA, hS1⟩ := exists_bounded_normalized_minor v S hS
  obtain ⟨g', hg', hA', hTEntryLe⟩ := exists_bounded_normalized_minor v T hT
  have hCardLe : Fintype.card κ ≤ Fintype.card ι := Fintype.card_le_of_injective g hg
  have hι : 1 ≤ Fintype.card ι := le_trans hk hCardLe
  have hSFactor : S = (S * (S.submatrix g id)⁻¹) * S.submatrix g id := by
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hA), Matrix.mul_one]
  have hTFactor : T = (T * (T.submatrix g' id)⁻¹) * T.submatrix g' id := by
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hA'), Matrix.mul_one]
  have hLaNeZero : ∀ i, la i ≠ 0 := by
    intro i hi
    obtain ⟨J, hJSubset, hJCard⟩ := Finset.exists_subset_card_eq (s := Finset.univ.erase i)
      (n := Fintype.card κ - 1) (by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]; omega)
    have hiNotMemJ : i ∉ J := fun h => by simpa using hJSubset h
    have hc : (insert i J).card = Fintype.card κ := by
      rw [Finset.card_insert_of_notMem hiNotMemJ, hJCard]; omega
    have h := hla _ hc
    rw [Finset.prod_insert hiNotMemJ, hi, map_zero, zero_mul] at h
    linarith
  have H1 := X.cellsFromWires v M' S T (T * (T.submatrix g' id)⁻¹) (T.submatrix g' id) la' a' g hg hι
    hTEntryLe hTFactor hIntMem3 hProdLe26
  have hMTEq : M * T = diagonal la⁻¹ * M * S := by
    have hd : diagonal la⁻¹ * diagonal la = 1 := by
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1
      funext i
      simp [hLaNeZero i]
    rw [Matrix.mul_assoc, hEigen20, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hd, Matrix.one_mul]
  have hProdLe6 : ∀ I : Finset ι, I.card = Fintype.card κ → ∏ i ∈ I, v (la⁻¹ i) ≤ a⁻¹ := by
    intro I hI
    have hinv : ∏ i ∈ I, v (la⁻¹ i) = (∏ i ∈ I, v (la i))⁻¹ := by
      rw [← Finset.prod_inv_distrib]
      simp [map_inv₀]
    rw [hinv]
    exact inv_anti₀ ha (hla I hI)
  have H2 := X.cellsFromWires v M T S (S * (S.submatrix g id)⁻¹) (S.submatrix g id) la⁻¹ a⁻¹ g' hg' hι
    hS1 hSFactor hMTEq hProdLe6
  have hDetPos8 := v.pos hA
  have hvA := v.pos hA'
  have hvMPos := v.pos hM
  have hvM := v.pos hM'
  have hP : 0 < ∏ i, X.nu2 v M i := Finset.prod_pos fun i _ => X.rowSup_pos_of_det_ne_zero v M hM i
  have hP' : 0 < ∏ i, X.nu2 v M' i :=
    Finset.prod_pos fun i _ => X.rowSup_pos_of_det_ne_zero v M' hM' i
  have hka := X.hadamardConst_pos v hι
  have hK2 : 0 < X.detBoundFactor v (Fintype.card ι) ^ 2 := pow_pos hka 2
  have hScalePos : 0 < X.detBoundFactor v (Fintype.card ι) ^ 2 * a⁻¹ := mul_pos hK2 (inv_pos.mpr ha)
  have hScaleProdPos : 0 < X.detBoundFactor v (Fintype.card ι) ^ 2 * a⁻¹ * ∏ i, X.nu2 v M i := mul_pos hScalePos hP
  have hQ : 0 < X.detBoundFactor v (Fintype.card ι) ^ 2 * a⁻¹ * (∏ i, X.nu2 v M i) * ∏ i, X.nu2 v M' i :=
    mul_pos hScaleProdPos hP'
  have key : (v M.det * v M'.det) * (v (S.submatrix g id).det * v (T.submatrix g' id).det) ≤
      (a' * (X.detBoundFactor v (Fintype.card ι) ^ 2 * a⁻¹ * (∏ i, X.nu2 v M i) * ∏ i, X.nu2 v M' i)) *
        (v (S.submatrix g id).det * v (T.submatrix g' id).det) := by
    have h := mul_le_mul H1 H2 (mul_nonneg (v.nonneg _) (v.nonneg _))
      (le_trans (mul_nonneg (v.nonneg _) (v.nonneg _)) H1)
    calc (v M.det * v M'.det) * (v (S.submatrix g id).det * v (T.submatrix g' id).det)
        = (v M'.det * v (S.submatrix g id).det) * (v M.det * v (T.submatrix g' id).det) := by
          ring
      _ ≤ _ := h
      _ = _ := by ring
  have hCancelled := le_of_mul_le_mul_right key (mul_pos hDetPos8 hvA)
  have hlhs : 0 < v M.det * v M'.det := mul_pos hvMPos hvM
  have ha' : 0 < a' := by
    by_contra h
    have h' := mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt h) hQ.le
    linarith
  have hLogLe := Real.log_le_log hlhs hCancelled
  rw [Real.log_mul hvMPos.ne' hvM.ne', Real.log_mul ha'.ne' hQ.ne', Real.log_mul hScaleProdPos.ne' hP'.ne',
    Real.log_mul hScalePos.ne' hP.ne', Real.log_mul hK2.ne' (inv_pos.mpr ha).ne', Real.log_pow,
    Real.log_inv, Real.log_prod (fun i _ => (X.rowSup_pos_of_det_ne_zero v M hM i).ne'),
    Real.log_prod (fun i _ => (X.rowSup_pos_of_det_ne_zero v M' hM' i).ne')] at hLogLe
  unfold X.logDetDefect3
  push_cast at hLogLe
  linarith

end TwoEmbeddingInterpolation
