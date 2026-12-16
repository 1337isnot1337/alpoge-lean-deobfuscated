/- Reading edition
Characterizes membership in reindexed, blockSum2, flat, left-projected, productSub,
and replicate2 submodules, proves reindexing laws and projLeft matrix identities.
-/

module

public import P.Auxiliary.C.ConeInputHeightAxioms

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
namespace ArithmeticModel
namespace SubmoduleReindexing
variable {A : ArithmeticModel} {ι κ μ ν : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]

omit [Fintype ι] in
theorem sub_ext {S T : A.M.Sub ι} (h : ∀ x, x ∈ S.1 ↔ x ∈ T.1) : S = T := Subtype.ext (Submodule.ext h)

omit [Fintype κ] in
theorem matrixAction_equivMatrix2 (e : ι ≃ κ) (x : ι → A.M.W) : AuxiliaryTheory.matrixAction A.M.W (equivMatrix ℚ e) x = x ∘ e.symm := by
  funext k
  classical
  simp [AuxiliaryTheory.matrixAction, equivMatrix, ← Equiv.eq_symm_apply]

theorem matrixAction_fstProjection (x : ι ⊕ κ → A.M.W) : AuxiliaryTheory.matrixAction A.M.W (intMatrixCast ℚ
    (projLeft ι κ)) x = x ∘ Sum.inl := by
  funext i
  simp [AuxiliaryTheory.matrixAction, projLeft]

omit [Fintype ι] in
theorem matrixAction_sndInclusion (x : κ → A.M.W) : AuxiliaryTheory.matrixAction A.M.W (intMatrixCast ℚ (inclRight ι κ)) x =
    Sum.elim (0 : ι → A.M.W) x := by
  classical
  funext j
  cases j <;> simp [AuxiliaryTheory.matrixAction, inclRight, Sum.inr.injEq]

theorem mem_bot2 {x : ι → A.M.W} : x ∈ (⊥ : A.M.Sub ι).1 ↔ x = 0 := Submodule.mem_bot ℚ

theorem mem_blockSum {S : A.M.Sub ι} {T : A.M.Sub κ} {x : ι ⊕ κ → A.M.W} :
    x ∈ (blockSum2 S T).1 ↔ x ∘ Sum.inl ∈ S.1 ∧ x ∘ Sum.inr ∈ T.1 := Iff.rfl

theorem mem_reindex {e : ι ≃ κ} {S : A.M.Sub ι} {x : κ → A.M.W} : x ∈ (reindexSub e S).1 ↔ x ∘ e ∈ S.1 := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [matrixAction_equivMatrix2]
    simpa [Function.comp_def] using hz
  · intro h
    exact ⟨x ∘ e, h, by rw [matrixAction_equivMatrix2]; funext k; simp⟩

theorem mem_flat {S : A.M.Sub (ι ⊕ κ)} {x : κ → A.M.W} : x ∈ (flat S).1 ↔ Sum.elim (0 : ι → A.M.W) x ∈ S.1 := by
  rw [← matrixAction_sndInclusion]
  rfl

theorem mem_fstProjection {S : A.M.Sub (ι ⊕ κ)} {x : ι → A.M.W} : x ∈ (leftProjectionImage S).1 ↔
    ∃ z, Sum.elim x z ∈ S.1 := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨z ∘ Sum.inr, ?_⟩
    rwa [matrixAction_fstProjection, Sum.elim_comp_inl_inr]
  · rintro ⟨z, hz⟩
    exact ⟨_, hz, by rw [matrixAction_fstProjection]; rfl⟩

theorem mem_iInf_iff {B : κ → A.M.Sub ι} {x : ι → A.M.W} : x ∈ (⨅ j, B j).1 ↔ ∀ j, x ∈ (B j).1 := by
  classical
  have key : ∀ s : Finset κ, x ∈ (s.inf B).1 ↔ ∀ j ∈ s, x ∈ (B j).1 := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact iff_of_true Submodule.mem_top (by simp)
    | insert j s _ ih =>
      rw [Finset.inf_insert, Finset.forall_mem_insert, ← ih]
      exact Submodule.mem_inf
  rw [← Finset.inf_univ_eq_iInf, key]
  simp

theorem mem_productSub_iff {U : ι → A.M.Sub Unit} {x : ι → A.M.W} :
    x ∈ (LocalModels.productSub U).1 ↔ ∀ j, (fun _ : Unit => x j) ∈ (U j).1 := by
  rw [LocalModels.productSub, mem_iInf_iff]
  refine forall_congr' fun j => ?_
  change AuxiliaryTheory.matrixAction A.M.W _ x ∈ (U j).1 ↔ _
  congr! 1
  classical
  funext u
  simp [AuxiliaryTheory.matrixAction]

theorem mem_repeatedCopies_iff {n : ℕ} {S : A.M.Sub ι} {x : ι × Fin n → A.M.W} :
    x ∈ (replicate2 n S).1 ↔ ∀ j, (fun i => x (i, j)) ∈ S.1 := by
  simp only [replicate2, SubmoduleModel.Sub.stack, Submodule.mem_iInf]
  rfl

variable {S : A.M.Sub ι} {T : A.M.Sub κ} {V : A.M.Sub μ}

theorem reindexSub_refl : reindexSub (Equiv.refl ι) S = S := sub_ext fun _ => mem_reindex

theorem reindexSub_trans (e : ι ≃ κ) (f : κ ≃ μ) : reindexSub (e.trans f) S = reindexSub f (reindexSub e S) :=
  sub_ext fun _ => by simp only [mem_reindex]; rfl

theorem reindexSub_symm_of_eq {e : ι ≃ κ} (h : reindexSub e S = T) : reindexSub e.symm T = S := by
  rw [← h, ← reindexSub_trans, Equiv.self_trans_symm, reindexSub_refl]

theorem reindexSub_sumCongr_directSum {ι' κ' : Type} [Fintype ι'] [Fintype κ'] (e : ι ≃ ι') (f : κ ≃ κ') :
    reindexSub (e.sumCongr f) (blockSum2 S T) = blockSum2 (reindexSub e S) (reindexSub f T) :=
  sub_ext fun _ => by simp only [mem_reindex, mem_blockSum]; rfl

theorem reindexSub_sumComm_directSum : reindexSub (Equiv.sumComm ι κ) (blockSum2 S T) = blockSum2 T S :=
  sub_ext fun _ => by simp only [mem_reindex, mem_blockSum]; exact and_comm

theorem reindexSub_sumAssoc_directSum : reindexSub (Equiv.sumAssoc ι κ μ) (blockSum2 (blockSum2 S T) V) = blockSum2 S (blockSum2 T V) :=
  sub_ext fun _ => by simp only [mem_reindex, mem_blockSum]; exact and_assoc

def sumLeftComm (ι κ μ : Type) : ι ⊕ (κ ⊕ μ) ≃ κ ⊕ (ι ⊕ μ) where
  toFun := Sum.elim (Sum.inr ∘ Sum.inl) (Sum.elim Sum.inl (Sum.inr ∘ Sum.inr))
  invFun := Sum.elim (Sum.inr ∘ Sum.inl) (Sum.elim Sum.inl (Sum.inr ∘ Sum.inr))
  left_inv := by rintro (_ | _ | _) <;> rfl
  right_inv := by rintro (_ | _ | _) <;> rfl

theorem reindexSub_sumLeftComm_directSum : reindexSub (sumLeftComm ι κ μ) (blockSum2 S (blockSum2 T V)) = blockSum2 T (blockSum2 S V) :=
  sub_ext fun _ => by simp only [mem_reindex, mem_blockSum]; exact and_left_comm

theorem reindexSub_sumEmpty_directSum [IsEmpty κ] : reindexSub (Equiv.sumEmpty ι κ) (blockSum2 S T) = S := by
  refine sub_ext fun x => ?_
  rw [mem_reindex, mem_blockSum, Subsingleton.elim (_ ∘ Sum.inr) (0 : κ → A.M.W)]
  exact and_iff_left T.1.zero_mem

omit [Fintype ι] in
theorem eq_of_isEmpty [IsEmpty ι] (S S' : A.M.Sub ι) : S = S' := by
  refine sub_ext fun x => ?_
  rw [Subsingleton.elim x 0]
  exact iff_of_true S.1.zero_mem S'.1.zero_mem

theorem productSub_sum_elim (U : ι → A.M.Sub Unit) (U' : κ → A.M.Sub Unit) :
    LocalModels.productSub (Sum.elim U U') = blockSum2 (LocalModels.productSub U) (LocalModels.productSub U') :=
  sub_ext fun _ => by simp only [mem_blockSum, mem_productSub_iff, Sum.forall]; rfl

theorem reindexSub_productSub (e : ι ≃ κ) (U : ι → A.M.Sub Unit) : reindexSub e (LocalModels.productSub U) =
    LocalModels.productSub (U ∘ e.symm) := by
  refine sub_ext fun x => ?_
  simp only [mem_reindex, mem_productSub_iff]
  exact ⟨fun h k => by simpa using h (e.symm k), fun h i => by simpa using h (e i)⟩

theorem productSub_unit_eq (U : A.M.Sub Unit) : LocalModels.productSub (fun _ : Unit => U) = U := by
  refine sub_ext fun x => ?_
  rw [mem_productSub_iff, Unique.forall_iff]

theorem productSub_bot : LocalModels.productSub (fun _ : ι => (⊥ : A.M.Sub Unit)) = ⊥ := by
  refine sub_ext fun x => ?_
  simp only [mem_productSub_iff, mem_bot2, funext_iff, Pi.zero_apply, forall_const]

def sumProdFinSuccEquiv2 (ι : Type) (n : ℕ) : ι ⊕ ι × Fin n ≃ ι × Fin (n + 1) where
  toFun := Sum.elim (fun i => (i, 0)) fun p => (p.1, p.2.succ)
  invFun p := Fin.cases (Sum.inl p.1) (fun j => Sum.inr (p.1, j)) p.2
  left_inv := by rintro (_ | _) <;> rfl
  right_inv := by
    rintro ⟨i, j⟩
    cases j using Fin.cases <;> rfl

theorem repeatedCopies_succ (n : ℕ) : reindexSub (sumProdFinSuccEquiv2 ι n) (blockSum2 S (replicate2 n S)) = replicate2 (n + 1) S :=
  sub_ext fun _ => by simp only [mem_reindex, mem_blockSum, mem_repeatedCopies_iff, Fin.forall_fin_succ]; rfl

variable {Q : A.M.Sub (ι ⊕ κ)} {T' : A.M.Sub ν}

theorem flat_permuted_directSum : flat (reindexSub (Equiv.sumSumSumComm ι κ μ ν) (blockSum2 Q (blockSum2 V T'))) =
    blockSum2 (flat Q) T' := by
  refine sub_ext fun x => ?_
  simp only [mem_flat, mem_reindex, mem_blockSum]
  refine and_congr (iff_of_eq ?_) (and_iff_right V.1.zero_mem)
  congr 1
  funext j
  cases j <;> rfl

theorem leftProjection_permuted_directSum : leftProjectionImage (reindexSub (Equiv.sumSumSumComm ι κ μ ν)
    (blockSum2 Q (blockSum2 V T'))) = blockSum2 (leftProjectionImage Q) V := by
  refine sub_ext fun x => ?_
  simp only [mem_fstProjection, mem_reindex, mem_blockSum]
  constructor
  · rintro ⟨z, hQ, hV, -⟩
    refine ⟨⟨z ∘ Sum.inl, ?_⟩, hV⟩
    convert hQ using 1
    funext j
    cases j <;> rfl
  · rintro ⟨⟨z, hQ⟩, hV⟩
    refine ⟨Sum.elim z 0, ?_, hV, T'.1.zero_mem⟩
    convert hQ using 1
    funext j
    cases j <;> rfl

omit [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν] in
theorem leftProjectionMatrix_sum : projLeft (ι ⊕ μ) (κ ⊕ ν) = (Matrix.fromBlocks (projLeft ι κ) 0 0 (projLeft μ ν)).submatrix
    (Equiv.refl _).symm (Equiv.sumSumSumComm ι κ μ ν).symm := by
  classical
  ext (i | i) ((j | j) | (j | j)) <;> simp [projLeft, Sum.inl.injEq, Sum.inr.injEq]

theorem leftProjectionMatrix_mul_fromRows [DecidableEq ι] (t : Matrix κ ι ℤ) :
    projLeft κ ι * Matrix.fromRows t (1 : Matrix ι ι ℤ) = t := by
  classical
  ext k i
  simp [projLeft, Matrix.mul_apply]

end SubmoduleReindexing
end ArithmeticModel
end AuxiliaryTheory
