/- Reading edition
Characterizes membership in block sums, reindexings, projections, intersections and
repeated copies of submodule systems, then derives reindexing identities such as
commutativity, associativity and empty-index collapse.
-/

module
public import P.Auxiliary.C.ConeInputHeightAxiomsPart2

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
namespace ArithmeticModel
namespace PointFamily
variable {A : ArithmeticModel} {ι κ μ ν : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]

omit [Fintype ι] in
theorem sub_ext {S T : A.M.Sub ι} (h : ∀ x, x ∈ S.1 ↔ x ∈ T.1) : S = T := SubmoduleModel.Sub.ext h

omit [Fintype κ] in
theorem arithmeticAction_permMatrix (e : ι ≃ κ) (x : ι → A.M.W) : AuxiliaryTheory.act2 A.M.W (equivMatrix ℚ e) x = x ∘ e.symm := by
  classical
  funext k; simp [arithmeticAction_apply, equivMatrix, ← Equiv.eq_symm_apply]

theorem arithmeticAction_fstProjection (x : ι ⊕ κ → A.M.W) : AuxiliaryTheory.act2 A.M.W (intMatrixCast ℚ (projLeft ι κ)) x = x ∘ Sum.inl := by
  funext i; simp [arithmeticAction_apply, intMatrixCast, projLeft]

omit [Fintype ι] in
theorem arithmeticAction_sndInclusion (x : κ → A.M.W) : AuxiliaryTheory.act2 A.M.W (intMatrixCast ℚ (inclRight ι κ)) x = Sum.elim (0 : ι → A.M.W) x := by
  classical
  funext j; rcases j with i | k <;> simp [arithmeticAction_apply, intMatrixCast, inclRight]

theorem mem_bot2 {x : ι → A.M.W} : x ∈ (⊥ : A.M.Sub ι).1 ↔ x = 0 := Submodule.mem_bot _

theorem mem_blockSum {S : A.M.Sub ι} {T : A.M.Sub κ} {x : ι ⊕ κ → A.M.W} :
    x ∈ (blockSum2 S T).1 ↔ x ∘ Sum.inl ∈ S.1 ∧ x ∘ Sum.inr ∈ T.1 := Iff.rfl

theorem mem_reindex {e : ι ≃ κ} {S : A.M.Sub ι} {x : κ → A.M.W} : x ∈ (perm_matrix e S).1 ↔ x ∘ e ∈ S.1 := by
  rw [SubmoduleModel.Sub.mem_map2]
  refine ⟨?_, fun h => ⟨x ∘ e, h, by rw [arithmeticAction_permMatrix]; funext k; simp⟩⟩
  rintro ⟨y, hy, rfl⟩
  simpa [arithmeticAction_permMatrix, Function.comp_def] using hy

theorem mem_flat {S : A.M.Sub (ι ⊕ κ)} {x : κ → A.M.W} : x ∈ (flat S).1 ↔ Sum.elim (0 : ι → A.M.W) x ∈ S.1 := by
  rw [SubmoduleModel.Sub.mem_comap2, arithmeticAction_sndInclusion]

theorem mem_fstProjection {S : A.M.Sub (ι ⊕ κ)} {x : ι → A.M.W} : x ∈ (sharp_inequalities_and_all_degrees S).1 ↔ ∃ z, Sum.elim x z ∈ S.1 := by
  rw [SubmoduleModel.Sub.mem_map2]
  refine ⟨fun ⟨y, hy, h⟩ => ⟨y ∘ Sum.inr, ?_⟩, fun ⟨z, hz⟩ => ⟨_, hz, by rw [arithmeticAction_fstProjection (A := A)]; exact Sum.elim_comp_inl x z⟩⟩
  rw [← h, arithmeticAction_fstProjection (A := A) y, Sum.elim_comp_inl_inr]; exact hy

theorem mem_iInf_iff {B : κ → A.M.Sub ι} {x : ι → A.M.W} : x ∈ (⨅ j, B j).1 ↔ ∀ j, x ∈ (B j).1 := by
  let C : A.M.Sub ι := ⟨⨅ j, (B j).1, A.M.toSubmoduleModel.iInf_mem fun j => (B j).2⟩
  have hC : IsGLB (Set.range B) C := ⟨by rintro _ ⟨j, rfl⟩; exact (iInf_le (fun j => (B j).1) j : (⨅ j, (B j).1) ≤ (B j).1),
    fun D hD => (le_iInf fun j => hD ⟨j, rfl⟩ : D.1 ≤ ⨅ j, (B j).1)⟩
  rw [isGLB_iInf.unique hC]; exact Submodule.mem_iInf _

theorem mem_sigmaTensor_iff {U : ι → A.M.Sub Unit} {x : ι → A.M.W} :
    x ∈ (LocalModels.productSub U).1 ↔ ∀ j, (fun _ : Unit => x j) ∈ (U j).1 := by
  classical
  rw [LocalModels.productSub, mem_iInf_iff]; refine forall_congr' fun j => ?_
  change AuxiliaryTheory.act2 A.M.W _ x ∈ (U j).1 ↔ _
  congr! 1; funext u; simp [act2]

theorem mem_repeatedCopies_iff {n : ℕ} {S : A.M.Sub ι} {x : ι × Fin n → A.M.W} :
    x ∈ (replicate2 n S).1 ↔ ∀ j, (fun i => x (i, j)) ∈ S.1 := SubmoduleModel.Sub.mem_pi2

variable {S : A.M.Sub ι} {T : A.M.Sub κ} {V : A.M.Sub μ}

theorem perm_matrix_refl : perm_matrix (Equiv.refl ι) S = S := sub_ext fun x => by rw [mem_reindex]; rfl

theorem perm_matrix_trans (e : ι ≃ κ) (f : κ ≃ μ) : perm_matrix (e.trans f) S = perm_matrix f (perm_matrix e S) := sub_ext fun x => by rw [mem_reindex, mem_reindex, mem_reindex]; rfl

theorem perm_matrix_symm_of_eq {e : ι ≃ κ} (h : perm_matrix e S = T) : perm_matrix e.symm T = S := by
  subst h
  exact sub_ext fun x => by
    rw [mem_reindex, mem_reindex, Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]

theorem perm_matrix_sumCongr_directSum {ι' κ' : Type} [Fintype ι'] [Fintype κ'] (e : ι ≃ ι') (f : κ ≃ κ') :
    perm_matrix (e.sumCongr f) (blockSum2 S T) = blockSum2 (perm_matrix e S) (perm_matrix f T) := sub_ext fun x => by
  rw [mem_reindex, mem_blockSum, mem_blockSum, mem_reindex, mem_reindex]
  rfl

theorem perm_matrix_sumComm_directSum : perm_matrix (Equiv.sumComm ι κ) (blockSum2 S T) = blockSum2 T S := sub_ext fun x => by
  rw [mem_reindex, mem_blockSum, mem_blockSum]
  exact and_comm

theorem perm_matrix_sumAssoc_directSum : perm_matrix (Equiv.sumAssoc ι κ μ) (blockSum2 (blockSum2 S T) V) = blockSum2 S (blockSum2 T V) := sub_ext fun x => by
  rw [mem_reindex, mem_blockSum, mem_blockSum, mem_blockSum, mem_blockSum, and_assoc]
  rfl

def sumLeftComm (ι κ μ : Type) : ι ⊕ (κ ⊕ μ) ≃ κ ⊕ (ι ⊕ μ) where
  toFun := Sum.elim (Sum.inr ∘ Sum.inl) (Sum.elim Sum.inl (Sum.inr ∘ Sum.inr))
  invFun := Sum.elim (Sum.inr ∘ Sum.inl) (Sum.elim Sum.inl (Sum.inr ∘ Sum.inr))
  left_inv := by rintro (_ | _ | _) <;> rfl
  right_inv := by rintro (_ | _ | _) <;> rfl

theorem perm_matrix_sumLeftComm_directSum : perm_matrix (sumLeftComm ι κ μ) (blockSum2 S (blockSum2 T V)) = blockSum2 T (blockSum2 S V) := sub_ext fun x => by
  rw [mem_reindex, mem_blockSum, mem_blockSum, mem_blockSum, mem_blockSum]
  exact and_left_comm

theorem perm_matrix_sumEmpty_directSum [IsEmpty κ] : perm_matrix (Equiv.sumEmpty ι κ) (blockSum2 S T) = S := sub_ext fun x => by
  rw [mem_reindex, mem_blockSum]
  have h0 : (x ∘ ⇑(Equiv.sumEmpty ι κ)) ∘ Sum.inr = 0 := funext fun k => isEmptyElim k
  rw [h0]
  exact and_iff_left T.1.zero_mem

omit [Fintype ι] in
theorem eq_of_isEmpty [IsEmpty ι] (S S' : A.M.Sub ι) : S = S' := sub_ext fun x => by
  rw [Subsingleton.elim x 0]
  exact iff_of_true S.1.zero_mem S'.1.zero_mem

theorem sigmaTensor_sum_elim (U : ι → A.M.Sub Unit) (U' : κ → A.M.Sub Unit) :
    LocalModels.productSub (Sum.elim U U') = blockSum2 (LocalModels.productSub U) (LocalModels.productSub U') := sub_ext fun x => by
  rw [mem_sigmaTensor_iff, mem_blockSum, mem_sigmaTensor_iff, mem_sigmaTensor_iff, Sum.forall]
  rfl

theorem perm_matrix_sigmaTensor (e : ι ≃ κ) (U : ι → A.M.Sub Unit) : perm_matrix e (LocalModels.productSub U) = LocalModels.productSub (U ∘ e.symm) := sub_ext fun x => by
  rw [mem_reindex, mem_sigmaTensor_iff, mem_sigmaTensor_iff]
  exact ⟨fun h k => by simpa using h (e.symm k), fun h i => by simpa using h (e i)⟩

theorem constPow_unit_eq (U : A.M.Sub Unit) : LocalModels.productSub (fun _ : Unit => U) = U := sub_ext fun x => by
  rw [mem_sigmaTensor_iff]
  exact ⟨fun h => h (), fun h _ => h⟩

theorem sigmaTensor_bot : LocalModels.productSub (fun _ : ι => (⊥ : A.M.Sub Unit)) = ⊥ := sub_ext fun x => by
  rw [mem_sigmaTensor_iff, mem_bot2]
  exact ⟨fun h => funext fun i => congrFun (mem_bot2.1 (h i)) (), by rintro rfl j; exact mem_bot2.2 rfl⟩

def sumProdFinSuccEquiv2 (ι : Type) (n : ℕ) : ι ⊕ ι × Fin n ≃ ι × Fin (n + 1) where
  toFun := Sum.elim (fun i => (i, 0)) fun p => (p.1, p.2.succ)
  invFun p := Fin.cases (Sum.inl p.1) (fun j => Sum.inr (p.1, j)) p.2
  left_inv := by rintro (_ | _) <;> rfl
  right_inv := by
    rintro ⟨i, j⟩
    cases j using Fin.cases <;> rfl

theorem repeatedCopies_succ (n : ℕ) : perm_matrix (sumProdFinSuccEquiv2 ι n) (blockSum2 S (replicate2 n S)) = replicate2 (n + 1) S := sub_ext fun x => by
  rw [mem_reindex, mem_blockSum, mem_repeatedCopies_iff, mem_repeatedCopies_iff, Fin.forall_fin_succ]
  rfl

variable {Q : A.M.Sub (ι ⊕ κ)} {T' : A.M.Sub ν}

theorem flat_permuted_directSum : flat (perm_matrix (Equiv.sumSumSumComm ι κ μ ν) (blockSum2 Q (blockSum2 V T'))) = blockSum2 (flat Q) T' := sub_ext fun x => by
  rw [mem_flat, mem_reindex, mem_blockSum, mem_blockSum, mem_blockSum, mem_flat]
  have h1 : (Sum.elim (0 : ι ⊕ μ → A.M.W) x ∘ ⇑(Equiv.sumSumSumComm ι κ μ ν)) ∘ Sum.inl =
      Sum.elim (0 : ι → A.M.W) (x ∘ Sum.inl) := by funext j; rcases j with i | k <;> rfl
  have h2 : ((Sum.elim (0 : ι ⊕ μ → A.M.W) x ∘ ⇑(Equiv.sumSumSumComm ι κ μ ν)) ∘ Sum.inr) ∘ Sum.inl = 0 :=
    funext fun _ => rfl
  have h3 : ((Sum.elim (0 : ι ⊕ μ → A.M.W) x ∘ ⇑(Equiv.sumSumSumComm ι κ μ ν)) ∘ Sum.inr) ∘ Sum.inr =
      x ∘ Sum.inr := funext fun _ => rfl
  rw [h1, h2, h3]
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, V.1.zero_mem, h.2⟩⟩

theorem leftProjection_permuted_directSum : sharp_inequalities_and_all_degrees (perm_matrix (Equiv.sumSumSumComm ι κ μ ν) (blockSum2 Q (blockSum2 V T'))) = blockSum2 (sharp_inequalities_and_all_degrees Q) V := sub_ext fun x => by
  rw [mem_fstProjection, mem_blockSum, mem_fstProjection]
  constructor
  · rintro ⟨z, hz⟩
    rw [mem_reindex, mem_blockSum, mem_blockSum] at hz
    refine ⟨⟨z ∘ Sum.inl, ?_⟩, ?_⟩
    · convert hz.1 using 1
      funext j; rcases j with i | k <;> rfl
    · convert hz.2.1 using 1
      funext m; rfl
  · rintro ⟨⟨w, hw⟩, hRightComponent⟩
    refine ⟨Sum.elim w 0, ?_⟩
    rw [mem_reindex, mem_blockSum, mem_blockSum]
    refine ⟨?_, ?_, ?_⟩
    · convert hw using 1
      funext j; rcases j with i | k <;> rfl
    · exact hRightComponent
    · convert T'.1.zero_mem using 1
      funext n; rfl

omit [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν] in
theorem leftProjectionMatrix_sum : projLeft (ι ⊕ μ) (κ ⊕ ν) = (Matrix.fromBlocks (projLeft ι κ) 0 0 (projLeft μ ν)).submatrix
    (Equiv.refl _).symm (Equiv.sumSumSumComm ι κ μ ν).symm := by
  ext r c
  rcases r with i | m <;> rcases c with (i' | m') | (k' | n') <;>
    simp [projLeft, Matrix.fromBlocks, Matrix.submatrix, Equiv.sumSumSumComm] <;> split_ifs <;> simp_all

theorem leftProjectionMatrix_mul_fromRows [DecidableEq ι] (t : Matrix κ ι ℤ) :
    projLeft κ ι * Matrix.fromRows t (1 : Matrix ι ι ℤ) = t := by
  ext k i
  simp [Matrix.mul_apply, projLeft, Matrix.fromRows_apply_inl]

end PointFamily
end ArithmeticModel
end AuxiliaryTheory
