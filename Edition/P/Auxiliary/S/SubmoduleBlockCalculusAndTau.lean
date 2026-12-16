/- Reading edition
For generated S and injective integer t, multiplying t by a positive integer q
increases τ by dim(S) log q. Renaming coordinates preserves τ and block sums add it.
-/

module

public import P.Auxiliary.F.FrobeniusLiftsAndPrimeDefects
public import P.Auxiliary.C.ConeBoundsAndFiniteWitnesses

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.GeneratedSubmoduleCone
open ArithmeticModel

variable {A : ArithmeticModel} {ι κ μ ι' κ' : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ι'] [Fintype κ']

section MatrixAction
variable {R W : Type} [CommRing R] [AddCommGroup W] [Module R W]

omit [Fintype κ] in
theorem matrixAction_apply (t : Matrix κ ι R) (x : ι → W) (k : κ) : matrixAction W t x k = ∑ i, t k i • x i := rfl

omit [Fintype μ] in
theorem matrixAction_mul_apply (s : Matrix μ κ R) (t : Matrix κ ι R) (x : ι → W) : matrixAction W (s * t) x = matrixAction W s (matrixAction W t x) := by
  ext m
  simp only [matrixAction_apply, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
  exact Finset.sum_comm

omit [Fintype κ] in
theorem matrixAction_equivMatrix2 (e : ι ≃ κ) (x : ι → W) : matrixAction W (equivMatrix R e) x = x ∘ e.symm := by
  ext k
  rw [matrixAction_apply, Finset.sum_eq_single (e.symm k)]
  · simp [equivMatrix]
  · intro i _ hi
    have : e i ≠ k := fun h => hi (by rw [← h, e.symm_apply_apply])
    simp [equivMatrix, this]
  · simp

omit [Fintype κ] [Fintype κ'] in
theorem matrixAction_fromBlocks (t : Matrix κ ι R) (t' : Matrix κ' ι' R) (x : ι ⊕ ι' → W) :
    matrixAction W (Matrix.fromBlocks t 0 0 t') x = Sum.elim (matrixAction W t (x ∘ .inl)) (matrixAction W t' (x ∘ .inr)) := by
  ext (k | k) <;> simp [matrixAction_apply]

theorem matrixAction_fstProjection (x : ι ⊕ κ → W) : matrixAction W (intMatrixCast R (projLeft ι κ)) x = x ∘ .inl := by
  ext i
  rw [matrixAction_apply, Finset.sum_eq_single (.inl i)]
  · simp [projLeft]
  · intro j _ hj
    simp [projLeft, hj]
  · simp

omit [Fintype ι] in
theorem matrixAction_sndInclusion (x : κ → W) : matrixAction W (intMatrixCast R (inclRight ι κ)) x = Sum.elim (fun _ => 0) x := by
  ext (i | k)
  · simp [matrixAction_apply, inclRight]
  · rw [matrixAction_apply, Finset.sum_eq_single k]
    · simp [inclRight]
    · intro j _ hj
      simp [inclRight, hj.symm]
    · simp
end MatrixAction

omit [Fintype ι] in
theorem sub_ext {S S' : A.M.Sub ι} (h : ∀ x, x ∈ S.1 ↔ x ∈ S'.1) : S = S' := Subtype.ext (Submodule.ext h)

theorem mem_map2 {t : Matrix κ ι ℚ} {S : A.M.Sub ι} {y} :
    y ∈ (S.map t).1 ↔ ∃ x ∈ S.1, matrixAction A.M.W t x = y := Submodule.mem_map

theorem mem_reindex {e : ι ≃ κ} {S : A.M.Sub ι} {y} : y ∈ (reindexSub e S).1 ↔ y ∘ e ∈ S.1 := by
  rw [mem_map2]
  refine ⟨?_, fun h => ⟨_, h, ?_⟩⟩
  · rintro ⟨x, hx, rfl⟩
    rw [matrixAction_equivMatrix2]
    convert hx using 1
    ext i; simp
  · rw [matrixAction_equivMatrix2]
    ext k; simp

theorem mem_blockSum {S : A.M.Sub ι} {S' : A.M.Sub κ} {y} :
    y ∈ (blockSum2 S S').1 ↔ y ∘ .inl ∈ S.1 ∧ y ∘ .inr ∈ S'.1 := Iff.rfl

theorem mem_flat {S : A.M.Sub (ι ⊕ κ)} {y} : y ∈ (flat S).1 ↔ Sum.elim (fun _ => 0) y ∈ S.1 := by
  rw [← matrixAction_sndInclusion (R := ℚ)]; rfl

theorem mem_fstProjection {S : A.M.Sub (ι ⊕ κ)} {y} : y ∈ (leftProjectionImage S).1 ↔ ∃ z, Sum.elim y z ∈ S.1 := by
  rw [mem_map2]
  refine ⟨?_, fun ⟨z, h⟩ => ⟨_, h, ?_⟩⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨x ∘ .inr, ?_⟩
    rwa [matrixAction_fstProjection, Sum.elim_comp_inl_inr]
  · rw [matrixAction_fstProjection]; rfl

omit [Fintype κ] in
theorem mem_iInf_iff [Finite κ] {S : κ → A.M.Sub ι} {y} : y ∈ (⨅ j, S j).1 ↔ ∀ j, y ∈ (S j).1 := by
  refine ⟨fun h j => (iInf_le S j : (⨅ j, S j) ≤ S j) h, fun h => ?_⟩
  have := Fintype.ofFinite κ
  rw [← Finset.inf_univ_eq_iInf]
  exact Finset.inf_induction (p := fun T : A.M.Sub ι => y ∈ T.1) trivial (fun _ h _ h' => ⟨h, h'⟩) fun j _ => h j

theorem mem_productSub_iff {U : ι → A.M.Sub Unit} {y} : y ∈ (LocalModels.productSub U).1 ↔ ∀ j, (fun _ => y j) ∈ (U j).1 := by
  rw [LocalModels.productSub, mem_iInf_iff]
  refine forall_congr' fun j => ?_
  have : matrixAction A.M.W (fun (_ : Unit) i => open Classical in if i = j then (1 : ℚ) else 0) y = fun _ => y j := by
    funext u
    refine (matrixAction_apply _ y u).trans ?_
    rw [Finset.sum_eq_single j (fun i _ hi => by simp [hi]) (by simp)]
    simp
  rw [← this]; rfl

theorem reindex_refl (S : A.M.Sub ι) : reindexSub (.refl ι) S = S := sub_ext fun _ => mem_reindex

theorem reindex_trans (e : ι ≃ κ) (f : κ ≃ μ) (S : A.M.Sub ι) : reindexSub f (reindexSub e S) = reindexSub (e.trans f) S :=
  sub_ext fun _ => by simp only [mem_reindex]; rfl

theorem reindex_sumCongr_blockSum (e : ι ≃ ι') (f : κ ≃ κ') (S : A.M.Sub ι) (S' : A.M.Sub κ) :
    reindexSub (e.sumCongr f) (blockSum2 S S') = blockSum2 (reindexSub e S) (reindexSub f S') :=
  sub_ext fun _ => by simp only [mem_reindex, mem_blockSum]; rfl

theorem reindex_blockSum_comm (S : A.M.Sub ι) (S' : A.M.Sub κ) : reindexSub (.sumComm ι κ) (blockSum2 S S') = blockSum2 S' S :=
  sub_ext fun _ => by simp only [mem_reindex, mem_blockSum]; exact and_comm

theorem reindex_blockSum_assoc (S : A.M.Sub ι) (S' : A.M.Sub κ) (S'' : A.M.Sub μ) :
    reindexSub (.sumAssoc ι κ μ) (blockSum2 (blockSum2 S S') S'') = blockSum2 S (blockSum2 S' S'') :=
  sub_ext fun _ => by simp only [mem_reindex, mem_blockSum]; exact and_assoc

theorem reindex_empty_blockSum [IsEmpty ι] (S : A.M.Sub ι) (S' : A.M.Sub κ) : reindexSub (.emptySum ι κ) (blockSum2 S S') = S' :=
  sub_ext fun y => by
    simp only [mem_reindex, mem_blockSum]
    refine and_iff_right_of_imp fun _ => ?_
    convert S.1.zero_mem using 1

theorem constPow_unit_eq (U : A.M.Sub Unit) : LocalModels.productSub (fun _ : Unit => U) = U :=
  sub_ext fun y => by rw [mem_productSub_iff]; exact ⟨fun h => h (), fun h _ => h⟩

theorem productSub_sum_elim (U : ι → A.M.Sub Unit) (U' : κ → A.M.Sub Unit) :
    LocalModels.productSub (Sum.elim U U') = blockSum2 (LocalModels.productSub U) (LocalModels.productSub U') :=
  sub_ext fun y => by simp only [mem_productSub_iff, mem_blockSum, Sum.forall]; rfl

theorem int_image_mul (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : integerMatrixImage (s * t) S =
    integerMatrixImage s (integerMatrixImage t S) := by
  have h : intMatrixCast ℚ (s * t) = intMatrixCast ℚ s * intMatrixCast ℚ t := Matrix.map_mul (f := Int.castRingHom ℚ)
  refine sub_ext fun y => ?_
  simp only [mem_map2, h, matrixAction_mul_apply]
  exact ⟨fun ⟨x, hx, e⟩ => ⟨_, ⟨x, hx, rfl⟩, e⟩, fun ⟨_, ⟨x, hx, e⟩, e'⟩ => ⟨x, hx, e ▸ e'⟩⟩

theorem int_image_one [DecidableEq ι] (S : A.M.Sub ι) : integerMatrixImage (1 : Matrix ι ι ℤ) S = S := by
  have h (x : ι → A.M.W) : matrixAction A.M.W (intMatrixCast ℚ (1 : Matrix ι ι ℤ)) x = x := by
    ext i; simp [matrixAction_apply, Matrix.one_apply]
  exact sub_ext fun y => by simp only [mem_map2, h, exists_eq_right]

theorem int_image_smul_of_ne_zero {q : ℤ} (hq : q ≠ 0) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    integerMatrixImage (q • t) S = integerMatrixImage t S := by
  have h (x : ι → A.M.W) : matrixAction A.M.W (intMatrixCast ℚ (q • t)) x = matrixAction A.M.W (intMatrixCast ℚ t) ((q : ℚ) • x) := by
    ext k; simp [matrixAction_apply, smul_smul, mul_comm]
  have hq' : (q : ℚ) ≠ 0 := by exact_mod_cast hq
  refine sub_ext fun y => ?_
  simp only [mem_map2, h]
  refine ⟨fun ⟨x, hx, e⟩ => ⟨_, S.1.smul_mem _ hx, e⟩, fun ⟨x, hx, e⟩ => ⟨_, S.1.smul_mem (q : ℚ)⁻¹ hx, ?_⟩⟩
  rwa [smul_inv_smul₀ hq']

theorem int_image_reindex_rows (t : Matrix κ ι ℤ) (f : κ ≃ κ') (S : A.M.Sub ι) :
    integerMatrixImage (t.submatrix f.symm id) S = reindexSub f (integerMatrixImage t S) := by
  refine sub_ext fun y => ?_
  rw [mem_reindex, mem_map2, mem_map2]
  refine exists_congr fun x => and_congr_right fun _ => ?_
  change matrixAction A.M.W (intMatrixCast ℚ t) x ∘ f.symm = y ↔ _
  rw [Equiv.comp_symm_eq]

theorem map_blockDiagonal_directSum (t : Matrix κ ι ℤ) (t' : Matrix κ' ι' ℤ) (S : A.M.Sub ι) (S' : A.M.Sub ι') :
    integerMatrixImage (Matrix.fromBlocks t 0 0 t') (blockSum2 S S') = blockSum2 (integerMatrixImage t S)
        (integerMatrixImage t' S') := by
  have h : intMatrixCast ℚ (Matrix.fromBlocks t 0 0 t') = Matrix.fromBlocks (intMatrixCast ℚ t) 0 0 (intMatrixCast ℚ t') := by
    simp [Matrix.fromBlocks_map]
  refine sub_ext fun y => ?_
  simp only [mem_map2, mem_blockSum, h, matrixAction_fromBlocks]
  refine ⟨?_, ?_⟩
  · rintro ⟨x, ⟨h₁, h₂⟩, rfl⟩
    exact ⟨⟨_, h₁, rfl⟩, _, h₂, rfl⟩
  · rintro ⟨⟨x, hx, e⟩, x', hx', e'⟩
    refine ⟨Sum.elim x x', ⟨hx, hx'⟩, ?_⟩
    rw [Sum.elim_comp_inl, Sum.elim_comp_inr, e, e', Sum.elim_comp_inl_inr]

theorem fst_projection_shuffle_blockSum (X : A.M.Sub (ι ⊕ κ)) (Y : A.M.Sub (ι' ⊕ κ')) :
    leftProjectionImage (reindexSub (.sumSumSumComm ι κ ι' κ') (blockSum2 X Y)) =
        blockSum2 (leftProjectionImage X) (leftProjectionImage Y) := by
  refine sub_ext fun y => ?_
  simp only [mem_fstProjection, mem_reindex, mem_blockSum]
  have e₁ (z : κ ⊕ κ' → A.M.W) : (Sum.elim y z ∘ Equiv.sumSumSumComm ι κ ι' κ') ∘ .inl =
      Sum.elim (y ∘ .inl) (z ∘ .inl) := by ext (i | i) <;> rfl
  have e₂ (z : κ ⊕ κ' → A.M.W) : (Sum.elim y z ∘ Equiv.sumSumSumComm ι κ ι' κ') ∘ .inr =
      Sum.elim (y ∘ .inr) (z ∘ .inr) := by ext (i | i) <;> rfl
  simp only [e₁, e₂]
  exact ⟨fun ⟨z, h, h'⟩ => ⟨⟨_, h⟩, _, h'⟩, fun ⟨⟨z, h⟩, z', h'⟩ => ⟨Sum.elim z z', h, h'⟩⟩

theorem flat_shuffle_blockSum (X : A.M.Sub (ι ⊕ κ)) (Y : A.M.Sub (ι' ⊕ κ')) :
    flat (reindexSub (.sumSumSumComm ι κ ι' κ') (blockSum2 X Y)) = blockSum2 (flat X) (flat Y) := by
  refine sub_ext fun y => ?_
  simp only [mem_flat, mem_reindex, mem_blockSum]
  have e₁ : (Sum.elim (fun _ => 0) y ∘ Equiv.sumSumSumComm ι κ ι' κ') ∘ .inl =
      Sum.elim (fun _ => 0) (y ∘ .inl) := by ext (i | i) <;> rfl
  have e₂ : (Sum.elim (fun _ => 0) y ∘ Equiv.sumSumSumComm ι κ ι' κ') ∘ .inr =
      Sum.elim (fun _ => 0) (y ∘ .inr) := by ext (i | i) <;> rfl
  rw [e₁, e₂]

theorem blockSum_eq_inf_comap (S : A.M.Sub ι) (S' : A.M.Sub κ) : blockSum2 S S' =
    S.comap2 (intMatrixCast ℚ (projLeft ι κ)) ⊓ S'.comap2 (intMatrixCast ℚ (projLeft κ ι) * equivMatrix ℚ (.sumComm ι κ)) := by
  refine sub_ext fun y => ?_
  change _ ↔ matrixAction A.M.W _ y ∈ S.1 ∧ matrixAction A.M.W _ y ∈ S'.1
  rw [matrixAction_mul_apply, matrixAction_equivMatrix2, matrixAction_fstProjection, matrixAction_fstProjection]
  rfl

theorem app_blockSum (φ : A.M.toSubmoduleModel.Hom A.M.toSubmoduleModel) (S : A.M.Sub ι) (S' : A.M.Sub κ) :
    φ.app (ι ⊕ κ) (blockSum2 S S') = blockSum2 (φ.app ι S) (φ.app κ S') := by
  rw [blockSum_eq_inf_comap, blockSum_eq_inf_comap, map_inf, φ.comapComm, φ.comapComm]

theorem tau_nonneg (t : Matrix κ ι ℤ) {S : A.M.Sub ι} (h : A.Generated S) : 0 ≤ A.tau2 t S := by
  rw [tau_eq_toReal_extendedTau (matrix_cost_ne_top_of_generated t h)]; exact ENNReal.toReal_nonneg

theorem tau_act (g : finiteRenamingGroup CoordSlot) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.tau2 t ((A.act.hom g).app ι S) = A.tau2 t S := by
  simp only [tau2, localDefect_eq_toReal, extendedLocalDefect_renaming]

theorem tau_reindex (e : ι ≃ ι') (f : κ ≃ κ') (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.tau2 (t.submatrix f.symm e.symm) (reindexSub e S) = A.tau2 t S := by
  simp only [tau2, localDefect_eq_toReal, extendedLocalDefect_reindex]

theorem tau_fromBlocks (t : Matrix κ ι ℤ) (t' : Matrix κ' ι' ℤ) {S : A.M.Sub ι} {S' : A.M.Sub ι'} (h : A.Generated S)
    (h' : A.Generated S') : A.tau2 (Matrix.fromBlocks t 0 0 t') (blockSum2 S S') = A.tau2 t S + A.tau2 t' S' := by
  rw [tau_eq_toReal_extendedTau (matrix_cost_ne_top_of_generated _ (generated_direct_sum h h')),
      tau_eq_toReal_extendedTau (matrix_cost_ne_top_of_generated _ h), tau_eq_toReal_extendedTau
      (matrix_cost_ne_top_of_generated _ h'),
    ← ENNReal.toReal_add (matrix_cost_ne_top_of_generated _ h) (matrix_cost_ne_top_of_generated _ h')]
  simp only [globalMapDefect, extendedLocalDefect_blockDiagonal, mul_add, ENNReal.tsum_add]

theorem tau_mul_le (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) {S : A.M.Sub ι} (h : A.Generated S) :
    A.tau2 (s * t) S ≤ A.tau2 s (integerMatrixImage t S) + A.tau2 t S := by
  have h' : A.Generated (integerMatrixImage t S) := generated_map _ h
  rw [tau_eq_toReal_extendedTau (matrix_cost_ne_top_of_generated _ h), tau_eq_toReal_extendedTau
      (matrix_cost_ne_top_of_generated _ h), tau_eq_toReal_extendedTau (matrix_cost_ne_top_of_generated _ h'),
    ← ENNReal.toReal_add (matrix_cost_ne_top_of_generated _ h') (matrix_cost_ne_top_of_generated _ h)]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨matrix_cost_ne_top_of_generated _ h', matrix_cost_ne_top_of_generated _ h⟩) ?_
  simp only [globalMapDefect, ← ENNReal.tsum_add, ← mul_add]
  exact ENNReal.tsum_le_tsum fun ℓ => by gcongr; exact extendedLocalDefect_mul_le ℓ s t S

theorem dim_intImage {t : Matrix κ ι ℤ} (ht : Function.Injective t.mulVec) (S : A.M.Sub ι) :
    FiniteRankModel.relativeDimension (integerMatrixImage t S) = FiniteRankModel.relativeDimension S := by
  classical
  have le {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
      FiniteRankModel.relativeDimension (integerMatrixImage t S) ≤ FiniteRankModel.relativeDimension S := by
    rw [FiniteRankModel.dim_eq_map_add_ker (intMatrixCast ℚ t) S]
    exact le_add_of_nonneg_right ENNReal.toReal_nonneg
  have hDetNeZero : (t.conjTranspose * t).det ≠ 0 := fun h => by
    obtain ⟨v, hv, h0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
    rw [Matrix.conjTranspose_mul_self_mulVec_eq_zero] at h0
    exact hv (ht (h0.trans (Matrix.mulVec_zero t).symm))
  have hS : integerMatrixImage ((t.conjTranspose * t).adjugate * t.conjTranspose) (integerMatrixImage t S) = S := by
    rw [← int_image_mul, Matrix.mul_assoc, Matrix.adjugate_mul, int_image_smul_of_ne_zero hDetNeZero, int_image_one]
  have h := le ((t.conjTranspose * t).adjugate * t.conjTranspose) (integerMatrixImage t S)
  rw [hS] at h
  exact (le t S).antisymm h

theorem tau_smul {q : ℕ} (hq : 1 ≤ q) {t : Matrix κ ι ℤ} (ht : Function.Injective t.mulVec) {S : A.M.Sub ι}
    (h : A.Generated S) : A.tau2 ((q : ℤ) • t) S = A.tau2 t S + FiniteRankModel.relativeDimension S * Real.log q := by
  have hq' : (q : ℤ) ≠ 0 := by omega
  have h0 : 0 ≤ FiniteRankModel.relativeDimension S * Real.log q :=
    mul_nonneg ENNReal.toReal_nonneg (Real.log_nonneg (by exact_mod_cast hq))
  rw [tau_eq_toReal_extendedTau (matrix_cost_ne_top_of_generated _ h), tau_eq_toReal_extendedTau
      (matrix_cost_ne_top_of_generated _ h), extendedTau_smul hq', dim_intImage ht,
    ENNReal.toReal_add (matrix_cost_ne_top_of_generated _ h) ENNReal.ofReal_ne_top, Int.cast_natCast, Nat.abs_cast,
    ENNReal.toReal_ofReal h0]

end AuxiliaryTheory.GeneratedSubmoduleCone
