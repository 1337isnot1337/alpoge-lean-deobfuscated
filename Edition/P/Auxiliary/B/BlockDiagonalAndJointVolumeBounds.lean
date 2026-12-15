/- Reading edition
Proves volume additivity for block diagonal matrices and bounds joint rational evaluation
volumes by sums of individual volumes plus explicit size costs.
-/

module

public import P.Auxiliary.R.RationalVolumeComparisonEstimates
public import P.Auxiliary.S.SymmetricPowerMatricesAndBranchSpaces
public import P.Auxiliary.I.IntegerStepCodimensionProfiles
import P.Auxiliary.R.RationalVolumeBlockMatrixBounds
import P.Auxiliary.R.ReindexedSubmoduleSystemMembership
import P.Auxiliary.B.BlockDiagonalStackLemmas

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory
namespace FourPointHeights
open ArithmeticModel SubmoduleModel.Sub Matrix
variable {A : ArithmeticModel} (d : DegreeTheory A) {ι ι' κ J : Type} [Fintype ι] [Fintype ι'] [Fintype κ]
  [Fintype J] [DecidableEq J]

omit [Fintype ι] [Fintype κ] [Fintype J] in
theorem intMatrixCast_blockDiagonal (t : J → Matrix κ ι ℤ) :
    intMatrixCast ℚ (blockDiagonal t) = blockDiagonal fun j => intMatrixCast ℚ (t j) :=
  blockDiagonal_map _ _ Int.cast_zero

private theorem rationalVolume_blockDiagonal_stack : ∀ (I : Type) [Fintype I] [DecidableEq I] (S : I → A.M.Sub ι),
    (∀ j, A.Generated (S j)) → ∀ t : I → Matrix κ ι ℚ,
      d.rationalVolume (SubmoduleModel.Sub.stack S) (blockDiagonal t) = ∑ j, d.rationalVolume (S j) (t j) := by
  intro I _
  refine Fintype.induction_empty_option (P := fun I _ => ∀ [DecidableEq I] (S : I → A.M.Sub ι),
    (∀ j, A.Generated (S j)) → ∀ t : I → Matrix κ ι ℚ,
      d.rationalVolume (SubmoduleModel.Sub.stack S) (blockDiagonal t) = ∑ j, d.rationalVolume (S j) (t j)) ?_ ?_ ?_ I
  · intro I I' _ e ih _ S hS t
    let := Fintype.ofEquiv I' e.symm
    classical
    rw [← e.sum_comp, ← ih (fun j => S (e j)) (fun j => hS (e j)) (fun j => t (e j)),
      ← d.rationalVolume_reindex ((Equiv.refl ι).prodCongr e) ((Equiv.refl κ).prodCongr e)
        (generated_stack fun j => hS (e j))]
    congr 1
    · exact PointFamily.sub_ext fun x => by
        rw [PointFamily.mem_reindex, mem_pi2, mem_pi2]; exact e.forall_congr_right.symm
    · ext ⟨k, j⟩ ⟨i, j'⟩
      by_cases h : j = j' <;> simp [blockDiagonal_apply, h]
  · intro _ S hS t
    simp [d.rationalVolume_eq_zero_of_map_bot (generated_stack hS) (PointFamily.eq_of_isEmpty _ _)]
  · intro I _ ih _ S hS t
    classical
    let e (X : Type) : X ⊕ X × I ≃ X × Option I :=
      ⟨Sum.elim (·, none) fun p => (p.1, some p.2),
        fun p => p.2.elim (.inl p.1) fun j => .inr (p.1, j),
        by rintro (_ | _) <;> rfl, by rintro ⟨_, _ | _⟩ <;> rfl⟩
    have hS' j : A.Generated (S (some j)) := hS _
    rw [Fintype.sum_option, ← ih _ hS' fun j => t (some j), ← d.rationalVolume_blockDiagonal (hS none) (generated_stack hS'),
      ← d.rationalVolume_reindex (e ι) (e κ) (generated_direct_sum (hS none) (generated_stack hS'))]
    congr 1
    · exact PointFamily.sub_ext fun x => by rw [PointFamily.mem_reindex, mem_prod2, mem_pi2, mem_pi2, Option.forall]; rfl
    · ext ⟨k, _ | j⟩ ⟨i, _ | j'⟩ <;> simp [e, blockDiagonal_apply, fromBlocks]

theorem volume_stack_blockDiagonal {S : J → A.M.Sub ι} (hS : ∀ j, A.Generated (S j)) (t : J → Matrix κ ι ℤ) :
    d.volume3 (SubmoduleModel.Sub.stack S) (blockDiagonal t) = ∑ j, d.volume3 (S j) (t j) := by
  rw [← d.rationalVolume_intMatrixCast (generated_stack hS), intMatrixCast_blockDiagonal, rationalVolume_blockDiagonal_stack d J S hS]
  simp [d.rationalVolume_intMatrixCast (hS _)]
theorem rationalVolume_stack_blockDiagonal {S : J → A.M.Sub ι} (hS : ∀ j, A.Generated (S j)) (t : J → Matrix κ ι ℚ) :
    d.rationalVolume (SubmoduleModel.Sub.stack S) (blockDiagonal t) = ∑ j, d.rationalVolume (S j) (t j) :=
  rationalVolume_blockDiagonal_stack d J S hS t
variable {S₀ : A.M.Sub ι} {t : Matrix Unit ι ℚ}

theorem rationalVolume_scaled_row_bound (h₀ : A.Generated S₀) (ht : (S₀.map t : A.M.Sub Unit) = ⊤) {U : A.M.Sub Unit}
    (hU : A.Generated U) {c q : ℚ} (hc : 0 < c) (hq : 0 < q) (hn : entriesBoundedBy t (q / c : ℚ)) :
    d.rationalVolume (blockSum2 S₀ U) (fromCols (c • t) (q • 1)) ≤ (1 - FiniteRankModel.size2 U) * Real.log c +
      FiniteRankModel.size2 U * Real.log q + d.rationalVolume S₀ t - d.restrictedVolume S₀ t U + 3 * sizeLogCost (2 * Fintype.card ι + 1) := by
  have e1 : fromCols (c • t) (q • 1) = c • fromCols t ((q / c) • (1 : Matrix Unit Unit ℚ)) := by
    ext k (i | u) <;> simp [smul_smul, mul_div_cancel₀ q hc.ne']
  have key := (abs_le.1 (d.restrictedHeight_block_error_le h₀ ht hU (div_pos hq hc) hn)).2
  rw [Rat.cast_div, Real.log_div (Rat.cast_ne_zero.2 hq.ne') (Rat.cast_ne_zero.2 hc.ne')] at key
  rw [e1, d.rationalVolume_smul (generated_direct_sum h₀ hU) _ hc.ne', map_blockSum_fromCols, ht, top_sup_eq, FiniteRankModel.dim_top, A.mass,
    abs_of_pos (Rat.cast_pos.2 hc), Fintype.card_unit, Nat.cast_one, mul_one, one_mul]
  linear_combination key
theorem rationalVolume_le_sum_row_volumes {Γ : A.M.Sub ι'} (hΓ : A.Generated Γ) (h₀ : A.Generated S₀)
    (ht : (S₀.map t : A.M.Sub Unit) = ⊤) {U : J → A.M.Sub Unit} (hU : ∀ j, A.Generated (U j))
    {r : Matrix J ι' ℚ} {g : J → Matrix ι ι' ℚ} {c : J → ℚ} {q : ℚ} (hc : ∀ j, c j ≠ 0)
    (hg : ∀ j, entriesBoundedBy (g j) 1) (hMapEq12 : ∀ j, (Γ.map (g j) : A.M.Sub ι) ≤ S₀)
    (hr : ∀ j i, r j i = c j * (t * g j) () i)
    (top : ((blockSum2 Γ (LocalModels.productSub U)).map (fromCols r (q • 1)) : A.M.Sub J) = ⊤) :
    d.rationalVolume (blockSum2 Γ (LocalModels.productSub U)) (fromCols r (q • 1)) ≤
      ∑ j, d.rationalVolume (blockSum2 S₀ (U j)) (fromCols (c j • t) (q • 1)) +
      3 * sizeLogCost ((Fintype.card ι + 1) * Fintype.card J + (Fintype.card ι' + Fintype.card J)) := by
  let T : Matrix J ((ι ⊕ Unit) × J) ℚ := fun j =>
    blockDiagonal (fun j => fromCols (c j • t) (q • 1)) ((), j)
  let G : Matrix ((ι ⊕ Unit) × J) (ι' ⊕ J) ℚ := fun p a =>
    Sum.elim (fun i => fromCols (g p.2) 0 i a) (fun _ => fromCols 0 1 p.2 a) p.1
  have hw j : A.Generated (blockSum2 S₀ (U j)) := generated_direct_sum h₀ (hU j)
  have hT : fromCols r (q • 1) = T * G := by
    ext j (i' | j') <;> simp only [Matrix.mul_apply] <;> simp [T, G, Matrix.mul_apply,
      Fintype.sum_prod_type, Fintype.sum_sum_type, blockDiagonal_apply, hr, Finset.mul_sum,
      mul_assoc, ite_mul]
  have hG : entriesBoundedBy G 1 := by
    rintro ⟨i | u, j⟩ (i' | j') <;> simp [G]
    · exact hg j i i'
    · rw [Matrix.one_apply]; split_ifs <;> simp
  have h₁ : ((blockSum2 Γ (LocalModels.productSub U)).map G : A.M.Sub _) ≤ SubmoduleModel.Sub.stack fun j => blockSum2 S₀ (U j) := by
    rintro _ ⟨x, hx, rfl⟩
    refine mem_pi2.2 fun j => mem_prod2.2 ⟨?_, ?_⟩
    · convert hMapEq12 j ⟨_, (mem_prod2.1 hx).1, rfl⟩ using 1
      funext i; rw [arithmeticAction_apply, arithmeticAction_apply]; simp [G, Fintype.sum_sum_type]
    · convert PointFamily.mem_sigmaTensor_iff.1 (mem_prod2.1 hx).2 j using 1
      funext u; rw [arithmeticAction_apply]; simp [G, Fintype.sum_sum_type, Matrix.one_apply]
  have le := map_mono2 T h₁
  rw [SubmoduleModel.Sub.map_map2, ← hT, top] at le
  have key := d.degree_le_of_bounded_shear (generated_stack hw) (generated_direct_sum hΓ (generated_sigma_tensor2 hU)) one_pos hG h₁ (by simp [hT])
    (top.trans (top_unique le).symm)
  have hFromCols := rationalVolume_stack_blockDiagonal d hw fun j => fromCols (c j • t) (q • 1)
  rw [← d.rationalVolume_reindex (Equiv.refl _) (Equiv.punitProd J) (generated_stack hw), PointFamily.perm_matrix_refl] at hFromCols
  erw [hFromCols] at key
  simpa using key
omit [DecidableEq J] in
theorem exists_edge_slope_lower_bound (t : Matrix Unit ι ℚ) {c : J → ℚ} (hc : ∀ j, 0 < c j) :
    ∃ q : ℚ, 0 < q ∧ ∀ j, entriesBoundedBy t (q / c j : ℚ) := by
  obtain ⟨q, hq, h⟩ := ((Filter.eventually_gt_atTop 0).and (Filter.eventually_all.2 fun j =>
    Filter.eventually_all.2 fun k => Filter.eventually_all.2 fun i =>
      Filter.eventually_ge_atTop (|t k i| * c j))).exists
  exact ⟨q, hq, fun j k i => by exact_mod_cast (le_div_iff₀ (hc j)).2 (h j k i)⟩
end FourPointHeights
end AuxiliaryTheory
