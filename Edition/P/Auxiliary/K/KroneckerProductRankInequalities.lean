/- Reading edition
Defines IsKroneckerMultiplicative and affine padding for TaggedMatrixRank. Under these,
exponential tag scaling, unit normalization, and dominance, submodularity proves r([v ⊗
I, I ⊗ v']) = r₁(v)|μ'| + |μ|r₂(v') - r₁(v)r₂(v') and its row-padded dual.
-/

module

public import P.Auxiliary.I.IntervalModelReadDimensions
public import P.Auxiliary.P.PreorderedMatrixFunctionalWitness

@[expose] public section

open Finset (univ mem_univ)
open Filter Topology
open scoped NNReal ENNReal Kronecker
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.ProductRank
open SubmoduleModel.Sub

theorem rel_submodular_of_le_sup (M : MeasuredSystem.{0} ℚ) {μ : Type} [Fintype μ] {X Y Z K : M.toSubmoduleModel.Sub μ} (hX : Z ≤ X ⊔ K)
    (hY : Z ≤ Y ⊔ K) : M.rel (X ⊔ Y) K + M.rel Z K ≤ M.rel X K + M.rel Y K := by
  have h₁ : M.rel (X ⊔ Y) K ≤ M.rel (X ⊔ K) (Y ⊔ K) + M.rel Y K := by
    rw [← M.rel_sup_left Y K, ← M.rel_sup_left (X ⊔ K)]
    refine (M.rel_mono_left (sup_le_sup le_sup_left le_sup_left) K).trans (M.rel_triangle _ _ _)
  have h₂ : M.rel X K = M.rel (X ⊔ K) (Z ⊔ K) + M.rel Z K := by
    rw [← M.rel_sup_left X K, ← M.rel_sup_left Z K, M.rel_add le_sup_right (sup_le hX le_sup_right)]
  rw [h₂, add_right_comm]
  exact add_le_add_left (h₁.trans (add_le_add_left (M.rel_anti_right _ (sup_le hY le_sup_right)) _)) _

theorem le_of_exp_mul_le_add {x y c : ℝ} (h : ∀ v ≥ (0 : ℝ), Real.exp v * x ≤ Real.exp v * y + c) : x ≤ y := by
  by_contra! hxy
  have h₁ := h (|c| / (x - y)) (div_nonneg (abs_nonneg c) (sub_pos.2 hxy).le)
  have h₂ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (|c| / (x - y))) (sub_pos.2 hxy).le
  rw [add_mul, div_mul_cancel₀ _ (sub_pos.2 hxy).ne'] at h₂
  nlinarith [le_abs_self c]

variable {C R C' R' : Type}

def IsKroneckerMultiplicative (r₁ : TaggedMatrixRank C R) (r₂ : TaggedMatrixRank C' R') (r : TaggedMatrixRank (C × C') (R × R')) : Prop :=
  ∀ {ι κ ι' κ' : Type} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ'] (b : κ → Tag R) (a : ι → Tag C)
    (m : Matrix κ ι ℚ) (b' : κ' → Tag R') (a' : ι' → Tag C') (m' : Matrix κ' ι' ℚ),
    r.N (fun k : κ × κ' => (b k.1).mul (b' k.2)) (fun i : ι × ι' => (a i.1).mul (a' i.2)) (m ⊗ₖ m') =
      r₁.N b a m * r₂.N b' a' m'

variable {ι κ ι' κ' μ μ' : Type} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ'] [Fintype μ] [Fintype μ']
  [DecidableEq μ] [DecidableEq μ']

def ColumnAffinePadding (r : TaggedMatrixRank C R) (c₀ : C) (r₀ : R) (a : ι → C) (v : Matrix μ ι ℚ) : Prop :=
  ∀ c : ℝ, 0 ≤ c → (r.N (level2 0 fun _ => r₀) (Sum.elim (level2 c a) (level2 0 fun _ : μ => c₀)) (Matrix.fromCols v 1) : ℝ) =
    (Real.exp c - 1) * r.N (level2 0 fun _ => r₀) (level2 0 a) v + Fintype.card μ

def RowAffinePadding (r : TaggedMatrixRank C R) (c₀ : C) (r₀ : R) (b : κ → R) (v : Matrix κ μ ℚ) : Prop :=
  ∀ c : ℝ, 0 ≤ c →
    (r.N (Sum.elim (level2 (-c) b) (level2 0 fun _ : μ => r₀)) (level2 0 fun _ => c₀) (Matrix.fromRows v 1) : ℝ) =
    (Real.exp c - 1) * r.N (level2 0 b) (level2 0 fun _ => c₀) v + Fintype.card μ

variable {r₁ : TaggedMatrixRank C R} {r₂ : TaggedMatrixRank C' R'} {r : TaggedMatrixRank (C × C') (R × R')}

theorem IsKroneckerMultiplicative.level2 (h : IsKroneckerMultiplicative r₁ r₂ r) (b : κ → R) (a : ι → C) (m : Matrix κ ι ℚ) (b' : κ' → R') (a' : ι' → C')
    (m' : Matrix κ' ι' ℚ) :
    (r.N (level2 0 fun k : κ × κ' => (b k.1, b' k.2)) (level2 0 fun i : ι × ι' => (a i.1, a' i.2)) (m ⊗ₖ m') : ℝ) =
      r₁.N (level2 0 b) (level2 0 a) m * r₂.N (level2 0 b') (level2 0 a') m' := by
  rw [← NNReal.coe_mul, ← h]
  simp only [ProductRank.level2, Tag.mul, add_zero]
  rfl

theorem rank_shift_col_eq_exp_mul {r : TaggedMatrixRank C R} (hs : r.IsTagHomogeneous) (b : κ → Tag R) (a : ι → C) (m : Matrix κ ι ℚ) (c : ℝ) :
    (r.N b (level2 c a) m : ℝ) = Real.exp c * r.N b (level2 0 a) m := by
  rw [← hs.col]
  congr 2
  funext i
  simp [level2, Tag.up]

section join
variable {c₀ : C} {r₀ : R} {basePointRight : C'} {r₀' : R'} {a : ι → C} {a' : ι' → C'} (v : Matrix μ ι ℚ) (v' : Matrix μ' ι' ℚ)
  (ρ : RankRealization r)

omit [DecidableEq μ] in
theorem sigma_kron_le_sup_of_right_dominated (hb' : ∀ u j, r.ColumnDominatedBy (u, a' j) (u, basePointRight)) (h : ℝ) (k₀ : Tag (R × R')) :
    span2 (v ⊗ₖ v') (ρ.U ∘ level2 h fun i => (a i.1, a' i.2)) ≤
      span2 (v ⊗ₖ (1 : Matrix μ' μ' ℚ)) (ρ.U ∘ level2 h fun i => (a i.1, basePointRight)) ⊔ pow _ (ρ.K k₀) := by
  classical
  refine column_sum_le_sup_pow_of_expansion _ _ fun i => ⟨fun j => if j.1 = i.1 then v' j.2 i.2 else 0, fun m => ?_, fun j hj => ?_⟩
  · simp [Fintype.sum_prod_type, Matrix.one_apply]
  · have e : j.1 = i.1 := by by_contra e; exact hj (ite_eq_right e)
    simpa only [Function.comp, level2, e] using U_le_base_sup_K_of_col_dominated ρ (hb' (a i.1) i.2) h k₀

omit [DecidableEq μ'] in
theorem sigma_kron_le_sup_of_left_dominated (hb : ∀ i u', r.ColumnDominatedBy (a i, u') (c₀, u')) (h : ℝ) (k₀ : Tag (R × R')) :
    span2 (v ⊗ₖ v') (ρ.U ∘ level2 h fun i => (a i.1, a' i.2)) ≤
      span2 ((1 : Matrix μ μ ℚ) ⊗ₖ v') (ρ.U ∘ level2 h fun i => (c₀, a' i.2)) ⊔ pow _ (ρ.K k₀) := by
  classical
  refine column_sum_le_sup_pow_of_expansion _ _ fun i => ⟨fun j => if j.2 = i.2 then v j.1 i.1 else 0, fun m => ?_, fun j hj => ?_⟩
  · simp [Fintype.sum_prod_type, Matrix.one_apply, mul_comm]
  · have e : j.2 = i.2 := by by_contra e; exact hj (ite_eq_right e)
    simpa only [Function.comp, level2, e] using U_le_base_sup_K_of_col_dominated ρ (hb i.1 (a' i.2)) h k₀

def kronPaddingCols (c₀ : C) (basePointRight : C') (a : ι → C) (a' : ι' → C') (μ μ' : Type) : (ι × μ') ⊕ (μ × ι') → C × C' :=
  Sum.elim (fun i => (a i.1, basePointRight)) fun i => (c₀, a' i.2)

theorem sigma_from_cols_eq_sup (h : ℝ) :
    span2 (Matrix.fromCols (v ⊗ₖ (1 : Matrix μ' μ' ℚ)) ((1 : Matrix μ μ ℚ) ⊗ₖ v'))
        (ρ.U ∘ level2 h (kronPaddingCols c₀ basePointRight a a' μ μ')) =
      span2 (v ⊗ₖ (1 : Matrix μ' μ' ℚ)) (ρ.U ∘ level2 h fun i => (a i.1, basePointRight)) ⊔
        span2 ((1 : Matrix μ μ ℚ) ⊗ₖ v') (ρ.U ∘ level2 h fun i => (c₀, a' i.2)) := by
  rw [← span_fromCols]
  congr 1
  funext i
  cases i <;> rfl

theorem sigma_padded_kron_le_sup (h : ℝ) :
    span2 (Matrix.fromCols v 1 ⊗ₖ Matrix.fromCols v' 1) (ρ.U ∘ fun i =>
        (Sum.elim (level2 h a) (level2 0 fun _ : μ => c₀) i.1).mul (Sum.elim (level2 h a') (level2 0 fun _ : μ' => basePointRight) i.2)) ≤
      (span2 (v ⊗ₖ v') (ρ.U ∘ level2 (h + h) fun i => (a i.1, a' i.2)) ⊔
        span2 (Matrix.fromCols (v ⊗ₖ (1 : Matrix μ' μ' ℚ)) ((1 : Matrix μ μ ℚ) ⊗ₖ v'))
          (ρ.U ∘ level2 h (kronPaddingCols c₀ basePointRight a a' μ μ'))) ⊔
        span2 ((1 : Matrix μ μ ℚ) ⊗ₖ (1 : Matrix μ' μ' ℚ)) (ρ.U ∘ level2 0 fun _ => (c₀, basePointRight)) := by
  rw [sigma_from_cols_eq_sup]
  refine column_sum_le ?_
  rintro ⟨i | i, j | j⟩ <;> simp only [Function.comp, Sum.elim_inl, Sum.elim_inr, level2, Tag.mul, add_zero, zero_add]
  · refine le_sup_of_le_left (le_sup_of_le_left (le_trans ?_ (map_vector_le_column_span2 _ _ (i, j))))
    exact le_rfl
  · refine le_sup_of_le_left (le_sup_of_le_right (le_sup_of_le_left (le_trans ?_ (map_vector_le_column_span2 _ _ (i, j)))))
    exact le_rfl
  · refine le_sup_of_le_left (le_sup_of_le_right (le_sup_of_le_right (le_trans ?_ (map_vector_le_column_span2 _ _ (i, j)))))
    exact le_rfl
  · refine le_sup_of_le_right (le_trans ?_ (map_vector_le_column_span2 _ _ (i, j)))
    exact le_rfl

variable {v v'}
theorem kron_padded_col_rank_eq (hs : r.IsTagHomogeneous) (hm : IsKroneckerMultiplicative r₁ r₂ r) (hp : ColumnAffinePadding r₁ c₀ r₀ a v) (hp' : ColumnAffinePadding r₂ basePointRight r₀' a' v')
    (hu : (r₁.N (level2 0 fun _ => r₀) (level2 0 fun _ => c₀) (1 : Matrix μ μ ℚ) : ℝ) = Fintype.card μ)
    (hu' : (r₂.N (level2 0 fun _ => r₀') (level2 0 fun _ => basePointRight) (1 : Matrix μ' μ' ℚ) : ℝ) = Fintype.card μ')
    (hb : ∀ i u', r.ColumnDominatedBy (a i, u') (c₀, u')) (hb' : ∀ u j, r.ColumnDominatedBy (u, a' j) (u, basePointRight)) :
    (r.N (level2 0 fun _ => (r₀, r₀')) (level2 0 (kronPaddingCols c₀ basePointRight a a' μ μ'))
      (Matrix.fromCols (v ⊗ₖ (1 : Matrix μ' μ' ℚ)) ((1 : Matrix μ μ ℚ) ⊗ₖ v')) : ℝ) =
      r₁.N (level2 0 fun _ => r₀) (level2 0 a) v * Fintype.card μ' +
        Fintype.card μ * r₂.N (level2 0 fun _ => r₀') (level2 0 a') v' -
        r₁.N (level2 0 fun _ => r₀) (level2 0 a) v * r₂.N (level2 0 fun _ => r₀') (level2 0 a') v' := by
  obtain ⟨ρ⟩ := r.nonempty_realization
  have hl : ∀ {ν : Type} [Fintype ν] (t : ν → Tag (C × C')) (q : Matrix (μ × μ') ν ℚ),
      ρ.M.rel (span2 q (ρ.U ∘ t)) (pow _ (ρ.K ⟨(r₀, r₀'), 0⟩)) = r.N (level2 0 fun _ => (r₀, r₀')) t q :=
    fun t q => rel_column_span_pow_eq_rank ρ t _ q
  have hD := hm.level2 (fun _ : μ => r₀) a v (fun _ : μ' => r₀') a' v'
  have hA := hm.level2 (fun _ : μ => r₀) a v (fun _ : μ' => r₀') (fun _ : μ' => basePointRight) 1
  have hB := hm.level2 (fun _ : μ => r₀) (fun _ : μ => c₀) 1 (fun _ : μ' => r₀') a' v'
  have hM := hm.level2 (fun _ : μ => r₀) (fun _ : μ => c₀) 1 (fun _ : μ' => r₀') (fun _ : μ' => basePointRight) 1
  rw [hu'] at hA hM
  rw [hu] at hB hM
  refine le_antisymm ?_ ?_
  · have h := rel_submodular_of_le_sup ρ.M.toMeasuredSystem (sigma_kron_le_sup_of_right_dominated v v' ρ hb' 0 ⟨(r₀, r₀'), 0⟩)
      (sigma_kron_le_sup_of_left_dominated v v' ρ hb 0 ⟨(r₀, r₀'), 0⟩)
    rw [← sigma_from_cols_eq_sup, hl, hl, hl, hl, ← ENNReal.coe_add, ← ENNReal.coe_add, ENNReal.coe_le_coe,
      ← NNReal.coe_le_coe, NNReal.coe_add, NNReal.coe_add, hD, hA, hB] at h
    linarith
  · refine le_of_exp_mul_le_add (c := Fintype.card μ * Fintype.card μ' -
      (Fintype.card μ - r₁.N (level2 0 fun _ => r₀) (level2 0 a) v) *
        (Fintype.card μ' - r₂.N (level2 0 fun _ => r₀') (level2 0 a') v')) fun c hc => ?_
    have h₁ : span2 (v ⊗ₖ v') (ρ.U ∘ level2 c fun i => (a i.1, a' i.2)) ≤
        span2 (v ⊗ₖ v') (ρ.U ∘ level2 (c + c) fun i => (a i.1, a' i.2)) ⊔ pow _ (ρ.K ⟨(r₀, r₀'), 0⟩) :=
      le_sup_of_le_left (Finset.sup_mono_fun fun i _ => map_mono2 _ (ρ.monoLeft ⟨rfl, le_add_of_nonneg_right hc⟩))
    have h₂ := (sigma_kron_le_sup_of_right_dominated (a := a) v v' ρ hb' c ⟨(r₀, r₀'), 0⟩).trans
      (sup_le_sup_right (le_sup_left.trans (sigma_from_cols_eq_sup (c₀ := c₀) (a' := a') v v' ρ c).ge) _)
    have h₃ := rel_submodular_of_le_sup ρ.M.toMeasuredSystem h₁ h₂
    have h₄ := (ρ.M.rel_mono_left (sigma_padded_kron_le_sup (c₀ := c₀) (basePointRight := basePointRight) (a := a) (a' := a') v v' ρ c)
      (pow _ (ρ.K ⟨(r₀, r₀'), 0⟩))).trans (le_self_add.trans (rel_submodular_of_le_sup ρ.M.toMeasuredSystem bot_le bot_le))
    have h := (add_le_add_left h₄ _).trans ((add_right_comm _ _ _).le.trans (add_le_add_left h₃ _))
    have hE := hm (level2 0 fun _ : μ => r₀) (Sum.elim (level2 c a) (level2 0 fun _ : μ => c₀)) (Matrix.fromCols v 1)
      (level2 0 fun _ : μ' => r₀') (Sum.elim (level2 c a') (level2 0 fun _ : μ' => basePointRight)) (Matrix.fromCols v' 1)
    have e : (fun k : μ × μ' => (level2 0 (fun _ => r₀) k.1).mul (level2 0 (fun _ => r₀') k.2)) =
        level2 0 fun _ => (r₀, r₀') := by funext k; simp [level2, Tag.mul]
    rw [e] at hE
    rw [hl, hl, hl, hl, hl, hE, ← ENNReal.coe_add, ← ENNReal.coe_add, ← ENNReal.coe_add, ENNReal.coe_le_coe,
      ← NNReal.coe_le_coe] at h
    simp only [NNReal.coe_add, NNReal.coe_mul] at h
    rw [hp c hc, hp' c hc, rank_shift_col_eq_exp_mul hs _ _ _ c, rank_shift_col_eq_exp_mul hs _ _ _ (c + c), rank_shift_col_eq_exp_mul hs _ _ _ c, hD, hM,
      Real.exp_add] at h
    linarith
end join

omit [Fintype ι] in
theorem neg_comp_tag_eq (h : ℝ) (a : ι → C) : Tag.neg2 ∘ level2 h a = level2 (-h) a := rfl

theorem dual_rank_tag_zero (r : TaggedMatrixRank C R) (b : κ → C) (a : ι → R) (m : Matrix κ ι ℚ) :
    r.reflect2.N (level2 0 b) (level2 0 a) m = r.N (level2 0 a) (level2 0 b) m.transpose := by
  rw [r.dual_rank_apply, neg_comp_tag_eq, neg_comp_tag_eq, neg_zero]

theorem IsKroneckerMultiplicative.reflect2 (h : IsKroneckerMultiplicative r₁ r₂ r) : IsKroneckerMultiplicative r₁.reflect2 r₂.reflect2 r.reflect2 := fun b a m b' a' m' => by
  rw [r.dual_rank_apply, r₁.dual_rank_apply, r₂.dual_rank_apply, ← h, Matrix.kroneckerMap_transpose]
  congr 1 <;> funext i <;> simp [Tag.neg2, Tag.mul, add_comm]

theorem RowAffinePadding.reflect2 {r : TaggedMatrixRank C R} {c₀ : C} {r₀ : R} {b : κ → R} {v : Matrix κ μ ℚ} (h : RowAffinePadding r c₀ r₀ b v) :
    ColumnAffinePadding r.reflect2 r₀ c₀ b v.transpose := fun c hc => by
  rw [dual_rank_tag_zero, r.dual_rank_apply, Sum.comp_elim, neg_comp_tag_eq, neg_comp_tag_eq, neg_comp_tag_eq, neg_zero, Matrix.transpose_fromCols,
    Matrix.transpose_transpose, Matrix.transpose_one, h c hc]

theorem dual_col_dominated_of_row {r : TaggedMatrixRank C R} {τ t₀ : R} (h : r.RowDominatedBy τ t₀) : r.reflect2.ColumnDominatedBy τ t₀ := fun b a m c => by
  have e : ∀ τ : R, (Tag.neg2 ∘ fun o : Option _ => o.elim ⟨τ, c⟩ a) = fun o => o.elim ⟨τ, -c⟩ (Tag.neg2 ∘ a) :=
    fun τ => funext fun o => by cases o <;> rfl
  rw [r.dual_rank_apply, r.dual_rank_apply, e, e]
  exact h _ _ _ _

theorem kron_padded_row_rank_eq {c₀ : C} {r₀ : R} {basePointRight : C'} {r₀' : R'} {b : κ → R} {b' : κ' → R'} {p : Matrix κ μ ℚ}
    {p' : Matrix κ' μ' ℚ} (hs : r.IsTagHomogeneous) (hm : IsKroneckerMultiplicative r₁ r₂ r) (hp : RowAffinePadding r₁ c₀ r₀ b p)
    (hp' : RowAffinePadding r₂ basePointRight r₀' b' p')
    (hu : (r₁.N (level2 0 fun _ => r₀) (level2 0 fun _ => c₀) (1 : Matrix μ μ ℚ) : ℝ) = Fintype.card μ)
    (hu' : (r₂.N (level2 0 fun _ => r₀') (level2 0 fun _ => basePointRight) (1 : Matrix μ' μ' ℚ) : ℝ) = Fintype.card μ')
    (hb : ∀ k τ', r.RowDominatedBy (b k, τ') (r₀, τ')) (hb' : ∀ τ k, r.RowDominatedBy (τ, b' k) (τ, r₀')) :
    (r.N (level2 0 (kronPaddingCols r₀ r₀' b b' μ μ')) (level2 0 fun _ => (c₀, basePointRight))
      (Matrix.fromRows (p ⊗ₖ (1 : Matrix μ' μ' ℚ)) ((1 : Matrix μ μ ℚ) ⊗ₖ p')) : ℝ) =
      r₁.N (level2 0 b) (level2 0 fun _ => c₀) p * Fintype.card μ' +
        Fintype.card μ * r₂.N (level2 0 b') (level2 0 fun _ => basePointRight) p' -
        r₁.N (level2 0 b) (level2 0 fun _ => c₀) p * r₂.N (level2 0 b') (level2 0 fun _ => basePointRight) p' := by
  have h := kron_padded_col_rank_eq hs.reflect2 hm.reflect2 hp.reflect2 hp'.reflect2 (by rw [dual_rank_tag_zero, Matrix.transpose_one, hu])
    (by rw [dual_rank_tag_zero, Matrix.transpose_one, hu']) (fun k τ' => dual_col_dominated_of_row (hb k τ')) fun τ k => dual_col_dominated_of_row (hb' τ k)
  simpa only [dual_rank_tag_zero, Matrix.transpose_fromCols, ← Matrix.kroneckerMap_transpose, Matrix.transpose_transpose,
    Matrix.transpose_one] using h

end AuxiliaryTheory.PlanarValuation.ProductRank
