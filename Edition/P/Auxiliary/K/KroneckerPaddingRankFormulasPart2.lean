/- Reading edition
Studies Kronecker multiplicative rank functions together with affine row and column
padding identities, bounding sigma subspaces of tensor products to derive
inclusion-exclusion style formulas for padded products.
-/

module

public import P.Auxiliary.R.RankRealizationQuotientDimensionsPart2
public import P.Auxiliary.O.OrderedRankRealizationExistsPart2

@[expose] public section

open Finset (univ mem_univ)
open Filter Topology
open scoped NNReal ENNReal Kronecker
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.Congruence2
open SubmoduleModel.Sub

theorem rel_submodular_of_le_sup (M : MeasuredSystem.{0} ℚ) {μ : Type} [Fintype μ] {X Y Z K : M.toSubmoduleModel.Sub μ}
    (hX : Z ≤ X ⊔ K) (hY : Z ≤ Y ⊔ K) :
    M.rel (X ⊔ Y) K + M.rel Z K ≤ M.rel X K + M.rel Y K := by
  have e : M.rel X K = M.rel X (Z ⊔ K) + M.rel Z K := by
    rw [← M.rel_sup_left X K, show X ⊔ K = X ⊔ (Z ⊔ K) from le_antisymm
      (sup_le_sup_left le_sup_right _) (sup_le le_sup_left (sup_le hX le_sup_right)),
      M.rel_add le_sup_right le_sup_right, M.rel_sup_left, M.rel_sup_left]
  rw [e, add_right_comm]
  gcongr
  calc _ ≤ _ := M.rel_triangle _ (Y ⊔ K) _
    _ = M.rel X (Y ⊔ K) + M.rel Y K := by
      rw [M.rel_sup_left, ← M.rel_sup_left (X ⊔ Y), ← M.rel_sup_left X, sup_assoc, ← sup_assoc Y,
        sup_idem]
    _ ≤ _ := by gcongr; exact M.rel_anti_right _ (sup_le hY le_sup_right)

theorem le_of_exp_mul_le_add {x y c : ℝ} (h : ∀ v ≥ (0 : ℝ), Real.exp v * x ≤ Real.exp v * y + c) :
    x ≤ y := by
  by_contra hxy
  have hd : 0 < x - y := by linarith
  obtain ⟨v, hvNonneg, hvMulSubEqAbs⟩ : ∃ v ≥ (0 : ℝ), v * (x - y) = |c| :=
    ⟨|c| / (x - y), by positivity, div_mul_cancel₀ _ hd.ne'⟩
  have := mul_le_mul_of_nonneg_right (Real.add_one_le_exp v) hd.le
  nlinarith [h v hvNonneg, le_abs_self c]

variable {C R C' R' : Type}

def IsKroneckerMultiplicative (r₁ : TaggedMatrixRank C R) (r₂ : TaggedMatrixRank C' R') (r : TaggedMatrixRank (C × C') (R × R')) : Prop :=
  ∀ {ι κ ι' κ' : Type} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ'] (b : κ → Tag R)
    (a : ι → Tag C) (m : Matrix κ ι ℚ) (b' : κ' → Tag R') (a' : ι' → Tag C') (m' : Matrix κ' ι' ℚ),
    r.N (fun k : κ × κ' => (b k.1).mul (b' k.2)) (fun i : ι × ι' => (a i.1).mul (a' i.2))
      (m ⊗ₖ m') = r₁.N b a m * r₂.N b' a' m'

variable {ι κ ι' κ' μ μ' : Type} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ'] [Fintype μ]
  [Fintype μ'] [DecidableEq μ] [DecidableEq μ']

def ColumnAffinePadding (r : TaggedMatrixRank C R) (c₀ : C) (r₀ : R) (a : ι → C) (v : Matrix μ ι ℚ) : Prop :=
  ∀ c : ℝ, 0 ≤ c →
    (r.N (level2 0 fun _ => r₀) (Sum.elim (level2 c a) (level2 0 fun _ : μ => c₀))
        (Matrix.fromCols v 1) : ℝ) =
      (Real.exp c - 1) * r.N (level2 0 fun _ => r₀) (level2 0 a) v + Fintype.card μ

def RowAffinePadding (r : TaggedMatrixRank C R) (c₀ : C) (r₀ : R) (b : κ → R) (v : Matrix κ μ ℚ) : Prop :=
  ∀ c : ℝ, 0 ≤ c →
    (r.N (Sum.elim (level2 (-c) b) (level2 0 fun _ : μ => r₀)) (level2 0 fun _ => c₀)
        (Matrix.fromRows v 1) : ℝ) =
      (Real.exp c - 1) * r.N (level2 0 b) (level2 0 fun _ => c₀) v + Fintype.card μ

variable {r₁ : TaggedMatrixRank C R} {r₂ : TaggedMatrixRank C' R'} {r : TaggedMatrixRank (C × C') (R × R')}

theorem IsKroneckerMultiplicative.level2 (h : IsKroneckerMultiplicative r₁ r₂ r) (b : κ → R) (a : ι → C) (m : Matrix κ ι ℚ)
    (b' : κ' → R') (a' : ι' → C') (m' : Matrix κ' ι' ℚ) :
    (r.N (level2 0 fun k : κ × κ' => (b k.1, b' k.2)) (level2 0 fun i : ι × ι' => (a i.1, a' i.2))
        (m ⊗ₖ m') : ℝ) =
      r₁.N (level2 0 b) (level2 0 a) m * r₂.N (level2 0 b') (level2 0 a') m' := by
  have e := h (Congruence2.level2 0 b) (Congruence2.level2 0 a) m (Congruence2.level2 0 b')
    (Congruence2.level2 0 a') m'
  simp only [Tag.mul, Congruence2.level2, add_zero] at e
  exact_mod_cast e

theorem rank_shift_col_eq_exp_mul {r : TaggedMatrixRank C R} (hs : r.IsEigen) (b : κ → Tag R) (a : ι → C) (m : Matrix κ ι ℚ)
    (c : ℝ) : (r.N b (level2 c a) m : ℝ) = Real.exp c * r.N b (level2 0 a) m := by
  rw [← hs.col]
  congr 2
  funext i
  simp [level2, Tag.up]

section join
variable {c₀ : C} {r₀ : R} {basePointPrime : C'} {r₀' : R'} {a : ι → C} {a' : ι' → C'} (v : Matrix μ ι ℚ)
  (v' : Matrix μ' ι' ℚ) (ρ : RankRealization r)

omit [DecidableEq μ] in
theorem sigma_kron_le_sup_of_right_dominated (hb' : ∀ u j, r.ColumnDominatedBy (u, a' j) (u, basePointPrime)) (h : ℝ) (k₀ : Tag (R × R')) :
    span2 (v ⊗ₖ v') (ρ.U ∘ level2 h fun i => (a i.1, a' i.2)) ≤
      span2 (v ⊗ₖ (1 : Matrix μ' μ' ℚ)) (ρ.U ∘ level2 h fun i => (a i.1, basePointPrime)) ⊔ pow _ (ρ.K k₀) := by
  classical
  refine column_sum_le_sup_pow_of_expansion _ _ fun ⟨i₁, i₂⟩ => ⟨fun j => if j.1 = i₁ then v' j.2 i₂ else 0,
    fun m => by simp [Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Matrix.one_apply], ?_⟩
  · rintro ⟨j₁, j₂⟩ hj
    obtain rfl : j₁ = i₁ := by by_contra hNonzero; simp [hNonzero] at hj
    exact U_le_base_sup_K_of_col_dominated ρ (hb' _ _) h k₀

omit [DecidableEq μ'] in
theorem sigma_kron_le_sup_of_left_dominated (hb : ∀ i u', r.ColumnDominatedBy (a i, u') (c₀, u')) (h : ℝ) (k₀ : Tag (R × R')) :
    span2 (v ⊗ₖ v') (ρ.U ∘ level2 h fun i => (a i.1, a' i.2)) ≤
      span2 ((1 : Matrix μ μ ℚ) ⊗ₖ v') (ρ.U ∘ level2 h fun i => (c₀, a' i.2)) ⊔ pow _ (ρ.K k₀) := by
  classical
  refine column_sum_le_sup_pow_of_expansion _ _ fun ⟨i₁, i₂⟩ => ⟨fun j => if j.2 = i₂ then v j.1 i₁ else 0,
    fun m => by
      simp [Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Matrix.one_apply, mul_comm], ?_⟩
  · rintro ⟨j₁, j₂⟩ hj
    obtain rfl : j₂ = i₂ := by by_contra hNonzero; simp [hNonzero] at hj
    exact U_le_base_sup_K_of_col_dominated ρ (hb _ _) h k₀

def kronPaddingCols (c₀ : C) (basePointPrime : C') (a : ι → C) (a' : ι' → C') (μ μ' : Type) :
    (ι × μ') ⊕ (μ × ι') → C × C' :=
  Sum.elim (fun i => (a i.1, basePointPrime)) fun i => (c₀, a' i.2)

theorem sigma_from_cols_eq_sup (h : ℝ) :
    span2 (Matrix.fromCols (v ⊗ₖ (1 : Matrix μ' μ' ℚ)) ((1 : Matrix μ μ ℚ) ⊗ₖ v'))
        (ρ.U ∘ level2 h (kronPaddingCols c₀ basePointPrime a a' μ μ')) =
      span2 (v ⊗ₖ (1 : Matrix μ' μ' ℚ)) (ρ.U ∘ level2 h fun i => (a i.1, basePointPrime)) ⊔
        span2 ((1 : Matrix μ μ ℚ) ⊗ₖ v') (ρ.U ∘ level2 h fun i => (c₀, a' i.2)) := by
  rw [← span_fromCols]
  congr 1
  funext x
  cases x <;> rfl

theorem sigma_padded_kron_le_sup (h : ℝ) :
    span2 (Matrix.fromCols v 1 ⊗ₖ Matrix.fromCols v' 1) (ρ.U ∘ fun i =>
        (Sum.elim (level2 h a) (level2 0 fun _ : μ => c₀) i.1).mul
          (Sum.elim (level2 h a') (level2 0 fun _ : μ' => basePointPrime) i.2)) ≤
      (span2 (v ⊗ₖ v') (ρ.U ∘ level2 (h + h) fun i => (a i.1, a' i.2)) ⊔
        span2 (Matrix.fromCols (v ⊗ₖ (1 : Matrix μ' μ' ℚ)) ((1 : Matrix μ μ ℚ) ⊗ₖ v'))
          (ρ.U ∘ level2 h (kronPaddingCols c₀ basePointPrime a a' μ μ'))) ⊔
        span2 ((1 : Matrix μ μ ℚ) ⊗ₖ (1 : Matrix μ' μ' ℚ)) (ρ.U ∘ level2 0 fun _ => (c₀, basePointPrime)) := by
  refine column_sum_le ?_
  rintro ⟨i | u, j | u'⟩
  on_goal 4 => refine le_sup_of_le_right ?_; convert mapVector_le_sigma _ _ (u, u') using 2
  on_goal 3 =>
    refine le_sup_of_le_left (le_sup_of_le_right ?_)
    convert mapVector_le_sigma _ _ (Sum.inr (u, j)) using 2
  on_goal 2 =>
    refine le_sup_of_le_left (le_sup_of_le_right ?_)
    convert mapVector_le_sigma _ _ (Sum.inl (i, u')) using 2
  on_goal 1 =>
    refine le_sup_of_le_left (le_sup_of_le_left ?_); convert mapVector_le_sigma _ _ (i, j) using 2
  all_goals try funext m
  all_goals simp [Tag.mul, level2, kronPaddingCols, Matrix.kroneckerMap_apply]

variable {v v'}
theorem kron_padded_col_rank_bound (hs : r.IsEigen) (hm : IsKroneckerMultiplicative r₁ r₂ r) (hp : ColumnAffinePadding r₁ c₀ r₀ a v)
    (hp' : ColumnAffinePadding r₂ basePointPrime r₀' a' v')
    (hu : (r₁.N (level2 0 fun _ => r₀) (level2 0 fun _ => c₀) (1 : Matrix μ μ ℚ) : ℝ) = Fintype.card μ)
    (hu' : (r₂.N (level2 0 fun _ => r₀') (level2 0 fun _ => basePointPrime) (1 : Matrix μ' μ' ℚ) : ℝ) =
      Fintype.card μ')
    (hb : ∀ i u', r.ColumnDominatedBy (a i, u') (c₀, u')) (hb' : ∀ u j, r.ColumnDominatedBy (u, a' j) (u, basePointPrime)) :
    (r.N (level2 0 fun _ => (r₀, r₀')) (level2 0 (kronPaddingCols c₀ basePointPrime a a' μ μ'))
      (Matrix.fromCols (v ⊗ₖ (1 : Matrix μ' μ' ℚ)) ((1 : Matrix μ μ ℚ) ⊗ₖ v')) : ℝ) =
      r₁.N (level2 0 fun _ => r₀) (level2 0 a) v * Fintype.card μ' +
        Fintype.card μ * r₂.N (level2 0 fun _ => r₀') (level2 0 a') v' -
        r₁.N (level2 0 fun _ => r₀) (level2 0 a) v * r₂.N (level2 0 fun _ => r₀') (level2 0 a') v' := by
  obtain ⟨ρ⟩ := OrderedMatrixRank.nonempty_associated_structure r
  have hk : (level2 0 fun _ : μ × μ' => (r₀, r₀')) = fun _ => (⟨(r₀, r₀'), 0⟩ : Tag (R × R')) := rfl
  have hP := hm.level2 (fun _ => r₀) a v (fun _ => r₀') a' v'
  have hD : ∀ c, (r.N (level2 0 fun _ => (r₀, r₀')) (level2 c fun i => (a i.1, a' i.2)) (v ⊗ₖ v') : ℝ) =
      Real.exp c *
        (r₁.N (level2 0 fun _ => r₀) (level2 0 a) v * r₂.N (level2 0 fun _ => r₀') (level2 0 a') v') :=
    fun c => by rw [rank_shift_col_eq_exp_mul hs, hP]
  have hA := hm.level2 (fun _ => r₀) a v (fun _ => r₀') (fun _ => basePointPrime) (1 : Matrix μ' μ' ℚ)
  have hB := hm.level2 (fun _ => r₀) (fun _ => c₀) (1 : Matrix μ μ ℚ) (fun _ => r₀') a' v'
  have hM := hm.level2 (fun _ => r₀) (fun _ => c₀) (1 : Matrix μ μ ℚ) (fun _ => r₀') (fun _ => basePointPrime)
    (1 : Matrix μ' μ' ℚ)
  have hAtConstantPair := rank_shift_col_eq_exp_mul hs (level2 0 fun _ => (r₀, r₀')) (kronPaddingCols c₀ basePointPrime a a' μ μ')
    (Matrix.fromCols (v ⊗ₖ (1 : Matrix μ' μ' ℚ)) ((1 : Matrix μ μ ℚ) ⊗ₖ v'))
  have h1 := rel_submodular_of_le_sup ρ.M.toMeasuredSystem (sigma_kron_le_sup_of_right_dominated v v' ρ hb' 0 ⟨(r₀, r₀'), 0⟩)
    (sigma_kron_le_sup_of_left_dominated v v' ρ hb 0 ⟨(r₀, r₀'), 0⟩)
  rw [← sigma_from_cols_eq_sup] at h1
  simp only [rel_column_span_pow_eq_rank, ← hk] at h1
  norm_cast at h1
  have hFirstRealBound := NNReal.coe_le_coe.mpr h1
  push_cast at hFirstRealBound
  rw [hu] at hB hM
  rw [hu'] at hA hM
  refine le_antisymm (by rw [hP, hA, hB] at hFirstRealBound; linarith)
    ((fun x y (h : ∀ c ≥ (0 : ℝ), _ ≤ _ + x) => le_of_exp_mul_le_add (x := x) (y := y) h) _ _
      fun c hc => ?_)
  have hle : ∀ i : ι × ι',
      level2 c (fun i => (a i.1, a' i.2)) i ≤ level2 (c + c) (fun i => (a i.1, a' i.2)) i :=
    fun i => ⟨rfl, show c ≤ c + c by linarith⟩
  have hTensorBound : span2 (v ⊗ₖ v') (ρ.U ∘ level2 c fun i => (a i.1, a' i.2)) ≤
      span2 (v ⊗ₖ v') (ρ.U ∘ level2 (c + c) fun i => (a i.1, a' i.2)) ⊔
        pow _ (ρ.K ⟨(r₀, r₀'), 0⟩) :=
    le_sup_of_le_left (column_sum_le fun i =>
      (vectorImage_mono _ (ρ.monoLeft (hle i))).trans
        (mapVector_le_sigma (v ⊗ₖ v') (ρ.U ∘ level2 (c + c) fun i => (a i.1, a' i.2)) i))
  have hTensorSupBound := (sigma_kron_le_sup_of_right_dominated v v' ρ hb' c ⟨(r₀, r₀'), 0⟩).trans (sup_le_sup_right
    (le_sup_left.trans (sigma_from_cols_eq_sup (c₀ := c₀) (basePointPrime := basePointPrime) (a := a) (a' := a') v v' ρ c).ge) _)
  have h3 := (ρ.M.rel_mono_left (sigma_padded_kron_le_sup (c₀ := c₀) (basePointPrime := basePointPrime) (a := a) (a' := a') v v' ρ c)
    (pow _ (ρ.K ⟨(r₀, r₀'), 0⟩))).trans
    ((self_le_add_right _ _).trans (rel_submodular_of_le_sup ρ.M.toMeasuredSystem (Z := ⊥) bot_le bot_le))
  have comb : ∀ {E S M D X J : ℝ≥0∞}, E ≤ S + M → S + D ≤ X + J → E + D ≤ X + J + M :=
    fun h3 h2 => (add_le_add h3 le_rfl).trans (by rw [add_right_comm]; exact add_le_add h2 le_rfl)
  have h4 := comb h3 (rel_submodular_of_le_sup ρ.M.toMeasuredSystem hTensorBound hTensorSupBound)
  simp only [rel_column_span_pow_eq_rank, ← hk] at h4
  norm_cast at h4
  have hFourthRealBound := NNReal.coe_le_coe.mpr h4
  push_cast at hFourthRealBound
  have e := hm (level2 0 fun _ : μ => r₀) (Sum.elim (level2 c a) (level2 0 fun _ : μ => c₀))
    (Matrix.fromCols v 1) (level2 0 fun _ : μ' => r₀') (Sum.elim (level2 c a') (level2 0 fun _ : μ' => basePointPrime))
    (Matrix.fromCols v' 1)
  rw [show (fun k : μ × μ' => (level2 0 (fun _ => r₀) k.1).mul (level2 0 (fun _ => r₀') k.2)) =
    level2 0 fun _ => (r₀, r₀') by funext; simp [Tag.mul, level2]] at e
  rw [e, NNReal.coe_mul, hp c hc, hp' c hc, hD, hD, hAtConstantPair, hM, Real.exp_add] at hFourthRealBound
  nlinarith [hFourthRealBound]
end join

omit [Fintype ι] in
theorem neg_comp_tag_eq (h : ℝ) (a : ι → C) : Tag.neg2 ∘ level2 h a = level2 (-h) a := rfl

theorem dual_rank_tag_zero (r : TaggedMatrixRank C R) (b : κ → C) (a : ι → R) (m : Matrix κ ι ℚ) :
    r.reflect2.N (level2 0 b) (level2 0 a) m = r.N (level2 0 a) (level2 0 b) m.transpose := by
  rw [OrderedMatrixRank.dual_rank_apply, neg_comp_tag_eq, neg_comp_tag_eq, neg_zero]

theorem IsKroneckerMultiplicative.reflect2 (h : IsKroneckerMultiplicative r₁ r₂ r) : IsKroneckerMultiplicative r₁.reflect2 r₂.reflect2 r.reflect2 := by
  unfold IsKroneckerMultiplicative
  intros
  simp only [OrderedMatrixRank.dual_rank_apply, ← Matrix.kroneckerMap_transpose]
  rw [← h]
  congr 1 <;> funext x <;> simp [Tag.neg2, Tag.mul, add_comm]

theorem RowAffinePadding.reflect2 {r : TaggedMatrixRank C R} {c₀ : C} {r₀ : R} {b : κ → R} {v : Matrix κ μ ℚ}
    (h : RowAffinePadding r c₀ r₀ b v) : ColumnAffinePadding r.reflect2 r₀ c₀ b v.transpose := by
  intro c hc
  simpa [OrderedMatrixRank.dual_rank_apply, Matrix.transpose_fromCols, Sum.comp_elim, neg_comp_tag_eq] using h c hc

theorem dual_col_dominated_of_row {r : TaggedMatrixRank C R} {τ t₀ : R} (h : r.RowDominatedBy τ t₀) : r.reflect2.ColumnDominatedBy τ t₀ := by
  intro ι κ _ _ b a m t
  simp only [OrderedMatrixRank.dual_rank_apply]
  convert h (Tag.neg2 ∘ a) (Tag.neg2 ∘ b) m.transpose (-t) using 2 <;> funext o <;> cases o <;> rfl

theorem kron_padded_row_rank_bound {c₀ : C} {r₀ : R} {basePointPrime : C'} {r₀' : R'} {b : κ → R} {b' : κ' → R'}
    {p : Matrix κ μ ℚ} {p' : Matrix κ' μ' ℚ} (hs : r.IsEigen) (hm : IsKroneckerMultiplicative r₁ r₂ r)
    (hp : RowAffinePadding r₁ c₀ r₀ b p) (hp' : RowAffinePadding r₂ basePointPrime r₀' b' p')
    (hu : (r₁.N (level2 0 fun _ => r₀) (level2 0 fun _ => c₀) (1 : Matrix μ μ ℚ) : ℝ) = Fintype.card μ)
    (hu' : (r₂.N (level2 0 fun _ => r₀') (level2 0 fun _ => basePointPrime) (1 : Matrix μ' μ' ℚ) : ℝ) =
      Fintype.card μ')
    (hb : ∀ k τ', r.RowDominatedBy (b k, τ') (r₀, τ')) (hb' : ∀ τ k, r.RowDominatedBy (τ, b' k) (τ, r₀')) :
    (r.N (level2 0 (kronPaddingCols r₀ r₀' b b' μ μ')) (level2 0 fun _ => (c₀, basePointPrime))
      (Matrix.fromRows (p ⊗ₖ (1 : Matrix μ' μ' ℚ)) ((1 : Matrix μ μ ℚ) ⊗ₖ p')) : ℝ) =
      r₁.N (level2 0 b) (level2 0 fun _ => c₀) p * Fintype.card μ' +
        Fintype.card μ * r₂.N (level2 0 b') (level2 0 fun _ => basePointPrime) p' -
        r₁.N (level2 0 b) (level2 0 fun _ => c₀) p * r₂.N (level2 0 b') (level2 0 fun _ => basePointPrime) p' := by
  have e := kron_padded_col_rank_bound (v := p.transpose) (v' := p'.transpose) hs.reflect2 hm.reflect2 hp.reflect2 hp'.reflect2
    (by rw [dual_rank_tag_zero, Matrix.transpose_one, hu]) (by rw [dual_rank_tag_zero, Matrix.transpose_one, hu'])
    (dual_col_dominated_of_row <| hb · ·) (dual_col_dominated_of_row <| hb' · ·)
  simpa [dual_rank_tag_zero, Matrix.transpose_fromCols, ← Matrix.kroneckerMap_transpose] using e

end AuxiliaryTheory.PlanarValuation.Congruence2
