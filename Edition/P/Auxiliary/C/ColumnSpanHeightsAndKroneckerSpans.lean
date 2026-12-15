/- Reading edition
Defines real-valued relative heights over a base subspace, proves modular and four-point
inequalities, identifies column-span heights with norms, and records Kronecker span join
identities and a height bound.
-/

module

public import P.Auxiliary.P.PreorderedMatrixFunctionalWitness
public import P.Auxiliary.M.MatrixRankModelsAndRayInfima
public import P.Auxiliary.M.MatrixSubmoduleFunctoriality
public import P.Auxiliary.R.RelativeMeasureModularity
public import P.Auxiliary.M.MeasuredSubmodulePowersAndRelativeBounds

@[expose] public section

open Finset
open scoped NNReal ENNReal
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.UltralimitNorms
open SubmoduleModel SubmoduleModel.Sub

section lattice
variable (M : MeasuredSystem.{0} ℚ) {σ : Type} [Fintype σ] (K : M.toSubmoduleModel.Sub σ)

def relHeight (X : M.toSubmoduleModel.Sub σ) : ℝ := (M.rel X K).toReal

variable {M K} {T X Y : M.toSubmoduleModel.Sub σ}

theorem relHeight_mono (h : X ≤ Y) (hY : M.rel Y K ≠ ∞) : relHeight M K X ≤ relHeight M K Y :=
  ENNReal.toReal_mono hY (M.rel_mono_left h K)

theorem relHeight_inf_modular (hT : M.rel T K ≠ ∞) (hX : K ≤ X) (hY : K ≤ Y) (hX' : X ≤ T) (hY' : Y ≤ T) :
    relHeight M K (X ⊓ Y) = relHeight M K X + relHeight M K Y - relHeight M K (X ⊔ Y) := by
  have fin {Z : M.toSubmoduleModel.Sub σ} (h : Z ≤ T) : M.rel Z K ≠ ∞ := ne_top_of_le_ne_top hT (M.rel_mono_left h K)
  have h := congrArg ENNReal.toReal (M.rel_add_rel_eq_rel_sup_add_rel_inf hX hY)
  rw [sup_idem, inf_idem, ENNReal.toReal_add (fin hX') (fin hY'),
    ENNReal.toReal_add (fin (sup_le hX' hY')) (fin (inf_le_left.trans hX'))] at h
  simp only [relHeight]
  linarith

theorem relHeight_four_point {a b c d : M.toSubmoduleModel.Sub σ} (ha : K ≤ a) (hb : K ≤ b) (hc : K ≤ c) (hd : K ≤ d)
    (hT : M.rel ((a ⊔ b) ⊔ (c ⊔ d)) K ≠ ∞) :
    relHeight M K (a ⊓ c) + relHeight M K (b ⊓ d) - relHeight M K ((a ⊔ b) ⊓ (c ⊔ d)) ≤ relHeight M K (a ⊓ d) := by
  have fin {Z : M.toSubmoduleModel.Sub σ} (h : Z ≤ a ⊔ b) : M.rel Z K ≠ ∞ :=
    ne_top_of_le_ne_top hT (M.rel_mono_left (h.trans le_sup_left) K)
  have hInfEstimate := relHeight_inf_modular (fin le_rfl) (le_inf ha hc) (le_inf hb hd) (inf_le_left.trans le_sup_left)
    (inf_le_left.trans le_sup_right)
  have meet : relHeight M K ((a ⊓ c) ⊓ (b ⊓ d)) ≤ relHeight M K (a ⊓ d) :=
    relHeight_mono (inf_le_inf inf_le_left inf_le_right) (fin (inf_le_left.trans le_sup_left))
  have join : relHeight M K ((a ⊓ c) ⊔ (b ⊓ d)) ≤ relHeight M K ((a ⊔ b) ⊓ (c ⊔ d)) :=
    relHeight_mono (le_inf (sup_le_sup inf_le_left inf_le_left) (sup_le_sup inf_le_right inf_le_right))
      (fin inf_le_left)
  linarith
end lattice

section span2
variable {M : SubmoduleModel.{0} ℚ} {ι σ : Type} [Fintype ι] [Fintype σ]

theorem column_le_span (q : Matrix σ ι ℚ) (U : ι → M.Sub Unit) (i : ι) : mapVector (fun m => q m i) (U i) ≤ span2 q U :=
  le_sup (f := fun i => mapVector (fun m => q m i) (U i)) (mem_univ i)

theorem map_vector_le_pow (v : σ → ℚ) (U : M.Sub Unit) : mapVector v U ≤ pow σ U := by
  simpa only [pow_unit, mapVector] using map_pow_le (Matrix.of fun i (_ : Unit) => v i) U

theorem cutOut_one [DecidableEq σ] (K : M.Sub Unit) : importedIteratedJumpAckermannBound (1 : Matrix σ σ ℚ) (fun _ => K) = pow σ K := by
  rw [pow_eq_finset_inf_comap, importedIteratedJumpAckermannBound]
  congr 1
  funext k
  congr 1
  funext _ m
  simp [selectionMatrix, Matrix.one_apply, eq_comm]

theorem span_one [DecidableEq σ] (U : M.Sub Unit) : span2 (1 : Matrix σ σ ℚ) (fun _ => U) = pow σ U :=
  (OrderedRankRealization.span_one _).trans (cutOut_one U)
end span2

section span
variable {C R : Type} [Preorder C] [Preorder R] {r : OrderedMatrixRank C R} (ρ : RankRealization r) (k : R)
  {ι ι' σ : Type} [Fintype ι] [Fintype ι'] [Fintype σ]

def span_bounded_elements_eq_top (a : ι → C) (v : Matrix σ ι ℚ) : ρ.Sub σ := span2 v (ρ.U ∘ a) ⊔ pow σ (ρ.K k)

theorem pow_le_column_span_with_base (a : ι → C) (v : Matrix σ ι ℚ) : pow σ (ρ.K k) ≤ span_bounded_elements_eq_top ρ k a v := le_sup_right

theorem map_vector_le_column_span_with_base (a : ι → C) (v : Matrix σ ι ℚ) (i : ι) : mapVector (fun m => v m i) (ρ.U (a i)) ≤ span_bounded_elements_eq_top ρ k a v :=
  (column_le_span v (ρ.U ∘ a) i).trans le_sup_left

theorem column_span_with_base_le {a : ι → C} {v : Matrix σ ι ℚ} {T : ρ.Sub σ} (hK : pow σ (ρ.K k) ≤ T)
    (h : ∀ i, mapVector (fun m => v m i) (ρ.U (a i)) ≤ T) : span_bounded_elements_eq_top ρ k a v ≤ T :=
  sup_le (Finset.sup_le fun i _ => h i) hK

theorem rel_columnSpan_eq_norm (a : ι → C) (v : Matrix σ ι ℚ) :
    ρ.M.rel (span_bounded_elements_eq_top ρ k a v) (pow σ (ρ.K k)) = r.N (fun _ : σ => k) a v := by
  classical
  have h := ρ.rel_eq a (fun _ : σ => k) 1 v
  rw [Matrix.one_mul] at h
  rw [span_bounded_elements_eq_top, ρ.M.rel_sup_left, ← cutOut_one]
  exact h

theorem rel_columnSpan_ne_top (a : ι → C) (v : Matrix σ ι ℚ) : ρ.M.rel (span_bounded_elements_eq_top ρ k a v) (pow σ (ρ.K k)) ≠ ∞ := by
  rw [rel_columnSpan_eq_norm]
  exact ENNReal.coe_ne_top

theorem relHeight_columnSpan (a : ι → C) (v : Matrix σ ι ℚ) :
    relHeight ρ.M.toMeasuredSystem (pow σ (ρ.K k)) (span_bounded_elements_eq_top ρ k a v) = r.N (fun _ : σ => k) a v :=
  congrArg ENNReal.toReal (rel_columnSpan_eq_norm ρ k a v)

theorem column_span_with_base_from_cols (a : ι → C) (a' : ι' → C) (v : Matrix σ ι ℚ) (v' : Matrix σ ι' ℚ) :
    span_bounded_elements_eq_top ρ k (Sum.elim a a') (Matrix.fromCols v v') = span_bounded_elements_eq_top ρ k a v ⊔ span_bounded_elements_eq_top ρ k a' v' := by
  rw [span_bounded_elements_eq_top, Sum.comp_elim, OrderedRankRealization.span_fromCols, sup_sup_distrib_right]
  rfl

theorem relHeight_columnSpan_inf (a : ι → C) (a' : ι' → C) (v : Matrix σ ι ℚ) (v' : Matrix σ ι' ℚ) :
    relHeight ρ.M.toMeasuredSystem (pow σ (ρ.K k)) (span_bounded_elements_eq_top ρ k a v ⊓ span_bounded_elements_eq_top ρ k a' v') =
      r.N (fun _ : σ => k) a v + r.N (fun _ : σ => k) a' v' -
        r.N (fun _ : σ => k) (Sum.elim a a') (Matrix.fromCols v v') := by
  have hT := rel_columnSpan_ne_top ρ k (Sum.elim a a') (Matrix.fromCols v v')
  rw [column_span_with_base_from_cols] at hT
  rw [relHeight_inf_modular hT (pow_le_column_span_with_base ..) (pow_le_column_span_with_base ..) le_sup_left le_sup_right, ← column_span_with_base_from_cols, relHeight_columnSpan, relHeight_columnSpan,
    relHeight_columnSpan]

theorem column_span_with_base_one [DecidableEq σ] (c : C) : span_bounded_elements_eq_top ρ k (fun _ : σ => c) 1 = pow σ (ρ.U c ⊔ ρ.K k) := by
  rw [pow_sup, ← span_one (ρ.U c)]
  rfl
end span

theorem norm_const_one_eq_card_mul {C R : Type} [Preorder C] [Preorder R] (r : OrderedMatrixRank C R) (k : R) (c : C) (σ : Type) [Fintype σ]
    [DecidableEq σ] : (r.N (fun _ : σ => k) (fun _ : σ => c) 1 : ℝ) = Fintype.card σ * r.one2 k c := by
  obtain ⟨ρ⟩ := r.nonempty_associated_structure
  have h (τ : Type) [Fintype τ] [DecidableEq τ] : (r.N (fun _ : τ => k) (fun _ : τ => c) 1 : ℝ) =
      Fintype.card τ * (ρ.M.rel (ρ.U c ⊔ ρ.K k) (ρ.K k)).toReal := by
    rw [← relHeight_columnSpan ρ, column_span_with_base_one, relHeight, ρ.M.rel_pow_eq_card_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast]
  rw [OrderedMatrixRank.one2, h σ, h Unit, Fintype.card_unit, Nat.cast_one, one_mul]

section kroneckerIdentity
variable {C C' R : Type} {r : TaggedMatrixRank (C × C') R} (ρ : RankRealization r) (k : Tag R)
  {ι κ ι' κ' σ σ' : Type} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ'] [Fintype σ] [Fintype σ']

def kroneckerIdentity (a : ι → Tag C) (v : Matrix σ ι ℚ) (a' : ι' → Tag C') (v' : Matrix σ' ι' ℚ) : ρ.Sub (σ × σ') :=
  span_bounded_elements_eq_top ρ k (fun i : ι × ι' => (a i.1).mul (a' i.2)) (Matrix.kroneckerMap (· * ·) v v')

theorem pow_le_kronecker (a : ι → Tag C) (v : Matrix σ ι ℚ) (a' : ι' → Tag C') (v' : Matrix σ' ι' ℚ) :
    pow (σ × σ') (ρ.K k) ≤ kroneckerIdentity ρ k a v a' v' := le_sup_right

theorem column_le_kronecker (a : ι → Tag C) (v : Matrix σ ι ℚ) (a' : ι' → Tag C') (v' : Matrix σ' ι' ℚ) (i : ι) (j : ι') :
    mapVector (fun m : σ × σ' => v m.1 i * v' m.2 j) (ρ.U ((a i).mul (a' j))) ≤ kroneckerIdentity ρ k a v a' v' :=
  map_vector_le_column_span_with_base ρ k (fun i : ι × ι' => (a i.1).mul (a' i.2)) (Matrix.kroneckerMap (· * ·) v v') (i, j)

theorem kronecker_sup_left (a : ι → Tag C) (b : κ → Tag C) (v : Matrix σ ι ℚ) (w : Matrix σ κ ℚ) (a' : ι' → Tag C')
    (v' : Matrix σ' ι' ℚ) :
    kroneckerIdentity ρ k a v a' v' ⊔ kroneckerIdentity ρ k b w a' v' = kroneckerIdentity ρ k (Sum.elim a b) (Matrix.fromCols v w) a' v' := by
  refine le_antisymm (sup_le (column_span_with_base_le ρ k (pow_le_column_span_with_base ..) fun i => ?_) (column_span_with_base_le ρ k (pow_le_column_span_with_base ..) fun i => ?_))
    (column_span_with_base_le ρ k (le_sup_of_le_left (pow_le_column_span_with_base ..)) ?_)
  · exact column_le_kronecker ρ k (Sum.elim a b) (Matrix.fromCols v w) a' v' (.inl i.1) i.2
  · exact column_le_kronecker ρ k (Sum.elim a b) (Matrix.fromCols v w) a' v' (.inr i.1) i.2
  · rintro ⟨i | i, j⟩
    · exact le_sup_of_le_left (column_le_kronecker ρ k a v a' v' i j)
    · exact le_sup_of_le_right (column_le_kronecker ρ k b w a' v' i j)

theorem kronecker_sup_right (a : ι → Tag C) (v : Matrix σ ι ℚ) (a' : ι' → Tag C') (b' : κ' → Tag C') (v' : Matrix σ' ι' ℚ)
    (w' : Matrix σ' κ' ℚ) :
    kroneckerIdentity ρ k a v a' v' ⊔ kroneckerIdentity ρ k a v b' w' = kroneckerIdentity ρ k a v (Sum.elim a' b') (Matrix.fromCols v' w') := by
  refine le_antisymm (sup_le (column_span_with_base_le ρ k (pow_le_column_span_with_base ..) fun i => ?_) (column_span_with_base_le ρ k (pow_le_column_span_with_base ..) fun i => ?_))
    (column_span_with_base_le ρ k (le_sup_of_le_left (pow_le_column_span_with_base ..)) ?_)
  · exact column_le_kronecker ρ k a v (Sum.elim a' b') (Matrix.fromCols v' w') i.1 (.inl i.2)
  · exact column_le_kronecker ρ k a v (Sum.elim a' b') (Matrix.fromCols v' w') i.1 (.inr i.2)
  · rintro ⟨i, j | j⟩
    · exact le_sup_of_le_left (column_le_kronecker ρ k a v a' v' i j)
    · exact le_sup_of_le_right (column_le_kronecker ρ k a v b' w' i j)
end kroneckerIdentity

theorem norm_fromCols_height_bound {C R : Type} (r : TaggedMatrixRank C R) (k : Tag R) {c₀ : C} (hc : ∀ c, r.ColumnDominatedBy c c₀) {ι σ : Type}
    [Fintype ι] [Fintype σ] [DecidableEq σ] (a : ι → C) (v : Matrix σ ι ℚ) {c : ℝ} (h0 : 0 ≤ c) :
    (r.N (fun _ : σ => k) (Sum.elim (fun i => ⟨a i, c⟩) fun _ : σ => ⟨c₀, 0⟩) (Matrix.fromCols v 1) : ℝ) +
        r.N (fun _ : σ => k) (fun i => ⟨a i, 0⟩) v ≤
      r.N (fun _ : σ => k) (fun i => ⟨a i, c⟩) v + r.N (fun _ : σ => k) (fun _ : σ => ⟨c₀, 0⟩) 1 := by
  obtain ⟨ρ⟩ := r.nonempty_associated_structure
  have high : span_bounded_elements_eq_top ρ k (fun i => ⟨a i, 0⟩) v ≤ span_bounded_elements_eq_top ρ k (fun i => ⟨a i, c⟩) v :=
    column_span_with_base_le ρ k (pow_le_column_span_with_base ..) fun i =>
      (vectorImage_mono _ (ρ.monoLeft (show (⟨a i, 0⟩ : Tag C) ≤ ⟨a i, c⟩ from ⟨rfl, h0⟩))).trans
        (map_vector_le_column_span_with_base ρ k (fun i => ⟨a i, c⟩) v i)
  have plain : span_bounded_elements_eq_top ρ k (fun i => ⟨a i, 0⟩) v ≤ span_bounded_elements_eq_top ρ k (fun _ : σ => ⟨c₀, 0⟩) 1 := by
    refine column_span_with_base_le ρ k (pow_le_column_span_with_base ..) fun i => (map_vector_le_pow ..).trans ?_
    rw [column_span_with_base_one]
    simpa [RankRealization.low] using pow_mono (ι := σ) (ρ.U_le_sup_low_of_col_relation (hc (a i)) 0 fun _ : Unit => k)
  have meet := relHeight_mono (le_inf high plain)
    (ne_top_of_le_ne_top (rel_columnSpan_ne_top ρ k _ v) (ρ.M.rel_mono_left inf_le_left _))
  rw [relHeight_columnSpan_inf, relHeight_columnSpan] at meet
  linarith

end AuxiliaryTheory.PlanarValuation.UltralimitNorms
