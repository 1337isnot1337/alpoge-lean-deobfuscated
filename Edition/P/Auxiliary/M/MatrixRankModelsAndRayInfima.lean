/- Reading edition
Exposes OrderedMatrixRank bounded ultralimits, proves reflect2 preserves
IsTagHomogeneous, builds IntervalDimensionModel when B ≤ A and M.rel A B ≠ ∞, and exposes
RankRealization scaling, dominance, ray-cut GLB, finite approximation and correspondence.
-/

module

public import P.Auxiliary.T.TaggedMatrixRanksAndRealizations
import P.Auxiliary.N.NormMonotonicityAndUltralimits
import P.Auxiliary.I.IntervalQuotientSubspaceEmbedding
import P.Auxiliary.C.ClosureOfMatchedSubspacePairs
import P.Auxiliary.W.WeightedCutOutGreatestLowerBounds

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace AuxiliaryTheory.PlanarValuation

namespace OrderedMatrixRank
variable {C R : Type} [Preorder C] [Preorder R] (r : OrderedMatrixRank C R)
  {ι ι' κ κ' : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']

theorem reindex3 (b : κ → R) (a : ι → C) (m : Matrix κ ι ℚ) (e : ι' ≃ ι) (f : κ' ≃ κ) :
    r.N (b ∘ f) (a ∘ e) (m.submatrix f e) = r.N b a m := NormRealization.reindex3 r b a m e f
theorem rank_le_sum_one (b : κ → R) (a : ι → C) (m : Matrix κ ι ℚ) :
    (r.N b a m : ℝ) ≤ ∑ k, ∑ i, r.one2 (b k) (a i) := NormRealization.rank_le_sum_one r b a m
theorem exists_ultralimit {S : Type} (𝒰 : Ultrafilter S) (r : S → OrderedMatrixRank C R)
    (h : ∀ b a, ∃ B : ℝ, ∀ᶠ σ in (𝒰 : Filter S), (r σ).one2 b a ≤ B) :
    ∃ r' : OrderedMatrixRank C R, ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → R) (a : ι → C) (m : Matrix κ ι ℚ),
      Tendsto (fun σ => (r σ).N b a m) 𝒰 (𝓝 (r'.N b a m)) := NormRealization.exists_ultralimit 𝒰 r h
end OrderedMatrixRank

theorem OrderedMatrixRank.IsTagHomogeneous.reflect2 {C R : Type} {r : TaggedMatrixRank C R} (h : r.IsTagHomogeneous) : r.reflect2.IsTagHomogeneous := by
  have neg_up_eq_up_neg : ∀ {T ι : Type} (c : ℝ) (a : ι → Tag T), Tag.neg2 ∘ Tag.up c ∘ a = Tag.up (-c) ∘ Tag.neg2 ∘ a :=
    fun c a => funext fun i => Tag.ext rfl (neg_add _ _)
  refine ⟨fun b a m c => ?_, fun b a m c => ?_⟩
  · rw [r.dual_rank_apply, r.dual_rank_apply, neg_up_eq_up_neg, h.row, neg_neg]
  · rw [r.dual_rank_apply, r.dual_rank_apply, neg_up_eq_up_neg, h.col]

section len
variable (M : StrictMeasuredSystem.{0} ℚ) {ι : Type} [Fintype ι]

structure IntervalDimensionModel (A B : M.toSubmoduleModel.Sub Unit) where
  N : FiniteRankModel.{0} ℚ
  read : ∀ (ι : Type) [Fintype ι], M.toSubmoduleModel.Sub ι →o N.Sub ι
  surj : ∀ (ι : Type) [Fintype ι] (S : N.Sub ι), ∃ S', B.pow ι ≤ S' ∧ S' ≤ A.pow ι ∧ read ι S' = S
  rel_read_eq : ∀ (ι : Type) [Fintype ι] (S T : M.toSubmoduleModel.Sub ι), B.pow ι ≤ S → S ≤ A.pow ι → B.pow ι ≤ T → T ≤ A.pow ι →
    N.rel (read ι S) (read ι T) = M.rel S T
  read_pow_top : ∀ (ι : Type) [Fintype ι], read ι (A.pow ι) = ⊤
  read_pow_bot : ∀ (ι : Type) [Fintype ι], read ι (B.pow ι) = ⊥
  read_sup : ∀ (ι : Type) [Fintype ι] (S T : M.toSubmoduleModel.Sub ι), B.pow ι ≤ S → S ≤ A.pow ι → B.pow ι ≤ T → T ≤ A.pow ι →
    read ι (S ⊔ T) = read ι S ⊔ read ι T
  read_inf_eq : ∀ (ι : Type) [Fintype ι] (S T : M.toSubmoduleModel.Sub ι), B.pow ι ≤ S → S ≤ A.pow ι → B.pow ι ≤ T → T ≤ A.pow ι →
    read ι (S ⊓ T) = read ι S ⊓ read ι T
  read_map : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) (S : M.toSubmoduleModel.Sub ι), B.pow ι ≤ S →
    S ≤ A.pow ι → read κ (S.map t ⊔ B.pow κ) = (read ι S).map t
  read_comap : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) (T : M.toSubmoduleModel.Sub κ), B.pow κ ≤ T →
    T ≤ A.pow κ → read ι (A.pow ι ⊓ T.comap2 t) = (read κ T).comap2 t

open NormRealization in
theorem nonempty_interval_dimension_model (A B : M.toSubmoduleModel.Sub Unit) (h : B ≤ A) (hfin : M.rel A B ≠ ∞) : Nonempty (IntervalDimensionModel M A B) :=
  ⟨{ N := M.subquotientModel A B h hfin
     read ι _ := restrict h hfin ι
     surj _ _ S := ⟨embedSubquotient S, lower_pow_le_interval_lift S, interval_lift_le_upper_pow S, restrict_embed S⟩
     rel_read_eq _ _ S T hS hS' hT hT' := by rw [rel_eq_rel_embed, embed_restrict_of_between hS hS', embed_restrict_of_between hT hT']
     read_pow_top _ _ := restrict_eq_of_embed_eq embed_top
     read_pow_bot _ _ := restrict_eq_of_embed_eq embed_bot
     read_sup _ _ S T hS hS' hT hT' := restrict_eq_of_embed_eq (by rw [embed_sup, embed_restrict_of_between hS hS', embed_restrict_of_between hT hT'])
     read_inf_eq _ _ S T hS hS' hT hT' := restrict_eq_of_embed_eq (by rw [embed_inf, embed_restrict_of_between hS hS', embed_restrict_of_between hT hT'])
     read_map t S hS hS' := restrict_eq_of_embed_eq (by rw [interval_lift_map, embed_restrict_of_between hS hS'])
     read_comap t T hT hT' := restrict_eq_of_embed_eq (by rw [interval_lift_comap, embed_restrict_of_between hT hT', inf_comm]) }⟩
end len

namespace RankRealization
variable {C R : Type} [Preorder C] [Preorder R] {r r' : OrderedMatrixRank C R} (ρ : RankRealization r)
  {ι κ μ ν LowIdx : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν] [Fintype LowIdx]

theorem rel_high_low_eq_ofReal_onesRank (a : ι → C) (b : κ → R) : ρ.M.rel (ρ.high a) (ρ.low b) = ENNReal.ofReal (r.onesRank b a) :=
  (NormRealization.rel_high_low_eq_ones ρ a b).trans ENNReal.ofReal_coe_nnreal.symm
theorem rel_U_K_eq_ofReal_singletonRank (a : C) (b : R) : ρ.M.rel (ρ.U a) (ρ.K b) = ENNReal.ofReal (r.one2 b a) :=
  (NormRealization.rel_U_K_eq_norm_one ρ a b).trans ENNReal.ofReal_coe_nnreal.symm
theorem CorrespondingSubmodules.rel_eq_mul_of_rank_eq_mul {ρ : RankRealization r} {ρ' : RankRealization r'} {b₀ : LowIdx → R} {c : ℝ≥0}
    (hN : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → R) (a : ι → C) (m : Matrix κ ι ℚ),
      r'.N b a m = c * r.N b a m) {A B : ρ.Sub ι} {A' B' : ρ'.Sub ι}
    (hA : CorrespondingSubmodules ρ ρ' b₀ ι A A') (hB : CorrespondingSubmodules ρ ρ' b₀ ι B B') : ρ'.M.rel A' B' = c * ρ.M.rel A B :=
  NormRealization.rel_eq_mul_of_norm_eq_mul hN hA hB
end RankRealization

namespace RankRealization
variable {C R : Type} {r r' : TaggedMatrixRank C R} (ρ : RankRealization r) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem U_le_sup_low_of_col_relation {u u₀ : C} (h : r.ColumnDominatedBy u u₀) (c : ℝ) (b : κ → Tag R) :
    ρ.U ⟨u, c⟩ ≤ ρ.U ⟨u₀, c⟩ ⊔ ρ.low b := NormRealization.U_le_sup_low_of_col_relation ρ h c b
theorem K_inf_high_le_of_row_relation {τ t₀ : R} (h : r.RowDominatedBy τ t₀) (c : ℝ) (a : ι → Tag C) :
    ρ.K ⟨t₀, c⟩ ⊓ ρ.high a ≤ ρ.K ⟨τ, c⟩ := NormRealization.K_inf_high_le_of_row_relation ρ h c a
theorem isGLB_ray_cut (k₀ : Tag R) (γ : ℝ → C) (c b : ℝ) :
    IsGLB {A | ∃ y ≥ (0 : ℝ), A = ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀} (ρ.cut2 k₀ γ c b) := NormRealization.isGLB_ray_cut ρ k₀ γ c b
theorem exists_finite_inf_approx_ray_cut (k₀ : Tag R) (γ : ℝ → C) (c b : ℝ) {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ Y : Finset ℝ, (∀ y ∈ Y, 0 ≤ y) ∧
    ρ.M.rel (Y.inf fun y => ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀) (ρ.cut2 k₀ γ c b) ≤ ε := NormRealization.exists_finite_inf_approx_ray_cut ρ k₀ γ c b hε
theorem ray_cut_mono_height_antitone_slope (k₀ : Tag R) (γ : ℝ → C) {c c' b b' : ℝ} (hc : c ≤ c') (hb : b' ≤ b) :
    ρ.cut2 k₀ γ c b ≤ ρ.cut2 k₀ γ c' b' := NormRealization.ray_cut_mono_height_antitone_slope ρ k₀ γ hc hb
theorem isGLB_ray_cut_of_smaller_slopes (h : r.IsTagHomogeneous) (k₀ : Tag R) (γ : ℝ → C) (c b : ℝ) :
    IsGLB {A | ∃ b' < b, A = ρ.cut2 k₀ γ c b'} (ρ.cut2 k₀ γ c b) := NormRealization.isGLB_ray_cut_of_smaller_slopes ρ k₀ γ c b h
theorem ray_cuts_correspond (ρ' : RankRealization r') (k₀ : Tag R) (γ : ℝ → C) (c b : ℝ) :
    CorrespondingSubmodules ρ ρ' (fun _ : Unit => k₀) Unit (ρ.cut2 k₀ γ c b) (ρ'.cut2 k₀ γ c b) := NormRealization.ray_cuts_correspond ρ k₀ γ c b ρ'
end RankRealization
end AuxiliaryTheory.PlanarValuation
