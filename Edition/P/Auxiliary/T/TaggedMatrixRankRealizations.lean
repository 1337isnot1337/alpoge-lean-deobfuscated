/- Reading edition
Establishes reindexing invariance, ultralimit existence and reflection of tagged matrix
ranks, builds interval dimension models, and studies realized relations and the infimum
defining cut-out elements.
-/

module

public import P.Auxiliary.O.OrderedMatrixRankRealizations
import P.Auxiliary.M.MatrixRankNormLimits
import P.Auxiliary.I.IntervalSystemLiftLattice
import P.Auxiliary.C.CorrespondingRelHeightScaling
import P.Auxiliary.C.CutOutWeightInfimum

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace AuxiliaryTheory.PlanarValuation

namespace OrderedMatrixRank
variable {C R : Type} [Preorder C] [Preorder R] (r : OrderedMatrixRank C R)
  {ι ι' κ κ' : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']

theorem reindex3 (b : κ → R) (a : ι → C) (m : Matrix κ ι ℚ) (e : ι' ≃ ι) (f : κ' ≃ κ) :
    r.N (b ∘ f) (a ∘ e) (m.submatrix f e) = r.N b a m :=
  NormRealization.reindex3 r b a m e f
theorem rank_le_sum_one (b : κ → R) (a : ι → C) (m : Matrix κ ι ℚ) :
    (r.N b a m : ℝ) ≤ ∑ k, ∑ i, r.one2 (b k) (a i) :=
  NormRealization.rank_le_sum_one r b a m
theorem exists_ultralimit {S : Type} (𝒰 : Ultrafilter S) (r : S → OrderedMatrixRank C R)
    (h : ∀ b a, ∃ B : ℝ, ∀ᶠ σ in (𝒰 : Filter S), (r σ).one2 b a ≤ B) :
    ∃ r' : OrderedMatrixRank C R, ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → R) (a : ι → C)
      (m : Matrix κ ι ℚ), Tendsto (fun σ => (r σ).N b a m) 𝒰 (𝓝 (r'.N b a m)) :=
  NormRealization.exists_ultralimit 𝒰 r h
end OrderedMatrixRank

theorem OrderedMatrixRank.IsEigen.reflect2 {C R : Type} {r : TaggedMatrixRank C R} (h : r.IsEigen) : r.reflect2.IsEigen := by
  have n {D E : Type} (c : ℝ) (f : D → Tag E) :
      Tag.neg2 ∘ (Tag.up c ∘ f) = Tag.up (-c) ∘ (Tag.neg2 ∘ f) :=
    funext fun i => Tag.ext rfl (show -((f i).h + c) = -(f i).h + -c by ring)
  constructor <;> intros <;> simp only [OrderedMatrixRank.dual_rank_apply, n]
  · rw [h.row, neg_neg]
  · rw [h.col]

section len
variable (M : StrictMeasuredSystem.{0} ℚ) {ι : Type} [Fintype ι]

structure IntervalDimensionModel (A B : M.toSubmoduleModel.Sub Unit) where
  N : FiniteRankModel.{0} ℚ
  read : ∀ (ι : Type) [Fintype ι], M.toSubmoduleModel.Sub ι →o N.Sub ι
  surj : ∀ (ι : Type) [Fintype ι] (S : N.Sub ι), ∃ S', B.pow ι ≤ S' ∧ S' ≤ A.pow ι ∧ read ι S' = S
  rel_read_eq : ∀ (ι : Type) [Fintype ι] (S T : M.toSubmoduleModel.Sub ι), B.pow ι ≤ S → S ≤ A.pow ι →
    B.pow ι ≤ T → T ≤ A.pow ι → N.rel (read ι S) (read ι T) = M.rel S T
  read_upper_eq_top : ∀ (ι : Type) [Fintype ι], read ι (A.pow ι) = ⊤
  read_lower_eq_bot : ∀ (ι : Type) [Fintype ι], read ι (B.pow ι) = ⊥
  read_binary_op : ∀ (ι : Type) [Fintype ι] (S T : M.toSubmoduleModel.Sub ι), B.pow ι ≤ S → S ≤ A.pow ι →
    B.pow ι ≤ T → T ≤ A.pow ι → read ι (S ⊔ T) = read ι S ⊔ read ι T
  read_inf_eq : ∀ (ι : Type) [Fintype ι] (S T : M.toSubmoduleModel.Sub ι), B.pow ι ≤ S → S ≤ A.pow ι →
    B.pow ι ≤ T → T ≤ A.pow ι → read ι (S ⊓ T) = read ι S ⊓ read ι T
  read_map : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) (S : M.toSubmoduleModel.Sub ι),
    B.pow ι ≤ S → S ≤ A.pow ι → read κ (S.map t ⊔ B.pow κ) = (read ι S).map t
  read_comap : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) (T : M.toSubmoduleModel.Sub κ),
    B.pow κ ≤ T → T ≤ A.pow κ → read ι (A.pow ι ⊓ T.comap2 t) = (read κ T).comap2 t

open NormRealization in
theorem nonempty_interval_dimension_model (A B : M.toSubmoduleModel.Sub Unit) (h : B ≤ A) (hfin : M.rel A B ≠ ∞) :
    Nonempty (IntervalDimensionModel M A B) :=
  ⟨{ N := M.exists_lattice_matrix_factorization A B h hfin, read := joinAt h hfin
     surj := fun _ _ S => ⟨four_point_height_bound S, lower_pow_le_interval_lift S, interval_lift_le_upper_pow S, restrict_embed S⟩
     rel_read_eq := fun _ _ S T h₁ h₂ h₃ h₄ => by rw [rel_eq_rel_embed, embed_restrict_of_between h₁ h₂, embed_restrict_of_between h₃ h₄]
     read_upper_eq_top := fun _ _ => restrict_eq_of_embed_eq above_top
     read_lower_eq_bot := fun _ _ => restrict_eq_of_embed_eq above_bot
     read_binary_op := fun _ _ S T h₁ h₂ h₃ h₄ => restrict_eq_of_embed_eq <| by
       rw [above_sup, embed_restrict_of_between h₁ h₂, embed_restrict_of_between h₃ h₄]
     read_inf_eq := fun _ _ S T h₁ h₂ h₃ h₄ => restrict_eq_of_embed_eq <| by
       rw [above_inf, embed_restrict_of_between h₁ h₂, embed_restrict_of_between h₃ h₄]
     read_map := fun t S h₁ h₂ => restrict_eq_of_embed_eq <| by rw [interval_lift_map, embed_restrict_of_between h₁ h₂]
     read_comap := fun t T h₁ h₂ => restrict_eq_of_embed_eq <| by rw [interval_lift_comap, embed_restrict_of_between h₁ h₂, inf_comm] }⟩
end len

namespace RankRealization
variable {C R : Type} [Preorder C] [Preorder R] {r r' : OrderedMatrixRank C R} (ρ : RankRealization r)
  {ι κ μ ν integerShift : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν] [Fintype integerShift]

theorem rel_high_low_eq_ofReal (a : ι → C) (b : κ → R) :
    ρ.M.rel (ρ.high a) (ρ.low b) = ENNReal.ofReal (r.onesRank b a) := by
  rw [NormRealization.rel_high_low_eq_ofReal, OrderedMatrixRank.onesRank, ENNReal.ofReal_coe_nnreal]
theorem rel_U_K_eq_one (a : C) (b : R) : ρ.M.rel (ρ.U a) (ρ.K b) = ENNReal.ofReal (r.one2 b a) := by
  rw [NormRealization.rel_U_K_eq_one, OrderedMatrixRank.one2, ENNReal.ofReal_coe_nnreal]
theorem CorrespondingSubmodules.rel_eq_of_mem_graphClosure {ρ : RankRealization r} {ρ' : RankRealization r'} {b₀ : integerShift → R} {c : ℝ≥0}
    (hN : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → R) (a : ι → C) (m : Matrix κ ι ℚ),
      r'.N b a m = c * r.N b a m) {A B : ρ.Sub ι} {A' B' : ρ'.Sub ι}
    (hA : CorrespondingSubmodules ρ ρ' b₀ ι A A') (hB : CorrespondingSubmodules ρ ρ' b₀ ι B B') : ρ'.M.rel A' B' = c * ρ.M.rel A B :=
  NormRealization.rel_eq_mul_of_norm_eq_mul hN hA hB
end RankRealization

namespace RankRealization
variable {C R : Type} {r r' : TaggedMatrixRank C R} (ρ : RankRealization r) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem U_le_sup_low_of_col_relation {u u₀ : C} (h : r.ColumnDominatedBy u u₀) (c : ℝ) (b : κ → Tag R) :
    ρ.U ⟨u, c⟩ ≤ ρ.U ⟨u₀, c⟩ ⊔ ρ.low b :=
  NormRealization.U_le_sup_low_of_col_relation ρ h c b
theorem K_inf_high_le_of_row_relation {τ t₀ : R} (h : r.RowDominatedBy τ t₀) (c : ℝ) (a : ι → Tag C) :
    ρ.K ⟨t₀, c⟩ ⊓ ρ.high a ≤ ρ.K ⟨τ, c⟩ :=
  NormRealization.K_inf_high_le_of_row_relation ρ h c a
theorem isGLB_ray_cut (k₀ : Tag R) (γ : ℝ → C) (c b : ℝ) :
    IsGLB {A | ∃ y ≥ (0 : ℝ), A = ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀} (ρ.cut2 k₀ γ c b) :=
  NormRealization.isGLB_ray_cut ρ k₀ γ c b
theorem exists_finite_inf_approx_ray_cut (k₀ : Tag R) (γ : ℝ → C) (c b : ℝ) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ Y : Finset ℝ, (∀ y ∈ Y, 0 ≤ y) ∧
      ρ.M.rel (Y.inf fun y => ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀) (ρ.cut2 k₀ γ c b) ≤ ε :=
  NormRealization.exists_finite_inf_approx_ray_cut ρ k₀ γ c b hε
theorem ray_cut_mono_height_antitone_slope (k₀ : Tag R) (γ : ℝ → C) {c c' b b' : ℝ} (hc : c ≤ c') (hb : b' ≤ b) :
    ρ.cut2 k₀ γ c b ≤ ρ.cut2 k₀ γ c' b' :=
  NormRealization.ray_cut_mono_height_antitone_slope ρ k₀ γ hc hb
theorem isGLB_ray_cut_of_smaller_slopes (h : r.IsEigen) (k₀ : Tag R) (γ : ℝ → C) (c b : ℝ) :
    IsGLB {A | ∃ b' < b, A = ρ.cut2 k₀ γ c b'} (ρ.cut2 k₀ γ c b) :=
  NormRealization.isGLB_ray_cut_of_smaller_slopes ρ k₀ γ c b h
theorem ray_cuts_correspond (ρ' : RankRealization r') (k₀ : Tag R) (γ : ℝ → C) (c b : ℝ) :
    CorrespondingSubmodules ρ ρ' (fun _ : Unit => k₀) Unit (ρ.cut2 k₀ γ c b) (ρ'.cut2 k₀ γ c b) :=
  NormRealization.ray_cuts_correspond ρ k₀ γ c b ρ'
end RankRealization
end AuxiliaryTheory.PlanarValuation
