/- Reading edition
Realizes any LevelMatrixRank r in a FiniteRankModel via a presentation-independent
rank-difference dimension obeying rank-nullity and a monotone family U.
-/

module

public import P.Auxiliary.D.DimensionTheoryOnSubobjectLattices
public import P.Auxiliary.L.LevelIndexedMatrixRankAxioms
public import P.Auxiliary.M.MatrixPresentationsOfSubmodules
public import P.Auxiliary.R.RankNullityAndRelativeDimension

@[expose] public section

open Matrix
open scoped ENNReal
noncomputable section
namespace AuxiliaryTheory.RankRealization2

variable {R T : Type} [CommRing R] [Preorder T] [OrderTop T] (r : LevelMatrixRank R T) {ι κ : Type} [Fintype ι] [Fintype κ]

def MatrixPresentation.rankDiff (w : MatrixPresentation R T ι) : ℝ := r.N w.a (fromRows w.k w.p) - r.N w.a w.k

theorem MatrixPresentation.rank_difference_mono {w w' : MatrixPresentation R T ι} (h : w.val (universalSubmodule R) ≤ w'.val (universalSubmodule R)) : w.rankDiff r ≤ w'.rankDiff r := by
  obtain ⟨y, hy⟩ := exists_universal_filtered_matrix_solution w.a w.k
  obtain ⟨z, hz, hk, hp⟩ := mem_presented_submodule_iff.1 (h (mem_presented_submodule_iff.2 ⟨y, hy.mem, hy.ker, rfl⟩))
  obtain ⟨θ, hθ, lift⟩ := hy.lift w'.a z hz
  obtain ⟨l, hl⟩ := lift w'.k 0 (hk.trans (matrixAction_zero_apply y).symm)
  obtain ⟨l', hl'⟩ := lift w'.p w.p hp
  exact r.stacked_rank_diff_le hθ (hl.trans (zero_add _)) hl'

variable (R T) in
@[reducible] def rankStructure : SubmoduleModel.{0} R :=
  SubmoduleModel.ofAxioms (FilteredQuotientProduct R T) (fun ι => Set.range (MatrixPresentation.val (universalSubmodule R) : MatrixPresentation R T ι → _)) (presentations_form_submodule_system universal_submodule_top)

def rankDiff (A : (rankStructure R T).Sub ι) : ℝ := A.2.choose.rankDiff r

theorem dimension_eq_rank_difference (A : (rankStructure R T).Sub ι) (w : MatrixPresentation R T ι) (h : w.val (universalSubmodule R) = A.1) : rankDiff r A = w.rankDiff r :=
  le_antisymm (MatrixPresentation.rank_difference_mono r (A.2.choose_spec.trans h.symm).le) (MatrixPresentation.rank_difference_mono r (A.2.choose_spec.trans h.symm).ge)

theorem dimension_satisfies_rank_nullity : IsRankFunction (M := rankStructure R T) (rankDiff r) where
  mono {_ _ A B} h := MatrixPresentation.rank_difference_mono r (A.2.choose_spec.le.trans (le_trans h B.2.choose_spec.ge))
  rank_nullity t A := by
    obtain ⟨w, hw⟩ := A.2
    have hFromRowsMeetEq : MatrixPresentation.val (universalSubmodule R) ⟨w.a, fromRows w.k (t * w.p), w.p⟩ = (A ⊓ SubmoduleModel.Sub.comap2 t ⊥).1 := by
      rw [SubmoduleModel.Sub.val_inf, SubmoduleModel.Sub.val_comap, SubmoduleModel.Sub.val_bot2, ← hw]
      exact (presented_inf_comap_bot w.a w.k w.p t).symm
    have hMapValEq : MatrixPresentation.val (universalSubmodule R) ⟨w.a, w.k, t * w.p⟩ = (A.map t).1 := by
      rw [SubmoduleModel.Sub.val_map, ← hw]
      exact (map_presented_submodule w.a w.k w.p t).symm
    rw [dimension_eq_rank_difference r A w hw, dimension_eq_rank_difference r _ _ hFromRowsMeetEq, dimension_eq_rank_difference r _ _ hMapValEq]
    simp only [MatrixPresentation.rankDiff, r.rank_from_rows_insert_multiple]
    ring

variable (R) in
def levelSubmodule (t : T) : (rankStructure R T).Sub Unit :=
  ⟨_, ⟨fun _ : Unit => t, (0 : Matrix Empty Unit R), (1 : Matrix Unit Unit R)⟩, rfl⟩

theorem mem_level_submodule_iff {t : T} {x : Unit → FilteredQuotientProduct R T} : x ∈ (levelSubmodule R t).1 ↔ x () ∈ universalSubmodule R t := by
  refine mem_presented_submodule_iff.trans ⟨?_, fun h => ⟨x, fun _ => h, matrixAction_zero_apply _, matrixAction_one_apply _⟩⟩
  rintro ⟨y, hy, -, rfl⟩
  rw [matrixAction_one_apply]
  exact hy ()

theorem level_submodule_monotone : Monotone (levelSubmodule R : T → _) := fun _ _ h _ hx => mem_level_submodule_iff.2 (universal_submodule_monotone h (mem_level_submodule_iff.1 hx))

theorem level_submodule_top : levelSubmodule R (⊤ : T) = ⊤ := top_unique fun _ _ => mem_level_submodule_iff.2 (universal_submodule_top (R := R) (T := T) ▸ trivial)

theorem dimension_sup_map_vector_eq_rank (a : ι → T) (t : Matrix κ ι R) :
    rankDiff r (Finset.univ.sup fun i => SubmoduleModel.Sub.mapVector (fun k => t k i) (levelSubmodule R (a i))) = r.N a t := by
  rw [dimension_eq_rank_difference r _ ⟨a, (0 : Matrix Empty ι R), t⟩]
  · simp only [MatrixPresentation.rankDiff, r.rank_from_rows_zero, r.zero, sub_zero]
  · rw [SubmoduleModel.Sub.val_finset_sup, Finset.sup_univ_eq_iSup]
    refine (presented_empty_rows_eq_iSup a t).trans (iSup_congr fun i => Submodule.ext fun x => ?_)
    simp only [SubmoduleModel.Sub.mem_vectorImage, mem_level_submodule_iff, Submodule.mem_map, eq_comm (a := x)]
    rfl

theorem size_iSup_eq_rel_sup {M : FiniteRankModel.{0} R} (A : ι → M.Sub κ) :
    FiniteRankModel.relativeDimension (⨆ i, A i) = (M.rel (Finset.univ.sup A) ⊥).toReal := by
  rw [← Finset.sup_univ_eq_iSup]
  rfl

theorem LevelMatrixRank.exists_finiteRank_realization : ∃ (M : FiniteRankModel.{0} R) (U : T → M.Sub Unit), Monotone U ∧ U ⊤ = ⊤ ∧
    ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (a : ι → T) (t : Matrix κ ι R),
      FiniteRankModel.relativeDimension (M := M) (⨆ i, SubmoduleModel.Sub.mapVector (fun k => t k i) (U (a i))) = r.N a t := by
  have h := dimension_satisfies_rank_nullity r
  obtain ⟨N, φ, hφ⟩ := (MeasuredSystem.ofIsMeasuredSystem (rankStructure R T) _ h.isMeasuredSystem_relDiff).exists_strict_preserving_rel
  have hlen : ∀ (ι : Type) [Fintype ι] (A : (rankStructure R T).Sub ι), N.rel (φ.app ι A) ⊥ = ENNReal.ofReal (rankDiff r A) := by
    intro ι _ A
    rw [← φ.app_bot, hφ]
    simp only [inf_bot_eq, h.eval_bot, sub_zero]
  have hfin : N.rel (⊤ : N.toSubmoduleModel.Sub Unit) ⊥ ≠ ∞ := by
    rw [← φ.app_top, hlen]
    exact ENNReal.ofReal_ne_top
  refine ⟨⟨N, hfin⟩, fun t => φ.app Unit (levelSubmodule R t), fun _ _ e => φ.mono (level_submodule_monotone e), ?_, fun a t => ?_⟩
  · simp only [level_submodule_top, φ.app_top]
  · rw [size_iSup_eq_rel_sup, ← dimension_sup_map_vector_eq_rank, ← ENNReal.toReal_ofReal (r := rankDiff r _) (h.eval_bot.ge.trans (h.mono bot_le)), ← hlen,
      φ.app_finset_sup]
    simp only [φ.app_vectorImage]

end AuxiliaryTheory.RankRealization2
