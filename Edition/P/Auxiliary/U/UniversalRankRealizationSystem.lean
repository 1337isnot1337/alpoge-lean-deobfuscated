/- Reading edition
Builds a submodule system from universal level submodules with a residue-count rank
function, proves monotonicity and level representatives, and realizes prescribed rank data
in a dimension theory.
-/

module

public import P.Auxiliary.D.DimensionTheoryOfMeasuredSystems
public import P.Auxiliary.L.LevelMatrixRankAxioms
public import P.Auxiliary.P.PresentedSubmodules
public import P.Auxiliary.A.AdmissibleRankFunctions

@[expose] public section

open Matrix
open scoped ENNReal
noncomputable section
namespace AuxiliaryTheory.RankRealization2

variable {R T : Type} [CommRing R] [Preorder T] [OrderTop T] (r : LevelMatrixRank R T) {ι κ : Type}
  [Fintype ι] [Fintype κ]

def RankPresentation.residueCount (w : RankPresentation R T ι) : ℝ := r.N w.a (fromRows w.k w.p) - r.N w.a w.k

theorem RankPresentation.rank_difference_mono {w w' : RankPresentation R T ι} (h : w.val (universalSubmodule R) ≤ w'.val (universalSubmodule R)) :
    w.residueCount r ≤ w'.residueCount r := by
  obtain ⟨y, hy⟩ := exists_limit_of_approx (R := R) w.a w.k
  have hmem : act2 (GeneralPosition2 R T) w.p y ∈ w'.val (universalSubmodule R) :=
    h (mem_presented_submodule_iff.2 ⟨y, hy.mem, hy.ker, rfl⟩)
  obtain ⟨z, hz, hZProperty, hpz⟩ := mem_presented_submodule_iff.1 hmem
  obtain ⟨θ, hθ, hlift⟩ := hy.lift w'.a z hz
  obtain ⟨l, hl⟩ := hlift w'.k 0 (by rw [hZProperty, arithmeticAction_zero_apply])
  obtain ⟨l', hl'⟩ := hlift w'.p w.p hpz
  exact r.stacked_rank_le_of_commuting_square hθ (l := l) (l' := l') (by rw [hl, zero_add]) hl'

variable (R T) in
@[reducible] def rankStructure : SubmoduleModel.{0} R :=
  SubmoduleModel.of_dist_le2 (GeneralPosition2 R T) (fun ι => Set.range (RankPresentation.val (universalSubmodule R) : RankPresentation R T ι → _)) (submodule_system_of_range_of_eq_top universal_submodule_top)

def residueCount (A : (rankStructure R T).Sub ι) : ℝ := A.2.choose.residueCount r

theorem dimension_eq_rank_difference (A : (rankStructure R T).Sub ι) (w : RankPresentation R T ι) (h : w.val (universalSubmodule R) = A.1) :
    residueCount r A = w.residueCount r :=
  le_antisymm (RankPresentation.rank_difference_mono r (A.2.choose_spec.trans h.symm).le)
    (RankPresentation.rank_difference_mono r (h.trans A.2.choose_spec.symm).le)

theorem dimension_satisfies_rank_nullity : IsAdmissibleZeta (M := rankStructure R T) (residueCount r) where
  mono {ι} _ A B hAB := RankPresentation.rank_difference_mono r (by rwa [A.2.choose_spec, B.2.choose_spec])
  rankAdd {ι κ} _ _ t A := by
    obtain ⟨w, hw⟩ := A.2
    rw [dimension_eq_rank_difference r A w hw, dimension_eq_rank_difference r (A.map t) ⟨w.a, w.k, t * w.p⟩ (by
        rw [SubmoduleModel.Sub.val_map, ← hw]; exact (map_presented_submodule _ _ _ _).symm),
      dimension_eq_rank_difference r _ ⟨w.a, fromRows w.k (t * w.p), w.p⟩ (by
        rw [SubmoduleModel.Sub.val_inf, SubmoduleModel.Sub.val_comap, SubmoduleModel.Sub.val_bot2, ← hw]
        exact (presented_inf_comap_bot _ _ _ _).symm)]
    simp only [RankPresentation.residueCount, r.rank_from_rows_insert_multiple]
    ring

variable (R) in
def laurentRepresentative (t : T) : (rankStructure R T).Sub Unit :=
  ⟨_, ⟨fun _ : Unit => t, (0 : Matrix Empty Unit R), (1 : Matrix Unit Unit R)⟩, rfl⟩

theorem mem_level_submodule_iff {t : T} {x : Unit → GeneralPosition2 R T} : x ∈ (laurentRepresentative R t).1 ↔ x () ∈ universalSubmodule R t := by
  change x ∈ presentedSubmodule _ _ _ _ ↔ _
  simpa [mem_presented_submodule_iff] using ⟨fun h => h (), fun h _ => h⟩

theorem level_submodule_monotone : Monotone (laurentRepresentative R : T → _) := fun _ _ h =>
  SubmoduleModel.Sub.le_iff_pointwise.2 fun _ hx => mem_level_submodule_iff.2 (universal_submodule_monotone h (mem_level_submodule_iff.1 hx))

theorem level_submodule_top : laurentRepresentative R (⊤ : T) = ⊤ :=
  SubmoduleModel.Sub.ext fun x => by simp [mem_level_submodule_iff, universal_submodule_top]

theorem dimension_sup_map_vector_eq_rank (a : ι → T) (t : Matrix κ ι R) :
    residueCount r (Finset.univ.sup fun i => SubmoduleModel.Sub.mapVector (fun k => t k i) (laurentRepresentative R (a i))) = r.N a t := by
  rw [dimension_eq_rank_difference r _ ⟨a, (0 : Matrix Empty ι R), t⟩ ?_]
  · simp only [RankPresentation.residueCount, r.rank_from_rows_zero, r.zero, sub_zero]
  · change presentedSubmodule _ _ _ _ = _
    rw [presented_empty_rows_eq_iSup, SubmoduleModel.Sub.val_finset_sup, Finset.sup_univ_eq_iSup]
    refine iSup_congr fun i => Submodule.ext fun y => ?_
    simp [SubmoduleModel.Sub.mapVector, mem_level_submodule_iff, funext_iff, arithmeticAction_apply]
    exact ⟨fun ⟨w, hw, e⟩ => ⟨fun _ => w, hw, e⟩, fun ⟨x, hx, e⟩ => ⟨x (), hx, e⟩⟩

theorem dim_matrix_step_constraints_eq {M : FiniteRankModel.{0} R} (A : ι → M.Sub κ) :
    FiniteRankModel.size2 (⨆ i, A i) = (M.rel (Finset.univ.sup A) ⊥).toReal := by
  rw [FiniteRankModel.size2, Finset.sup_univ_eq_iSup]

theorem LevelMatrixRank.exists_surjective_strict_of_complete : ∃ (M : FiniteRankModel.{0} R) (U : T → M.Sub Unit), Monotone U ∧ U ⊤ = ⊤ ∧
    ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (a : ι → T) (t : Matrix κ ι R),
      FiniteRankModel.size2 (M := M) (⨆ i, SubmoduleModel.Sub.mapVector (fun k => t k i) (U (a i))) = r.N a t := by
  have hx := dimension_satisfies_rank_nullity r
  obtain ⟨N, φ, hφ⟩ := MeasuredSystem.exists_strict_preserving_rel (MeasuredSystem.of_dist_le2 (rankStructure R T) _ hx.isMeasuredSystem_limLocalRel)
  have key : ∀ {ι : Type} [Fintype ι] (A : (rankStructure R T).Sub ι),
      N.rel (φ.app ι A) ⊥ = ENNReal.ofReal (residueCount r A) := fun A => by
    rw [← φ.app_bot, hφ]
    change ENNReal.ofReal (_ - residueCount r (A ⊓ ⊥)) = _
    simp [hx.map_const_bot]
  refine ⟨⟨N, ?_⟩, fun s => φ.app Unit (laurentRepresentative R s), fun _ _ h => φ.mono (level_submodule_monotone h),
    by simp only [level_submodule_top, φ.app_top], ?_⟩
  · rw [← φ.app_top, key]; exact ENNReal.ofReal_ne_top
  intro ι κ _ _ a t
  rw [dim_matrix_step_constraints_eq]
  change (N.rel _ ⊥).toReal = _
  simp only [← SubmoduleModel.Hom.app_vectorImage, ← SubmoduleModel.Hom.app_finset_sup]
  rw [key, ENNReal.toReal_ofReal (hx.map_const_bot.symm.le.trans (hx.mono bot_le)), dimension_sup_map_vector_eq_rank]

end AuxiliaryTheory.RankRealization2
