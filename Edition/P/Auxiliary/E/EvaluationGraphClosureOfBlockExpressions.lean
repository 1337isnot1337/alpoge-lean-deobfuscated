/- Reading edition
Defines the closure of paired evaluations of block expressions at two generator
assignments, shows stability under sums, maps, meets and joins, and proves
relation-preserving assignments give an isometric order-preserving correspondence.
-/

module
public import P.Auxiliary.B.BlockExpressionPowers
public import P.Auxiliary.S.SymmetrizedRelationEMetricCompleteness

@[expose] public section

open Filter Topology
open scoped ENNReal AuxiliaryTheory.FiniteCoordinates
noncomputable section
namespace AuxiliaryTheory
universe u
open SubmoduleModel SubmoduleModel.Sub

namespace BlockExpr
variable {R : Type} [CommRing R] {A : Type} {M : StrictMeasuredSystem.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

def evalGraphClosure (U V : A → M.toSubmoduleModel.Sub Unit) (ι : Type) [Fintype ι] : Set (M.toSubmoduleModel.Sub ι × M.toSubmoduleModel.Sub ι) :=
  closure (Set.range fun e : BlockExpr R A ι => (e.eval U, e.eval V))

def valClosure (U : A → M.toSubmoduleModel.Sub Unit) (ι : Type) [Fintype ι] : Set (M.toSubmoduleModel.Sub ι) := {S | (S, S) ∈ evalGraphClosure U U ι}

def PreservesEvalRelations (U V : A → M.toSubmoduleModel.Sub Unit) : Prop :=
  ∀ (ι : Type) [Fintype ι] (e e' : BlockExpr R A ι), M.rel (e.eval V) (e'.eval V) = M.rel (e.eval U) (e'.eval U)

variable {U V : A → M.toSubmoduleModel.Sub Unit} {S S' T T' : M.toSubmoduleModel.Sub ι} {B B' : M.toSubmoduleModel.Sub κ}

theorem eval_pair_mem_graphClosure (e : BlockExpr R A ι) : (e.eval U, e.eval V) ∈ evalGraphClosure U V ι :=
  subset_closure ⟨e, rfl⟩

theorem pow_pair_mem_graphClosure (a : A) : ((U a).pow ι, (V a).pow ι) ∈ evalGraphClosure U V ι := by
  obtain ⟨e, he⟩ := exists_eval_eq_pow.{u} (R := R) a ι
  simpa only [he] using eval_pair_mem_graphClosure (U := U) (V := V) e

theorem mem_graphClosure_iff_tendsto : (S, S') ∈ evalGraphClosure U V ι ↔ ∃ e : ℕ → BlockExpr R A ι,
    Tendsto (fun n => (e n).eval U) atTop (𝓝 S) ∧ Tendsto (fun n => (e n).eval V) atTop (𝓝 S') := by
  rw [evalGraphClosure, mem_closure_iff_seq_limit]
  constructor
  · rintro ⟨x, hx, hlim⟩
    choose e he using hx
    have hx' : x = fun n => ((e n).eval U, (e n).eval V) := funext fun n => (he n).symm
    subst hx'
    exact ⟨e, (continuous_fst.tendsto _).comp hlim, (continuous_snd.tendsto _).comp hlim⟩
  · rintro ⟨e, h1, h2⟩
    exact ⟨fun n => ((e n).eval U, (e n).eval V), fun n => ⟨e n, rfl⟩, h1.prodMk_nhds h2⟩

theorem blockSum_mem_graphClosure (h : (S, S') ∈ evalGraphClosure U V ι) (h' : (B, B') ∈ evalGraphClosure U V κ) :
    (S.blockSum B, S'.blockSum B') ∈ evalGraphClosure U V (ι ⊕ κ) := by
  obtain ⟨e, h1, h2⟩ := mem_graphClosure_iff_tendsto.1 h
  obtain ⟨e', hDistConeLe, h2'⟩ := mem_graphClosure_iff_tendsto.1 h'
  exact mem_graphClosure_iff_tendsto.2 ⟨fun n => .blockSum (e n) (e' n), FiniteCoordinates.tendsto_block_sum h1 hDistConeLe,
      FiniteCoordinates.tendsto_block_sum h2 h2'⟩

theorem map_mem_graphClosure {t : Matrix κ ι R} (ht : IsRightInvertible t) (h : (S, S') ∈ evalGraphClosure U V ι) :
    (S.map t, S'.map t) ∈ evalGraphClosure U V κ := by
  obtain ⟨e, h1, h2⟩ := mem_graphClosure_iff_tendsto.1 h
  exact mem_graphClosure_iff_tendsto.2 ⟨fun n => .map t ht (e n), FiniteCoordinates.tendsto_map2 t h1,
      FiniteCoordinates.tendsto_map2 t h2⟩

theorem inf_comap_mem_graphClosure (t : Matrix κ ι R) (h : (S, S') ∈ evalGraphClosure U V ι) (h' : (B, B') ∈ evalGraphClosure U V κ) :
    (S ⊓ B.comap2 t, S' ⊓ B'.comap2 t) ∈ evalGraphClosure U V ι := by
  obtain ⟨e, h1, h2⟩ := mem_graphClosure_iff_tendsto.1 h
  obtain ⟨e', hDistConeLe, h2'⟩ := mem_graphClosure_iff_tendsto.1 h'
  exact mem_graphClosure_iff_tendsto.2 ⟨fun n => .infComap t (e n) (e' n),
      FiniteCoordinates.tendsto_val_inf_apply h1 (FiniteCoordinates.tendsto_comap2 t hDistConeLe),
    FiniteCoordinates.tendsto_val_inf_apply h2 (FiniteCoordinates.tendsto_comap2 t h2')⟩

theorem map_sup_mem_graphClosure (t : Matrix κ ι R) (h : (S, S') ∈ evalGraphClosure U V ι) (h' : (B, B') ∈ evalGraphClosure U V κ) :
    (S.map t ⊔ B, S'.map t ⊔ B') ∈ evalGraphClosure U V κ := by
  classical
  simpa only [Sub.map_blockSum_fromCols, Sub.map_one2] using
    map_mem_graphClosure (isRightInvertible_fromCols_one t) (blockSum_mem_graphClosure h h')

theorem comap_mem_graphClosure_of_leftInverse [DecidableEq κ] {t : Matrix κ ι R} {s : Matrix ι κ R} (htSpec : t * s = 1)
    (h : (S, S') ∈ evalGraphClosure U V ι) : (S.comap2 s, S'.comap2 s) ∈ evalGraphClosure U V κ := by
  have ht : IsRightInvertible t := isRightInvertible_iff_exists_mul.2 ⟨s, htSpec⟩
  have hle : ∀ X : M.toSubmoduleModel.Sub ι, X.map t ⊓ X.comap2 s = X.comap2 s := fun X =>
    inf_eq_right.2 fun y hy => ⟨_, hy, by rw [arithmeticAction_comp_apply, htSpec, arithmeticAction_one_apply]⟩
  simpa only [hle] using inf_comap_mem_graphClosure s (map_mem_graphClosure ht h) h

theorem sup_mem_graphClosure (h : (S, S') ∈ evalGraphClosure U V ι) (h' : (T, T') ∈ evalGraphClosure U V ι) :
    (S ⊔ T, S' ⊔ T') ∈ evalGraphClosure U V ι := by
  classical
  simpa only [Sub.map_one2] using map_sup_mem_graphClosure (1 : Matrix ι ι R) h h'

theorem inf_mem_graphClosure (h : (S, S') ∈ evalGraphClosure U V ι) (h' : (T, T') ∈ evalGraphClosure U V ι) :
    (S ⊓ T, S' ⊓ T') ∈ evalGraphClosure U V ι := by
  classical
  simpa only [Sub.comap_one] using inf_comap_mem_graphClosure (1 : Matrix ι ι R) h h'

theorem le_of_mem_graphClosure (hUV : ∀ a, U a ≤ V a) (h : (S, S') ∈ evalGraphClosure U V ι) : S ≤ S' :=
  closure_minimal (Set.range_subset_iff.2 fun e => eval_mono2 hUV e) FiniteCoordinates.isClosed_le2 h

theorem mem_generated_iff_tendsto : S ∈ valClosure U ι ↔ ∃ e : ℕ → BlockExpr R A ι, Tendsto (fun n => (e n).eval U) atTop (𝓝 S) := by
  show (S, S) ∈ evalGraphClosure U U ι ↔ _
  exact mem_graphClosure_iff_tendsto.trans (exists_congr fun _ => and_self_iff)

theorem isClosed_generated : IsClosed (valClosure U ι) :=
  isClosed_closure.preimage (continuous_id.prodMk continuous_id)

theorem snd_mem_generated_of_comp {f : A → A} (h : (S, S') ∈ evalGraphClosure V (U ∘ f) ι) : S' ∈ valClosure U ι := by
  obtain ⟨e, -, h2⟩ := mem_graphClosure_iff_tendsto.1 h
  exact mem_generated_iff_tendsto.2 ⟨fun n => (e n).mapGenerators f, by simpa only [eval_mapGenerators] using h2⟩

theorem exists_eval_edist_lt (h : S ∈ valClosure U ι) {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ e : BlockExpr R A ι, edist S (e.eval U) < ε := by
  obtain ⟨e, he⟩ := mem_generated_iff_tendsto.1 h
  obtain ⟨n, hn⟩ := (EMetric.tendsto_nhds.1 he ε hε).exists
  exact ⟨e n, by rw [edist_comm]; exact hn⟩

namespace PreservesEvalRelations

theorem rel_eq_scaled_rel (hI : PreservesEvalRelations U V) (h : (S, S') ∈ evalGraphClosure U V ι) (h' : (T, T') ∈ evalGraphClosure U V ι) :
    M.rel S' T' = M.rel S T := by
  obtain ⟨e, h1, h2⟩ := mem_graphClosure_iff_tendsto.1 h
  obtain ⟨e', hDistConeLe, h2'⟩ := mem_graphClosure_iff_tendsto.1 h'
  refine tendsto_nhds_unique (FiniteCoordinates.tendsto_rel h2 h2') ?_
  simpa only [hI ι] using FiniteCoordinates.tendsto_rel h1 hDistConeLe

theorem edist_eq_of_mem_graphClosure (hI : PreservesEvalRelations U V) (h : (S, S') ∈ evalGraphClosure U V ι) (h' : (T, T') ∈ evalGraphClosure U V ι) :
    edist S' T' = edist S T := by
  rw [FiniteCoordinates.edist_eq_rel_add_rel, FiniteCoordinates.edist_eq_rel_add_rel, hI.rel_eq_scaled_rel h h', hI.rel_eq_scaled_rel h' h]

theorem app_le_app_iff (hI : PreservesEvalRelations U V) (h : (S, S') ∈ evalGraphClosure U V ι) (h' : (T, T') ∈ evalGraphClosure U V ι) : S' ≤ T' ↔ S ≤ T := by
  have key : ∀ X Y : M.toSubmoduleModel.Sub ι, X ≤ Y ↔ M.rel X Y = 0 := fun _ _ => ⟨M.rel_eq_zero_of_le, M.strict⟩
  rw [key, key, hI.rel_eq_scaled_rel h h']

theorem unique2 (hI : PreservesEvalRelations U V) (h : (S, S') ∈ evalGraphClosure U V ι) (h' : (S, T') ∈ evalGraphClosure U V ι) : S' = T' :=
  edist_eq_zero.1 (by rw [hI.edist_eq_of_mem_graphClosure h h', edist_self])

theorem exists_snd_of_mem_generated (hI : PreservesEvalRelations U V) (h : S ∈ valClosure U ι) : ∃ S', (S, S') ∈ evalGraphClosure U V ι := by
  obtain ⟨e, he⟩ := mem_generated_iff_tendsto.1 h
  have hc : CauchySeq fun n => (e n).eval V := by
    refine EMetric.cauchySeq_iff.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := EMetric.cauchySeq_iff.1 he.cauchySeq ε hε
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [hI.edist_eq_of_mem_graphClosure (eval_pair_mem_graphClosure (e m)) (eval_pair_mem_graphClosure (e n))]
    exact hN m hm n hn
  obtain ⟨S', hS'⟩ := cauchySeq_tendsto_of_complete hc
  exact ⟨S', mem_graphClosure_iff_tendsto.2 ⟨e, he, hS'⟩⟩

theorem graphClosure_comp_reindex (hI : PreservesEvalRelations U V) {f : A → A} {S'' : M.toSubmoduleModel.Sub ι} (h : (S, S') ∈ evalGraphClosure U (U ∘ f) ι)
    (h' : (S', S'') ∈ evalGraphClosure U V ι) : (S, S'') ∈ evalGraphClosure U (V ∘ f) ι := by
  obtain ⟨e, h1, h2⟩ := mem_graphClosure_iff_tendsto.1 h
  refine mem_graphClosure_iff_tendsto.2 ⟨e, h1, ?_⟩
  rw [tendsto_iff_edist_tendsto_0] at h2 ⊢
  have key : ∀ n, edist ((e n).eval (V ∘ f)) S'' = edist ((e n).eval (U ∘ f)) S' := fun n => by
    simpa only [eval_mapGenerators] using hI.edist_eq_of_mem_graphClosure (eval_pair_mem_graphClosure ((e n).mapGenerators f)) h'
  simpa only [key] using h2
end PreservesEvalRelations
end BlockExpr

end AuxiliaryTheory
