/- Reading edition
Defines the closure of paired expression evaluations and proves that preservation of their
relations extends to a unique distance-preserving correspondence on generated submodules.
-/

module

public import P.Auxiliary.B.BlockExpressionEvaluation
public import P.Auxiliary.C.CompleteExtendedMetricOnSubmodules

@[expose] public section

open Filter Topology
open scoped ENNReal AuxiliaryTheory.SubmoduleMetric
noncomputable section
namespace AuxiliaryTheory
universe u
open SubmoduleModel SubmoduleModel.Sub

namespace BlockExpr
variable {R : Type} [CommRing R] {A : Type} {M : StrictMeasuredSystem.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

def evalGraphClosure (U V : A → M.toSubmoduleModel.Sub Unit) (ι : Type) [Fintype ι] : Set (M.toSubmoduleModel.Sub ι × M.toSubmoduleModel.Sub ι) :=
  closure (Set.range fun e : BlockExpr R A ι => (e.eval U, e.eval V))

def evalClosure (U : A → M.toSubmoduleModel.Sub Unit) (ι : Type) [Fintype ι] : Set (M.toSubmoduleModel.Sub ι) := {S | (S, S) ∈ evalGraphClosure U U ι}

def PreservesEvalRelations (U V : A → M.toSubmoduleModel.Sub Unit) : Prop :=
  ∀ (ι : Type) [Fintype ι] (e e' : BlockExpr R A ι), M.rel (e.eval V) (e'.eval V) = M.rel (e.eval U) (e'.eval U)

variable {U V : A → M.toSubmoduleModel.Sub Unit} {S S' T T' : M.toSubmoduleModel.Sub ι} {B B' : M.toSubmoduleModel.Sub κ}

theorem eval_pair_mem_graphClosure (e : BlockExpr R A ι) : (e.eval U, e.eval V) ∈ evalGraphClosure U V ι := subset_closure ⟨e, rfl⟩

theorem pow_pair_mem_graphClosure (a : A) : ((U a).pow ι, (V a).pow ι) ∈ evalGraphClosure U V ι := by
  obtain ⟨e, he⟩ := exists_eval_eq_pow.{u} (R := R) a ι
  simpa only [he] using e.eval_pair_mem_graphClosure (U := U) (V := V)

theorem mem_graphClosure_iff_tendsto : (S, S') ∈ evalGraphClosure U V ι ↔ ∃ e : ℕ → BlockExpr R A ι,
    Tendsto (fun n => (e n).eval U) atTop (𝓝 S) ∧ Tendsto (fun n => (e n).eval V) atTop (𝓝 S') := by
  rw [evalGraphClosure, mem_closure_iff_seq_limit]
  constructor
  · rintro ⟨x, hx, h⟩
    choose e he using hx
    obtain rfl : x = fun n => ((e n).eval U, (e n).eval V) := funext fun n => (he n).symm
    exact ⟨e, h.fst_nhds, h.snd_nhds⟩
  · rintro ⟨e, h, h'⟩
    exact ⟨_, fun n => ⟨e n, rfl⟩, h.prodMk_nhds h'⟩

theorem blockSum_mem_graphClosure (h : (S, S') ∈ evalGraphClosure U V ι) (h' : (B, B') ∈ evalGraphClosure U V κ) :
    (S.blockSum B, S'.blockSum B') ∈ evalGraphClosure U V (ι ⊕ κ) := by
  obtain ⟨e, h₁, h₂⟩ := mem_graphClosure_iff_tendsto.1 h
  obtain ⟨e', h₁', h₂'⟩ := mem_graphClosure_iff_tendsto.1 h'
  exact mem_graphClosure_iff_tendsto.2 ⟨fun n => (e n).blockSum (e' n), SubmoduleMetric.tendsto_block_sum h₁ h₁', SubmoduleMetric.tendsto_block_sum h₂ h₂'⟩

theorem map_mem_graphClosure {t : Matrix κ ι R} (ht : IsRightInvertible t) (h : (S, S') ∈ evalGraphClosure U V ι) :
    (S.map t, S'.map t) ∈ evalGraphClosure U V κ := by
  obtain ⟨e, h₁, h₂⟩ := mem_graphClosure_iff_tendsto.1 h
  exact mem_graphClosure_iff_tendsto.2 ⟨fun n => (e n).map t ht, SubmoduleMetric.tendsto_map2 t h₁, SubmoduleMetric.tendsto_map2 t h₂⟩

theorem inf_comap_mem_graphClosure (t : Matrix κ ι R) (h : (S, S') ∈ evalGraphClosure U V ι) (h' : (B, B') ∈ evalGraphClosure U V κ) :
    (S ⊓ B.comap2 t, S' ⊓ B'.comap2 t) ∈ evalGraphClosure U V ι := by
  obtain ⟨e, h₁, h₂⟩ := mem_graphClosure_iff_tendsto.1 h
  obtain ⟨e', h₁', h₂'⟩ := mem_graphClosure_iff_tendsto.1 h'
  exact mem_graphClosure_iff_tendsto.2 ⟨fun n => .infComap t (e n) (e' n),
    SubmoduleMetric.tendsto_inf h₁ (SubmoduleMetric.tendsto_comap2 t h₁'), SubmoduleMetric.tendsto_inf h₂ (SubmoduleMetric.tendsto_comap2 t h₂')⟩

theorem map_sup_mem_graphClosure (t : Matrix κ ι R) (h : (S, S') ∈ evalGraphClosure U V ι) (h' : (B, B') ∈ evalGraphClosure U V κ) :
    (S.map t ⊔ B, S'.map t ⊔ B') ∈ evalGraphClosure U V κ := by
  classical
  simpa only [map_blockSum_fromCols, Sub.map_one2] using map_mem_graphClosure (isRightInvertible_fromCols_one t) (blockSum_mem_graphClosure h h')

theorem comap_mem_graphClosure_of_leftInverse [DecidableEq κ] {t : Matrix κ ι R} {s : Matrix ι κ R} (htSpec : t * s = 1)
    (h : (S, S') ∈ evalGraphClosure U V ι) : (S.comap2 s, S'.comap2 s) ∈ evalGraphClosure U V κ := by
  have hle : ∀ X : M.toSubmoduleModel.Sub ι, X.map t ⊓ X.comap2 s = X.comap2 s := fun X => inf_eq_right.2 <| by
    rw [← Sub.map_one2 (X.comap2 s), ← htSpec, ← Sub.map_map2]
    exact map_mono2 t (map_comap_le2 s X)
  simpa only [hle] using inf_comap_mem_graphClosure s (map_mem_graphClosure (isRightInvertible_iff_exists_mul.2 ⟨s, htSpec⟩) h) h

theorem sup_mem_graphClosure (h : (S, S') ∈ evalGraphClosure U V ι) (h' : (T, T') ∈ evalGraphClosure U V ι) :
    (S ⊔ T, S' ⊔ T') ∈ evalGraphClosure U V ι := by
  classical
  simpa only [Sub.map_one2] using map_sup_mem_graphClosure 1 h h'

theorem inf_mem_graphClosure (h : (S, S') ∈ evalGraphClosure U V ι) (h' : (T, T') ∈ evalGraphClosure U V ι) :
    (S ⊓ T, S' ⊓ T') ∈ evalGraphClosure U V ι := by
  classical
  simpa only [Sub.comap_one] using inf_comap_mem_graphClosure 1 h h'

theorem le_of_mem_graphClosure (hUV : ∀ a, U a ≤ V a) (h : (S, S') ∈ evalGraphClosure U V ι) : S ≤ S' :=
  closure_minimal (by rintro _ ⟨e, rfl⟩; exact e.eval_mono2 hUV) SubmoduleMetric.isClosed_le2 h

theorem mem_generated_iff_tendsto : S ∈ evalClosure U ι ↔ ∃ e : ℕ → BlockExpr R A ι, Tendsto (fun n => (e n).eval U) atTop (𝓝 S) := by
  simp only [evalClosure, Set.mem_ofPred_eq, mem_graphClosure_iff_tendsto, and_self]

theorem isClosed_generated : IsClosed (evalClosure U ι) := isClosed_closure.preimage (continuous_id.prodMk continuous_id)

theorem snd_mem_generated_of_comp {f : A → A} (h : (S, S') ∈ evalGraphClosure V (U ∘ f) ι) : S' ∈ evalClosure U ι :=
  let ⟨e, _, h₂⟩ := mem_graphClosure_iff_tendsto.1 h
  mem_generated_iff_tendsto.2 ⟨fun n => (e n).mapGenerators f, by simpa only [eval_mapGenerators] using h₂⟩

theorem exists_eval_edist_lt (h : S ∈ evalClosure U ι) {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ e : BlockExpr R A ι, edist S (e.eval U) < ε := by
  obtain ⟨e, he⟩ := mem_generated_iff_tendsto.1 h
  obtain ⟨n, hn⟩ := (EMetric.tendsto_nhds.1 he ε hε).exists
  exact ⟨e n, by rwa [edist_comm]⟩

namespace PreservesEvalRelations

theorem rel_eq_of_mem_graphClosure (hI : PreservesEvalRelations U V) (h : (S, S') ∈ evalGraphClosure U V ι) (h' : (T, T') ∈ evalGraphClosure U V ι) :
    M.rel S' T' = M.rel S T := by
  obtain ⟨e, h₁, h₂⟩ := mem_graphClosure_iff_tendsto.1 h
  obtain ⟨e', h₁', h₂'⟩ := mem_graphClosure_iff_tendsto.1 h'
  exact tendsto_nhds_unique (SubmoduleMetric.tendsto_rel h₂ h₂')
    ((SubmoduleMetric.tendsto_rel h₁ h₁').congr fun n => (hI ι _ _).symm)

theorem edist_eq_of_mem_graphClosure (hI : PreservesEvalRelations U V) (h : (S, S') ∈ evalGraphClosure U V ι) (h' : (T, T') ∈ evalGraphClosure U V ι) :
    edist S' T' = edist S T := by
  rw [SubmoduleMetric.edist_eq_rel_add_rel, SubmoduleMetric.edist_eq_rel_add_rel, hI.rel_eq_of_mem_graphClosure h h', hI.rel_eq_of_mem_graphClosure h' h]

theorem le_iff_of_mem_graphClosure (hI : PreservesEvalRelations U V) (h : (S, S') ∈ evalGraphClosure U V ι) (h' : (T, T') ∈ evalGraphClosure U V ι) : S' ≤ T' ↔ S ≤ T :=
  ⟨fun hle => M.strict (hI.rel_eq_of_mem_graphClosure h h' ▸ M.rel_eq_zero_of_le hle), fun hle => M.strict (hI.rel_eq_of_mem_graphClosure h h' ▸ M.rel_eq_zero_of_le hle)⟩

theorem unique2 (hI : PreservesEvalRelations U V) (h : (S, S') ∈ evalGraphClosure U V ι) (h' : (S, T') ∈ evalGraphClosure U V ι) : S' = T' :=
  le_antisymm ((hI.le_iff_of_mem_graphClosure h h').2 le_rfl) ((hI.le_iff_of_mem_graphClosure h' h).2 le_rfl)

theorem exists_snd_of_mem_generated (hI : PreservesEvalRelations U V) (h : S ∈ evalClosure U ι) : ∃ S', (S, S') ∈ evalGraphClosure U V ι := by
  obtain ⟨e, he⟩ := mem_generated_iff_tendsto.1 h
  have hc : CauchySeq fun n => (e n).eval V := by
    simpa only [EMetric.cauchySeq_iff, hI.edist_eq_of_mem_graphClosure (eval_pair_mem_graphClosure _) (eval_pair_mem_graphClosure _)] using he.cauchySeq
  obtain ⟨S', hS'⟩ := cauchySeq_tendsto_of_complete hc
  exact ⟨S', mem_graphClosure_iff_tendsto.2 ⟨e, he, hS'⟩⟩

theorem graphClosure_comp_reindex (hI : PreservesEvalRelations U V) {f : A → A} {S'' : M.toSubmoduleModel.Sub ι} (h : (S, S') ∈ evalGraphClosure U (U ∘ f) ι)
    (h' : (S', S'') ∈ evalGraphClosure U V ι) : (S, S'') ∈ evalGraphClosure U (V ∘ f) ι := by
  obtain ⟨e, h₁, h₂⟩ := mem_graphClosure_iff_tendsto.1 h
  refine mem_graphClosure_iff_tendsto.2 ⟨e, h₁, ?_⟩
  simp only [← eval_mapGenerators] at h₂ ⊢
  simpa only [EMetric.tendsto_nhds, hI.edist_eq_of_mem_graphClosure (eval_pair_mem_graphClosure _) h'] using h₂
end PreservesEvalRelations
end BlockExpr

end AuxiliaryTheory
