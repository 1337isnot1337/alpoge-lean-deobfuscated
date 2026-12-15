/- Reading edition
Defines an extended metric by symmetrizing relative values, proves continuity of submodule
operations and establishes completeness using bounds on successive distances and tail
joins.
-/

module

public import P.Auxiliary.A.AsymptoticOrderFromRelativeBounds

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace AuxiliaryTheory
universe u

namespace SubmoduleMetric
variable {R : Type} [CommRing R] {M : StrictMeasuredSystem.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem valDist_triangle (A B C : M.toSubmoduleModel.Sub ι) :
    M.rel A C + M.rel C A ≤ M.rel A B + M.rel B A + (M.rel B C + M.rel C B) := by
  rw [add_add_add_comm, add_comm (M.rel B A)]
  exact add_le_add (M.rel_triangle A B C) (M.rel_triangle C B A)

theorem eq_of_valDist_eq_zero {A B : M.toSubmoduleModel.Sub ι} (h : M.rel A B + M.rel B A = 0) : A = B :=
  le_antisymm (M.strict (add_eq_zero.1 h).1) (M.strict (add_eq_zero.1 h).2)

scoped instance submoduleEMetricSpace : EMetricSpace (M.toSubmoduleModel.Sub ι) where
  edist A B := M.rel A B + M.rel B A
  edist_self A := by rw [M.rel_self, add_zero]
  edist_comm A B := add_comm _ _
  edist_triangle := valDist_triangle
  eq_of_edist_eq_zero := eq_of_valDist_eq_zero

theorem edist_eq_rel_add_rel (A B : M.toSubmoduleModel.Sub ι) : edist A B = M.rel A B + M.rel B A := rfl
theorem rel_le_edist (A B : M.toSubmoduleModel.Sub ι) : M.rel A B ≤ edist A B := le_self_add
theorem rel_le_edist_swap (A B : M.toSubmoduleModel.Sub ι) : M.rel A B ≤ edist B A := le_add_self

theorem tendsto_iff_rel_add_rel {α : Type*} {l : Filter α} {A : α → M.toSubmoduleModel.Sub ι} {B : M.toSubmoduleModel.Sub ι} :
    Tendsto A l (𝓝 B) ↔ Tendsto (fun x => M.rel (A x) B + M.rel B (A x)) l (𝓝 0) := by
  simp only [EMetric.tendsto_nhds, ENNReal.tendsto_nhds_zero, edist_eq_rel_add_rel]
  refine ⟨fun h ε hε => (h ε hε).mono fun _ => le_of_lt, fun h ε hε => ?_⟩
  obtain ⟨δ, h₀, h₁⟩ := exists_between hε
  exact (h δ h₀).mono fun _ hx => hx.trans_lt h₁

theorem continuous_rel : Continuous fun p : M.toSubmoduleModel.Sub ι × M.toSubmoduleModel.Sub ι => M.rel p.1 p.2 := by
  refine continuous_of_le_add_edist 2 (by simp) fun p q => ?_
  calc M.rel p.1 p.2 ≤ M.rel p.1 q.1 + (M.rel q.1 q.2 + M.rel q.2 p.2) :=
        (M.rel_triangle _ q.1 _).trans (add_le_add le_rfl (M.rel_triangle _ _ _))
    _ ≤ edist p q + (M.rel q.1 q.2 + edist p q) :=
        add_le_add ((rel_le_edist _ _).trans (le_max_left _ _))
          (add_le_add le_rfl ((rel_le_edist_swap _ _).trans (le_max_right _ _)))
    _ = _ := by ring

theorem continuous_of_rel_le {f : M.toSubmoduleModel.Sub ι → M.toSubmoduleModel.Sub κ} (h : ∀ A B, M.rel (f A) (f B) ≤ M.rel A B) :
    Continuous f :=
  LipschitzWith.continuous (K := 1) fun A B => by
    rw [ENNReal.coe_one, one_mul]
    exact add_le_add (h A B) (h B A)

theorem continuous_of_rel_le_add {μ : Type} [Fintype μ] {f : M.toSubmoduleModel.Sub ι → M.toSubmoduleModel.Sub κ → M.toSubmoduleModel.Sub μ}
    (h : ∀ A A' B B', M.rel (f A B) (f A' B') ≤ M.rel A A' + M.rel B B') :
    Continuous fun p : M.toSubmoduleModel.Sub ι × M.toSubmoduleModel.Sub κ => f p.1 p.2 :=
  LipschitzWith.continuous (K := 2) fun p q => by
    refine (add_le_add (h _ _ _ _) (h _ _ _ _)).trans ?_
    rw [add_add_add_comm, ENNReal.coe_two, two_mul]
    exact add_le_add (le_max_left (edist p.1 q.1) (edist p.2 q.2)) (le_max_right (edist p.1 q.1) (edist p.2 q.2))

theorem continuous_map2 (t : Matrix κ ι R) : Continuous (SubmoduleModel.Sub.map (M := M.toSubmoduleModel) t) :=
  continuous_of_rel_le (M.rel_map_le t)
theorem continuous_comap (t : Matrix κ ι R) : Continuous (SubmoduleModel.Sub.comap2 (M := M.toSubmoduleModel) t) :=
  continuous_of_rel_le (M.rel_comap_le t)
theorem continuous_inf : Continuous fun p : M.toSubmoduleModel.Sub ι × M.toSubmoduleModel.Sub ι => p.1 ⊓ p.2 :=
  continuous_of_rel_le_add M.rel_inf_le_add
theorem continuous_sup : Continuous fun p : M.toSubmoduleModel.Sub ι × M.toSubmoduleModel.Sub ι => p.1 ⊔ p.2 :=
  continuous_of_rel_le_add M.rel_sup_le_add
theorem continuous_block_sum : Continuous fun p : M.toSubmoduleModel.Sub ι × M.toSubmoduleModel.Sub κ => p.1.blockSum p.2 :=
  continuous_of_rel_le_add fun A A' B B' => (M.rel_blockSum A A' B B').le

section Tendsto
variable {α : Type*} {l : Filter α} {A A' : α → M.toSubmoduleModel.Sub ι} {S S' : M.toSubmoduleModel.Sub ι} {B : α → M.toSubmoduleModel.Sub κ}
  {T : M.toSubmoduleModel.Sub κ}
theorem tendsto_rel (h : Tendsto A l (𝓝 S)) (h' : Tendsto A' l (𝓝 S')) :
    Tendsto (fun x => M.rel (A x) (A' x)) l (𝓝 (M.rel S S')) :=
  (continuous_rel.tendsto (S, S')).comp (h.prodMk_nhds h')
theorem tendsto_map2 (t : Matrix κ ι R) (h : Tendsto A l (𝓝 S)) : Tendsto (fun x => (A x).map t) l (𝓝 (S.map t)) :=
  ((continuous_map2 t).tendsto S).comp h
theorem tendsto_comap2 (t : Matrix κ ι R) (h : Tendsto B l (𝓝 T)) :
    Tendsto (fun x => (B x).comap2 t) l (𝓝 (T.comap2 t)) := ((continuous_comap t).tendsto T).comp h
theorem tendsto_val_inf_apply (h : Tendsto A l (𝓝 S)) (h' : Tendsto A' l (𝓝 S')) :
    Tendsto (fun x => A x ⊓ A' x) l (𝓝 (S ⊓ S')) := by
  simpa only [Function.comp_def] using (continuous_inf.tendsto (S, S')).comp (h.prodMk_nhds h')
theorem tendsto_block_sum (h : Tendsto A l (𝓝 S)) (h' : Tendsto B l (𝓝 T)) :
    Tendsto (fun x => (A x).blockSum (B x)) l (𝓝 (S.blockSum T)) := by
  simpa only [Function.comp_def] using (continuous_block_sum.tendsto (S, T)).comp (h.prodMk_nhds h')
end Tendsto

theorem isClosed_le2 : IsClosed {p : M.toSubmoduleModel.Sub ι × M.toSubmoduleModel.Sub ι | p.1 ≤ p.2} := by
  have h : {p : M.toSubmoduleModel.Sub ι × M.toSubmoduleModel.Sub ι | p.1 ≤ p.2} = {p | M.rel p.1 p.2 = 0} :=
    Set.ext fun _ => ⟨M.rel_eq_zero_of_le, M.strict⟩
  rw [h]
  exact isClosed_eq continuous_rel continuous_const

private def partialTailJoin (u : ℕ → M.toSubmoduleModel.Sub ι) (n : ℕ) : ℕ → M.toSubmoduleModel.Sub ι
  | 0 => u n
  | k + 1 => partialTailJoin u n k ⊔ u (k + 1 + n)

private theorem term_le_partial_tail_join (u : ℕ → M.toSubmoduleModel.Sub ι) (n k : ℕ) : u (k + n) ≤ partialTailJoin u n k := by
  cases k with
  | zero => rw [zero_add]; exact le_rfl
  | succ k => exact le_sup_right

private theorem monotone_partial_tail_join (u : ℕ → M.toSubmoduleModel.Sub ι) (n : ℕ) : Monotone (partialTailJoin u n) :=
  monotone_nat_of_le_succ fun _ => le_sup_left

private theorem partial_tail_join_succ_start_le (u : ℕ → M.toSubmoduleModel.Sub ι) (n k : ℕ) : partialTailJoin u (n + 1) k ≤ partialTailJoin u n (k + 1) := by
  induction k with
  | zero => exact (le_of_eq (by rw [partialTailJoin, add_comm])).trans (term_le_partial_tail_join u n (0 + 1))
  | succ k ih =>
    refine sup_le_sup ih (le_of_eq ?_)
    congr 1
    omega

private theorem partial_tail_join_rel_le_sum (u : ℕ → M.toSubmoduleModel.Sub ι) (n k : ℕ) :
    M.rel (partialTailJoin u n k) (u n) ≤ ∑ j ∈ Finset.range k, M.rel (u (j + n + 1)) (u (j + n)) := by
  induction k with
  | zero => exact (M.rel_self _).le
  | succ k ih =>
    rw [Finset.sum_range_succ_comm]
    refine (M.rel_triangle _ (partialTailJoin u n k) _).trans (add_le_add ?_ ih)
    rw [partialTailJoin, M.rel_sup_left_comm, Nat.add_right_comm]
    exact M.rel_anti_right _ (term_le_partial_tail_join u n k)

private theorem exists_antitone_tail_majorant (u : ℕ → M.toSubmoduleModel.Sub ι) (h : ∑' j, M.rel (u (j + 1)) (u j) ≠ ∞) :
    ∃ D : ℕ → M.toSubmoduleModel.Sub ι, Antitone D ∧ ∀ n, u n ≤ D n ∧
      M.rel (D n) (u n) ≤ ∑' j, M.rel (u (j + n + 1)) (u (j + n)) := by
  have hb : ∀ n k, M.rel (partialTailJoin u n k) (u n) ≤ ∑' j, M.rel (u (j + n + 1)) (u (j + n)) := fun n k =>
    (partial_tail_join_rel_le_sum u n k).trans (ENNReal.sum_le_tsum _)
  have hfin : ∀ n, ∑' j, M.rel (u (j + n + 1)) (u (j + n)) ≠ ∞ := fun n =>
    ne_top_of_le_ne_top h (ENNReal.tsum_comp_le_tsum_of_injective (add_left_injective n)
      fun j => M.rel (u (j + 1)) (u j))
  choose D hD hlim using fun n => M.complete.up (partialTailJoin u n) (monotone_partial_tail_join u n)
    (ne_top_of_le_ne_top (hfin n) (iSup_le (hb n)))
  have hle : ∀ n X c, (∀ k, M.rel (partialTailJoin u n k) X ≤ c) → M.rel (D n) X ≤ c := fun n X c hc => by
    refine ge_of_tendsto' (x := atTop) (f := fun k => M.rel (D n) (partialTailJoin u n k) + c) ?_ fun k =>
      (M.rel_triangle _ _ _).trans (add_le_add le_rfl (hc k))
    simpa using (hlim n).add (tendsto_const_nhds (x := c))
  refine ⟨D, antitone_nat_of_succ_le fun n => M.strict (le_zero_iff.1 (hle _ _ _ fun k => ?_)),
    fun n => ⟨M.strict (hD n 0), hle _ _ _ (hb n)⟩⟩
  exact (M.rel_mono_left (partial_tail_join_succ_start_le u n k) _).trans (hD n (k + 1)).le

theorem exists_limit_of_edist_sum_ne_top (u : ℕ → M.toSubmoduleModel.Sub ι) (h : ∑' j, edist (u j) (u (j + 1)) ≠ ∞) :
    ∃ E, Tendsto u atTop (𝓝 E) := by
  have h' : ∑' j, M.rel (u (j + 1)) (u j) ≠ ∞ :=
    ne_top_of_le_ne_top h (ENNReal.tsum_le_tsum fun j => rel_le_edist_swap _ _)
  obtain ⟨D, hanti, hD⟩ := exists_antitone_tail_majorant u h'
  have hRelTendsto : Tendsto (fun n => M.rel (D n) (u n)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (ENNReal.tendsto_sum_nat_add _ h')
      (fun _ => zero_le) fun n => (hD n).2
  have hRelBound : ∀ n, M.rel (D 0) (D n) ≤ ∑' j, M.rel (u (j + 1)) (u j) + ∑' j, edist (u j) (u (j + 1)) := fun n => by
    refine (M.rel_triangle _ (u 0) _).trans (add_le_add (hD 0).2 ?_)
    exact (M.rel_anti_right _ (hD n).1).trans ((rel_le_edist _ _).trans
      ((edist_le_range_sum_edist u n).trans (ENNReal.sum_le_tsum _)))
  obtain ⟨E, hE, hlim⟩ := M.complete.down D hanti
    (ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨h', h⟩) (iSup_le hRelBound))
  refine ⟨E, tendsto_iff_rel_add_rel.2 (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using hlim.add hRelTendsto) (fun _ => zero_le) fun n => ?_)⟩
  exact add_le_add (M.rel_mono_left (hD n).1 _) (M.rel_mono_left (M.strict (hE n)) _)

scoped instance submoduleCompleteSpace : CompleteSpace (M.toSubmoduleModel.Sub ι) := by
  refine EMetric.complete_of_convergent_controlled_sequences (fun n => 2⁻¹ ^ n)
    (fun n => ENNReal.pow_pos (by simp) n) fun u hu => exists_limit_of_edist_sum_ne_top u ?_
  refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum fun j => (hu j j (j + 1) le_rfl j.le_succ).le)
  simp [ENNReal.tsum_geometric]
end SubmoduleMetric

end AuxiliaryTheory
