/- Reading edition
Uses compactness of transport polytopes and continuity of entropy to obtain one exact
transport satisfying all approximately attainable entropy lower bounds.
-/

module

public import P.Auxiliary.P.PartitionPathsAndAdmissibleFunctionals

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
namespace IntegerMatrix2
variable {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ)

theorem continuous_transportEntropy : Continuous (transportEntropy v) := by
  unfold transportEntropy
  fun_prop
def transportPolytope (sh : κ → ℝ) : Set (Matrix ρ κ ℝ) :=
  {w | (∀ j i, 0 ≤ w j i) ∧ (∀ j i, v j i = 0 → w j i = 0) ∧ (∀ j, ∑ i, w j i = 1) ∧
    ∀ i, ∑ j, w j i ≤ sh i}

theorem isClosed_transportPolytope (sh : κ → ℝ) : IsClosed (transportPolytope v sh) := by
  have e : ∀ j i, Continuous fun w : Matrix ρ κ ℝ => w j i := fun j i =>
    continuous_id.matrix_elem j i
  simp only [transportPolytope, Set.setOf_and, Set.setOf_forall]
  exact .inter (isClosed_iInter fun j => isClosed_iInter fun i =>
    isClosed_le continuous_const (e j i)) (.inter (isClosed_iInter fun j =>
    isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_eq (e j i) continuous_const)
    (.inter (isClosed_iInter fun j => isClosed_eq (continuous_finset_sum _ fun i _ => e j i)
    continuous_const) (isClosed_iInter fun i =>
    isClosed_le (continuous_finset_sum _ fun j _ => e j i) continuous_const)))
theorem isCompact_transportPolytope (sh : κ → ℝ) : IsCompact (transportPolytope v sh) :=
  (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc (a := (0 : ℝ)) (b := 1)
    ).of_isClosed_subset (isClosed_transportPolytope v sh) fun w hw =>
    Set.mem_univ_pi.2 fun j => Set.mem_univ_pi.2 fun i => ⟨hw.1 j i,
    (Finset.single_le_sum (fun i _ => hw.1 j i) (Finset.mem_univ i)).trans (hw.2.2.1 j).le⟩
variable {v}

theorem mem_transportPolytope_of_transport {sh columnBound : κ → ℝ} {w : Matrix ρ κ ℝ} (h : IsTransport v sh w)
    (le : ∀ i, sh i ≤ columnBound i) :
    w ∈ transportPolytope v columnBound :=
  ⟨h.nonneg, h.supp, h.row, fun i => (h.col i).trans_le (le i)⟩
theorem isTransport_of_mem_transportPolytope {sh : κ → ℝ} (hs : ∑ i, sh i ≤ Fintype.card ρ)
    {w : Matrix ρ κ ℝ}
    (h : w ∈ transportPolytope v sh) : IsTransport v sh w := by
  refine ⟨h.1, h.2.1, h.2.2.1, fun i => (Finset.sum_eq_sum_iff_of_le fun i _ => h.2.2.2 i).1
    (le_antisymm (Finset.sum_le_sum fun i _ => h.2.2.2 i) ?_) i (Finset.mem_univ i)⟩
  rw [Finset.sum_comm]
  simpa [h.2.2.1] using hs
theorem exists_transport_bound {A : Type*} [Nonempty A] {sh : κ → ℝ} (hs : ∑ i, sh i ≤ Fintype.card ρ)
    (d : A → ℝ≥0∞)
    (h : ∀ a, ∀ ε > 0, ∃ w ∈ transportPolytope v fun i => sh i + ε,
      d a ≤ ENNReal.ofReal (transportEntropy v w) + ENNReal.ofReal ε) :
    ∃ w, IsTransport v sh w ∧ ∀ a, d a ≤ ENNReal.ofReal (transportEntropy v w) := by
  have key : ∀ a, ∃ w ∈ transportPolytope v sh, d a ≤ ENNReal.ofReal (transportEntropy v w) := by
    intro a
    let t : ℕ → Set (Matrix ρ κ ℝ) := fun n =>
      transportPolytope v (fun i => sh i + 1 / ((n : ℝ) + 1)) ∩
      {w | d a ≤ ENNReal.ofReal (transportEntropy v w) + ENNReal.ofReal (1 / ((n : ℝ) + 1))}
    have frame_graph_parametrization : ∀ n, IsClosed (t n) := fun n => (isClosed_transportPolytope v _).inter (isClosed_le
      continuous_const ((ENNReal.continuous_ofReal.comp (continuous_transportEntropy v)).add
      continuous_const))
    obtain ⟨w, hw⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed t
      (fun n w ⟨⟨h0, h1, h2, h3⟩, h4⟩ => have hle := Nat.one_div_le_one_div (α := ℝ) n.le_succ
        ⟨⟨h0, h1, h2, fun i => (h3 i).trans (by linarith)⟩,
        h4.trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal hle))⟩)
      (fun n => h a _ (by positivity))
      ((isCompact_transportPolytope v _).of_isClosed_subset (frame_graph_parametrization 0) Set.inter_subset_left) frame_graph_parametrization
    rw [Set.mem_iInter] at hw
    refine ⟨w, ⟨(hw 0).1.1, (hw 0).1.2.1, (hw 0).1.2.2.1, fun i => ?_⟩,
      ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_⟩
    · by_contra hc
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 (not_le.1 hc))
      linarith [(hw n).1.2.2.2 i]
    · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (NNReal.coe_pos.2 hδ)
      exact (hw n).2.trans (add_le_add le_rfl
        ((ENNReal.ofReal_le_ofReal hn.le).trans ENNReal.ofReal_coe_nnreal.le))
  obtain ⟨initialPlace, hw0, -⟩ := key (Classical.arbitrary A)
  obtain ⟨w, hw, hmax⟩ := (isCompact_transportPolytope v sh).exists_isMaxOn ⟨initialPlace, hw0⟩
    (continuous_transportEntropy v).continuousOn
  refine ⟨w, isTransport_of_mem_transportPolytope hs hw, fun a => ?_⟩
  obtain ⟨u, hu, hd⟩ := key a
  exact hd.trans (ENNReal.ofReal_le_ofReal (isMaxOn_iff.1 hmax u hu))
end IntegerMatrix2
end AuxiliaryTheory
