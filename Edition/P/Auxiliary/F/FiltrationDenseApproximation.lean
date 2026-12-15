/- Reading edition
Shows any step of a filtration is approximated within ε by a step at some point of a
prescribed dense subset of ℝ, alongside closedness facts for filtration sets.
-/

module

public import P.Auxiliary.F.FiltrationMetricCompleteness

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
namespace Filtration2.FiltrationCalculus
variable {L : Type*} [CompleteValuedLattice L]
open ValuedLattice

theorem exists_dense_step_dist_lt (x : Filtration2 L) {D : Set ℝ} (hD : Dense D) (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ b ∈ D, dist2 (x.step a) (x.step b) < ε := by
  have dir : Directed (· ≥ ·) fun b : Iio a => x.step b := (x.anti.comp_monotone (Subtype.mono_coe _)).directed_ge
  have hGlb := CompleteValuedLattice.isGLB_val_iInf dir
  rw [show ⨅ b : Iio a, x.step b = x.step a from ((x.left a).trans iInf_subtype').symm] at hGlb
  obtain ⟨_, ⟨b₀, rfl⟩, -, h₀⟩ := hGlb.exists_between (lt_add_of_pos_right _ hε)
  obtain ⟨b, hb, h₁, h₂⟩ := hD.exists_between (show b₀.1 < a from b₀.2)
  refine ⟨b, hb, ?_⟩
  have := val_mono (x.anti h₁.le)
  rw [valDist_of_le (x.anti h₂.le)]
  linarith

theorem isClosed_steps_mem {S : Set L} (hS : valClosure S ⊆ S) : IsClosed {x : Filtration2 L | ∀ a, x.step a ∈ S} := by
  refine IsSeqClosed.isClosed fun x y hx lim a => ?_
  obtain ⟨k, -, conv⟩ := exists_subseq_step_dist_tendsto_zero lim
  have mem : ∀ᵐ b, y.step b ∈ S := by
    filter_upwards [conv] with b hb
    refine hS fun ε hε => ?_
    obtain ⟨n, hn⟩ := (hb.eventually (gt_mem_nhds hε)).exists
    exact ⟨_, hx (k n) b, by rwa [valDist_comm]⟩
  refine hS fun ε hε => ?_
  obtain ⟨b, hb, controlled_approx_of_same_point⟩ := exists_dense_step_dist_lt y (Measure.dense_of_ae mem) a hε
  exact ⟨_, hb, controlled_approx_of_same_point⟩

theorem isClosed_le2 : IsClosed {p : Filtration2 L × Filtration2 L | p.1 ≤ p.2} := by
  refine IsSeqClosed.isClosed fun p q hp lim => ?_
  obtain ⟨k, hk, hFst⟩ := exists_subseq_step_dist_tendsto_zero lim.fst_nhds
  obtain ⟨m, hm, hSnd⟩ := exists_subseq_step_dist_tendsto_zero (lim.snd_nhds.comp hk.tendsto_atTop)
  have le : ∀ᵐ a, q.1.step a ≤ q.2.step a := by
    filter_upwards [hFst, hSnd] with a h₁ h₂
    exact le_of_tendsto_of_le (h₁.comp hm.tendsto_atTop) h₂ (.of_forall fun n => hp (k (m n)) a)
  exact le_of_dense (Measure.dense_of_ae le) fun _ h => h

end Filtration2.FiltrationCalculus
end AuxiliaryTheory
