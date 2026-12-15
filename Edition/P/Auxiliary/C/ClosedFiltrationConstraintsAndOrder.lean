/- Reading edition
Approximates filtration steps using dense sets of levels and proves closedness of suitable
step constraints and the filtration order relation.
-/

module

public import P.Auxiliary.F.FiltrationMetricCompletenessPart2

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
  have e : ⨅ b : Iio a, x.step b = x.step a := by rw [x.left, iInf_subtype']
  have hT := CompleteValuedLattice.tendsto_val_iInf (a := fun b : Iio a => x.step b) fun b c h => x.anti h
  rw [e] at hT
  obtain ⟨⟨b₀, h₀⟩, hb⟩ := eventually_atTop.1 (hT.eventually_lt_const (lt_add_of_pos_right _ hε))
  obtain ⟨b, hbMem, h1, h2⟩ := hD.exists_between h₀
  refine ⟨b, hbMem, ?_⟩
  rw [valDist_of_le (x.anti h2.le)]
  linarith [hb ⟨b, h2⟩ h1.le]

theorem isClosed_steps_mem {S : Set L} (hS : valClosure S ⊆ S) :
    IsClosed {x : Filtration2 L | ∀ a, x.step a ∈ S} := by
  refine IsSeqClosed.isClosed fun u p hu hp => ?_
  obtain ⟨k, -, hk⟩ := exists_subseq_step_dist_tendsto_zero hp
  have good : ∀ᵐ a, p.step a ∈ S := hk.mono fun a ha => hS fun ε hε => by
    obtain ⟨n, hn⟩ := (ha.eventually_lt_const hε).exists
    exact ⟨_, hu (k n) a, by rwa [valDist_comm]⟩
  refine fun a => hS fun ε hε => ?_
  obtain ⟨b, hb, hab⟩ := exists_dense_step_dist_lt p (Measure.dense_of_ae good) a hε
  exact ⟨_, hb, hab⟩

theorem isClosed_le2 : IsClosed {p : Filtration2 L × Filtration2 L | p.1 ≤ p.2} := by
  refine IsSeqClosed.isClosed fun u p hu hp => ?_
  obtain ⟨k, hk, h1⟩ := exists_subseq_step_dist_tendsto_zero ((continuous_fst.tendsto p).comp hp)
  obtain ⟨k', hk', h2⟩ :=
    exists_subseq_step_dist_tendsto_zero (((continuous_snd.tendsto p).comp hp).comp hk.tendsto_atTop)
  have good : ∀ᵐ t, p.1.step t ≤ p.2.step t := by
    filter_upwards [h1, h2] with t ha hb
    exact le_of_tendsto_of_le (ha.comp hk'.tendsto_atTop) hb (.of_forall fun n => hu (k (k' n)) t)
  intro t
  rw [p.2.left t]
  refine le_iInf₂ fun b hb => ?_
  obtain ⟨c, hc, hbc⟩ := (Measure.dense_of_ae good).exists_between hb
  exact (p.1.anti hbc.2.le).trans (hc.trans (p.2.anti hbc.1.le))

end Filtration2.FiltrationCalculus
end AuxiliaryTheory
