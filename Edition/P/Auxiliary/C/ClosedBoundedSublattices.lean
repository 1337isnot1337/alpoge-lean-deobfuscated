/- Reading edition
Defines sublattices containing top and bottom that are closed under joins, meets and
metric limits, and shows filtrations with steps in such a set are stable under scaling,
box sums and limits.
-/

module

public import P.Auxiliary.F.FiniteRangeFiltrationIntegrals

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory

structure IsClosedBoundedSublattice {L : Type*} [CompleteValuedLattice L] (𝒟 : Set L) : Prop where
  top : ⊤ ∈ 𝒟
  bot : ⊥ ∈ 𝒟
  sup : ∀ a ∈ 𝒟, ∀ b ∈ 𝒟, a ⊔ b ∈ 𝒟
  inf : ∀ a ∈ 𝒟, ∀ b ∈ 𝒟, a ⊓ b ∈ 𝒟
  lim : ∀ a, (∀ ε > 0, ∃ b ∈ 𝒟, ValuedLattice.dist2 a b < ε) → a ∈ 𝒟

namespace Filtration2
open MetricCone ValuedLattice
variable {L : Type*} [CompleteValuedLattice L]

theorem jointMeasure_Ici_prod_Iio (x y : Filtration2 L) (a b : ℝ) :
    (jointMeasure x y).real (Ici a ×ˢ Iio b) = rel (x.step a) (y.step b) := by
  have hs : Ici a ×ˢ Iio b = Ici a ×ˢ (univ : Set ℝ) \ Ici a ×ˢ Ici b := by
    ext p
    simp only [mem_prod, mem_Ici, mem_Iio, mem_univ, Set.mem_sdiff, and_true, not_and, not_le]
    tauto
  rw [hs, measureReal_sdiff (prod_mono le_rfl (subset_univ _))
    (measurableSet_Ici.prod measurableSet_Ici), jointMeasure_Ici_prod_univ, jointMeasure_Ici_prod_Ici, rel]

theorem sq_mul_rel_le_dist_sq (x y : Filtration2 L) (a : ℝ) {r : ℝ} (hr : 0 < r) :
    r ^ 2 * rel (x.step a) (y.step (a - r)) ≤ dist x y ^ 2 := by
  have hint : Integrable (fun p : ℝ × ℝ => (p.1 - p.2) ^ 2) (jointMeasure x y) :=
    ((memLp_fst_jointMeasure x y).sub (memLp_snd_jointMeasure x y)).integrable_sq
  have key := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun p : ℝ × ℝ => sq_nonneg (p.1 - p.2)) hint (r ^ 2)
  rw [dist_sq_eq_integral_shiftOverlap, ← jointMeasure_Ici_prod_Iio]
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono ?_) (sq_nonneg r)) key
  rintro ⟨p, q⟩ ⟨hp, hq⟩
  simp only [mem_Ici, mem_Iio] at hp hq
  show r ^ 2 ≤ (p - q) ^ 2
  have h1 : r ≤ p - q := by linarith
  nlinarith

theorem exists_lt_val_step_lt_add (x : Filtration2 L) (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ b < a, val (x.step b) < val (x.step a) + ε := by
  have : Nonempty (Iio a) := ⟨⟨a - 1, by simp⟩⟩
  have hanti : Antitone fun b : Iio a => x.step b := fun b c hbc => x.anti hbc
  have heq : (⨅ b : Iio a, x.step b) = x.step a := by rw [x.left a, iInf_subtype']
  have ht := CompleteValuedLattice.tendsto_val_iInf hanti
  rw [heq] at ht
  obtain ⟨b, hb⟩ := (ht.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε))).exists
  exact ⟨b, b.2, hb⟩
end Filtration2

namespace IsClosedBoundedSublattice
open MetricCone ValuedLattice Filtration2
variable {L : Type*} [CompleteValuedLattice L] {𝒟 : Set L} (h : IsClosedBoundedSublattice 𝒟)
include h

theorem iSup_mem {ι : Type*} {a : ι → L} (ha : ∀ i, a i ∈ 𝒟) : ⨆ i, a i ∈ 𝒟 := by
  refine h.lim _ fun ε hε => ?_
  obtain ⟨s, hs⟩ := CompleteValuedLattice.exists_finset_val_iSup_lt a hε
  refine ⟨s.sup a, Finset.sup_induction h.bot h.sup fun i _ => ha i, ?_⟩
  rw [valDist_comm, valDist_of_le (Finset.sup_le fun i _ => le_iSup a i)]
  linarith

theorem iInf_mem {ι : Type*} {a : ι → L} (ha : ∀ i, a i ∈ 𝒟) : ⨅ i, a i ∈ 𝒟 := by
  refine h.lim _ fun ε hε => ?_
  obtain ⟨s, hs⟩ := CompleteValuedLattice.exists_finset_val_iInf_lt a hε
  refine ⟨s.inf a, Finset.inf_induction h.top h.inf fun i _ => ha i, ?_⟩
  rw [valDist_of_le (Finset.le_inf fun i _ => iInf_le a i)]
  linarith

theorem zero_step (t : ℝ) : (0 : Filtration2 L).step t ∈ 𝒟 := by
  rw [Filtration2.zero_step]
  split_ifs
  exacts [h.top, h.bot]

theorem smul_step_of_ne_zero (c : ℝ≥0) {x : Filtration2 L} (hx : ∀ t, x.step t ∈ 𝒟) (t : ℝ) : (c • x).step t ∈ 𝒟 := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [MetricCone.zero_smul2]
    exact h.zero_step t
  · rw [Filtration2.smul_step_of_ne_zero hc]
    exact hx _

theorem box_step_eq_iSup_int {x y : Filtration2 L} (hx : ∀ t, x.step t ∈ 𝒟) (hy : ∀ t, y.step t ∈ 𝒟) (t : ℝ) :
    (x ⊞₂ y).step t ∈ 𝒟 := by
  rw [Filtration2.box_step_eq_iSup_int, iInf_subtype']
  exact h.iInf_mem fun _ => h.iSup_mem fun b => h.inf _ (hx b) _ (hy _)

theorem exceptionalSet_isClosed : IsClosed {y : Filtration2 L | ∀ t, y.step t ∈ 𝒟} :=
  Filtration2.isClosed_steps_mem fun a ha => h.lim a ha
end IsClosedBoundedSublattice

end AuxiliaryTheory
