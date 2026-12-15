/- Reading edition
Collects integrability and summability facts for filtrations, including integrability of a
times an antitone tail, a countable supremum valuation bound, a cell-split decomposition,
and summability of squared step differences.
-/

module
public import P.Auxiliary.G.GramPairingLayerCakeFormula
public import P.Auxiliary.F.FiltrationPairingAndOpposites

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory

theorem integrableOn_mul_of_tail_bound {J : Type*} [Countable J] {c r : J → ℝ} (hc : ∀ l, 0 ≤ c l)
    (hs : Summable fun l => r l ^ 2 * c l) {g : ℝ → ℝ} (anti : Antitone g) (pos : ∀ a, 0 ≤ g a)
    (le : ∀ a > 0,
      ENNReal.ofReal (g a) ≤ ∑' l, (Iic (r l)).indicator (fun _ => ENNReal.ofReal (c l)) a) :
    IntegrableOn (fun a => a * g a) (Ioi 0) := by
  refine ⟨(measurable_id.mul anti.measurable).aestronglyMeasurable, ?_⟩
  have ind : ∀ l,
      Measurable ((Iic (r l)).indicator fun a => ENNReal.ofReal a * ENNReal.ofReal (c l)) :=
    fun l => (ENNReal.measurable_ofReal.mul_const _).indicator measurableSet_Iic
  calc ∫⁻ a in Ioi 0, ‖a * g a‖ₑ
      ≤ ∫⁻ a in Ioi 0, ∑' l,
          (Iic (r l)).indicator (fun a => ENNReal.ofReal a * ENNReal.ofReal (c l)) a := by
        refine setLIntegral_mono (Measurable.tsum ind) fun a ha => ?_
        rw [Real.enorm_eq_ofReal (mul_nonneg (ha.le) (pos a)),
          ENNReal.ofReal_mul (ha.le)]
        simp_rw [Set.indicator_mul_right, ENNReal.tsum_mul_left]
        exact mul_le_mul_of_nonneg_left (le a ha) zero_le
    _ = ∑' l, ∫⁻ a in Ioi 0,
          (Iic (r l)).indicator (fun a => ENNReal.ofReal a * ENNReal.ofReal (c l)) a :=
        lintegral_tsum fun l => (ind l).aemeasurable
    _ ≤ ∑' l, ENNReal.ofReal (r l ^ 2 * c l) := ENNReal.tsum_le_tsum fun l => by
        rw [setLIntegral_indicator measurableSet_Iic, inter_comm, Ioi_inter_Iic]
        refine (setLIntegral_mono measurable_const fun a ha =>
          mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ha.2) zero_le).trans ?_
        rw [setLIntegral_const, Real.volume_Ioc, sub_zero]
        rcases le_total 0 (r l) with h | h
        · rw [← ENNReal.ofReal_mul h, ← ENNReal.ofReal_mul (mul_nonneg h (hc l))]
          ring_nf
          rfl
        · simp [ENNReal.ofReal_of_nonpos h]
    _ < ∞ :=
        ENNReal.ofReal_tsum_of_nonneg (fun l => mul_nonneg (sq_nonneg _) (hc l)) hs ▸
          ENNReal.ofReal_lt_top

theorem CompleteValuedLattice.val_iSup_le_tsum {L : Type*} [CompleteValuedLattice L] {J : Type*} {a : J → L}
    (h : Summable fun j => val (a j)) :
    val (⨆ j, a j) ≤ ∑' j, val (a j) := by
  have fin : ∀ s : Finset J, val (s.sup a) ≤ ∑ j ∈ s, val (a j) := fun s => by
    induction s using Finset.cons_induction with
    | empty => simp [CompleteValuedLattice.val_bot]
    | cons j s _ ih =>
      rw [Finset.sup_cons, Finset.sum_cons]
      linarith [ValuedLattice.val_sup_add_val_inf2 (a j) (s.sup a), val_nonneg (a j ⊓ s.sup a)]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨s, hs⟩ := exists_finset_val_iSup_lt a hε
  linarith [fin s, h.sum_le_tsum s (fun j _ => val_nonneg (a j))]

namespace Filtration2
variable {L : Type*} [CompleteValuedLattice L]

theorem IsOpposite.cellSplit_decomp {x x' : Filtration2 L} (h : IsOpposite x x') {S : L} (hS : IsCellSplit x x' S) (a : ℝ) :
    S = S ⊓ x.step a ⊔ S ⊓ ⨆ b ∈ Ioi (-a), x'.step b := by
  have dense : Dense {c : ℝ | x.extendedGroupLaw {c} = 0} :=
    ((Measure.countable_meas_level_set_pos (μ := x.extendedGroupLaw) measurable_id).dense_compl ℝ).mono
      fun t ht => by simpa [Set.ofPred_eq_eq_singleton] using ht
  have hValDisjointSup : ∀ A A' : L, Disjoint A A' →
      val (S ⊓ A ⊔ S ⊓ A') = val (S ⊓ A) + val (S ⊓ A') := fun A A' hA => by
    have := ValuedLattice.val_sup_add_val_inf2 (S ⊓ A) (S ⊓ A')
    rwa [(hA.mono inf_le_right inf_le_right).eq_bot, CompleteValuedLattice.val_bot, add_zero] at this
  let ι := {c : ℝ // c < a ∧ x.extendedGroupLaw {c} = 0}
  have : Nonempty ι := by
    obtain ⟨c, hc, hc'⟩ := dense.exists_between (sub_lt_self a one_pos)
    exact ⟨⟨c, hc'.2, hc⟩⟩
  have dir : Directed (· ≥ ·) fun c : ι => S ⊓ x.step c.1 :=
    Antitone.directed_ge fun c d hcd => inf_le_inf_left _ (x.anti hcd)
  have inf_eq : ⨅ c : ι, S ⊓ x.step c.1 = S ⊓ x.step a := by
    refine le_antisymm (le_inf (iInf_le_of_le (Classical.arbitrary ι) inf_le_left) ?_)
      (le_iInf fun c => inf_le_inf_left _ (x.anti c.2.1.le))
    rw [x.left a]
    refine le_iInf₂ fun b hb => ?_
    obtain ⟨c, hc, hc'⟩ := dense.exists_between hb
    exact iInf_le_of_le ⟨c, hc'.2, hc⟩ (inf_le_right.trans (x.anti hc'.1.le))
  have hInfDir := inf_eq ▸ CompleteValuedLattice.isGLB_val_iInf dir
  refine (ValuedLattice.eq_of_le_of_val_le (sup_le inf_le_left inf_le_left) ?_).symm
  rw [hValDisjointSup _ _ (h.isCompl_step_iSup_gt a).disjoint]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨_, ⟨c, rfl⟩, -, hc⟩ := hInfDir.exists_between (lt_add_of_pos_right _ hε)
  have vS := hValDisjointSup _ _ (h.isCompl_step_of_no_atom c.2.2).disjoint
  rw [← (h.isCellSplit_iff S).1 hS c.1 c.2.2] at vS
  linarith [ValuedLattice.val_mono (inf_le_inf_left S (le_iSup₂_of_le (-c.1) (neg_lt_neg c.2.1) le_rfl :
    x'.step (-c.1) ≤ ⨆ b ∈ Ioi (-a), x'.step b))]

theorem summable_sq_val_diff (x : Filtration2 L) {δ : ℝ} (hδ : 0 < δ) :
    Summable fun i : ℤ =>
      (i : ℝ) ^ 2 * (val (x.step (i * δ)) - val (x.step ((i + 1 : ℤ) * δ))) := by
  let C : ℤ → Set ℝ := fun i => (fun a => ⌊a / δ⌋) ⁻¹' {i}
  have hMeasurableCells : ∀ i, MeasurableSet (C i) := fun i =>
    Int.measurable_floor.comp (measurable_id.div_const δ) (measurableSet_singleton i)
  have cell : ∀ i : ℤ,
      val (x.step (i * δ)) - val (x.step ((i + 1 : ℤ) * δ)) = x.extendedGroupLaw.real (C i) := fun i => by
    rw [← distribution_Ici, ← distribution_Ici,
      ← measureReal_sdiff (Ici_subset_Ici.2 (by push_cast; linarith)) measurableSet_Ici]
    congr 1
    ext a
    simp [C, Int.floor_eq_iff, le_div_iff₀ hδ, div_lt_iff₀ hδ]
  have F :=
    (((memLp_two_id2 x).integrable_sq.div_const (δ ^ 2)).const_mul 2).add (integrable_const (2 : ℝ))
  refine .of_nonneg_of_le (fun i => mul_nonneg (sq_nonneg _) (cell i ▸ measureReal_nonneg))
    (fun i => ?_) (hasSum_integral_iUnion hMeasurableCells (pairwise_disjoint_fiber _) F.integrableOn).summable
  rw [cell, mul_comm, ← smul_eq_mul, ← setIntegral_const]
  refine setIntegral_mono_on (integrable_const _).integrableOn F.integrableOn (hMeasurableCells i) fun a ha => ?_
  obtain ⟨h1, h2⟩ := Int.floor_eq_iff.1 ha
  rw [Pi.add_apply, ← div_pow]
  nlinarith [sq_nonneg (2 * (a / δ) - i), mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2.le)]
end Filtration2

end AuxiliaryTheory
