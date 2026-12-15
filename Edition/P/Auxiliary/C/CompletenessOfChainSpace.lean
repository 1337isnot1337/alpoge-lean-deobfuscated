/- Reading edition
Proves shift invariance and a Lipschitz estimate for the valuation distance, passes
squared distance bounds to limits, and concludes that the space of chains is complete.
-/

module

public import P.Auxiliary.C.ChainLatticeSupInfDistance
import P.Auxiliary.R.RealAnalysisForTelescopingBounds

@[expose] public section

open Filter Topology MeasureTheory Set
noncomputable section
namespace AuxiliaryTheory.EnvelopeBounds
open ImportedChain ShiftValuedLattice ValuedLattice
variable {L : Type*} [Lattice L] [ShiftValuedLattice L]

theorem lattice_dist_shift_shift (s : ℝ) (a b : L) : dist2 (ShiftValuedLattice.shift s a) (ShiftValuedLattice.shift s b) = dist2 a b := by
  simp only [valDist_eq_rel_add_rel, rel_shift_shift]

theorem abs_rel_sub_rel_le_dist_add_dist (a a' b b' : L) : |rel a b - rel a' b'| ≤ dist2 a a' + dist2 b b' := by
  rw [valDist_eq_rel_add_rel, valDist_eq_rel_add_rel, abs_le]
  constructor <;> linarith [rel_triangle a a' b, rel_triangle a' b' b, rel_triangle a' a b',
    rel_triangle a b b', rel_nonneg a a', rel_nonneg a' a, rel_nonneg b b', rel_nonneg b' b]

private theorem integrable_shift_rel_and_integral_le_half {A : ℕ → ImportedChain L} {a : L}
    (lim : Tendsto (fun n => dist2 (A n).pt a) atTop (𝓝 0))
    (H : ImportedChain L) {c : ℝ} (hc : ∀ᶠ n in atTop, dist H (A n) ^ 2 ≤ c) :
    IntegrableOn (fun r => rel H.pt (shift r a) + rel a (shift r H.pt)) (Ioi 0) ∧
      ∫ r in Ioi 0, (rel H.pt (shift r a) + rel a (shift r H.pt)) ≤ c / 2 := by
  have key : ∀ n r, ‖(ImportedChain.shiftOverlap H (A n) r + ImportedChain.shiftOverlap (A n) H r) -
      (rel H.pt (shift r a) + rel a (shift r H.pt))‖ ≤ 2 * dist2 (A n).pt a := fun n r => by
    have h1 := abs_rel_sub_rel_le_dist_add_dist H.pt H.pt (shift r (A n).pt) (shift r a)
    have h2 := abs_rel_sub_rel_le_dist_add_dist (A n).pt a (shift r H.pt) (shift r H.pt)
    simp only [valDist_self, lattice_dist_shift_shift, zero_add, add_zero] at h1 h2
    rw [Real.norm_eq_abs, ImportedChain.shiftOverlap, ImportedChain.shiftOverlap, add_sub_add_comm, two_mul]
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  refine integrable_limit_of_integral_le (μ := volume.restrict (Ioi 0))
    (f := fun n r => ImportedChain.shiftOverlap H (A n) r + ImportedChain.shiftOverlap (A n) H r)
    (fun n => (ImportedChain.integrableOn_pair _ _).add (ImportedChain.integrableOn_pair _ _))
    (fun n r => add_nonneg (ImportedChain.shiftOverlap_nonneg _ _ _) (ImportedChain.shiftOverlap_nonneg _ _ _))
    (fun r => tendsto_iff_norm_sub_tendsto_zero.2
      (squeeze_zero (fun n => norm_nonneg _) (key · r) (by simpa using lim.const_mul 2)))
    (hc.mono fun n hn => ?_)
  rw [ImportedChain.dist_sq_eq_integral_shiftOverlap] at hn
  linarith

theorem dist_sq_le_of_tendsto_pt {A : ℕ → ImportedChain L} {B : ImportedChain L}
    (lim : Tendsto (fun n => dist2 (A n).pt B.pt) atTop (𝓝 0))
    (H : ImportedChain L) {c : ℝ} (hc : ∀ᶠ n in atTop, dist H (A n) ^ 2 ≤ c) : dist H B ^ 2 ≤ c := by
  simp only [ImportedChain.dist_sq_eq_integral_shiftOverlap, ImportedChain.shiftOverlap]
  linarith [(integrable_shift_rel_and_integral_le_half lim H hc).2]

theorem exists_pt_of_bounded_tendsto {A : ℕ → ImportedChain L} {a : L}
    (lim : Tendsto (fun n => dist2 (A n).pt a) atTop (𝓝 0))
    {c : ℝ} (hc : ∀ᶠ n in atTop, dist o (A n) ^ 2 ≤ c) : ∃ B : ImportedChain L, B.pt = a := by
  have ha : ∀ s, 0 ≤ s → a ≤ shift s a := fun s hs =>
    ValuedLattice.le_of_tendsto_of_le (a := fun n => (A n).pt) (b := fun n => shift s (A n).pt)
      lim (by simpa only [lattice_dist_shift_shift] using lim) (Eventually.of_forall fun n => (A n).chain s hs)
  obtain ⟨hg, -⟩ := integrable_shift_rel_and_integral_le_half lim o hc
  refine ⟨⟨a, ha, ?_, ?_⟩, rfl⟩
  · exact ImportedChain.integrableOn_rel_shift_of_le a ShiftValuedLattice.baseLeShift hg
      fun r => le_add_of_nonneg_left (ValuedLattice.rel_nonneg _ _)
  · exact ImportedChain.integrableOn_rel_shift_of_le ShiftValuedLattice.base ha hg
      fun r => le_add_of_nonneg_right (ValuedLattice.rel_nonneg _ _)

theorem completeSpace : CompleteSpace (ImportedChain L) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  obtain ⟨b, hb⟩ := ValuedLattice.exists_limit_of_cauchy (fun n => (u n).pt) fun ε hε => by
    obtain ⟨k, hk⟩ := Metric.cauchySeq_iff.1 hu (ε / (√(rank L) + 1)) (by positivity)
    refine ⟨k, fun m hm n hn => (ImportedChain.dist_map_le _ _).trans_lt ?_⟩
    have := hk m hm n hn
    rw [lt_div_iff₀ (by positivity)] at this
    nlinarith [dist_nonneg (x := u m) (y := u n)]
  obtain ⟨R, -, hR⟩ := cauchySeq_bdd hu
  obtain ⟨B, hB⟩ := exists_pt_of_bounded_tendsto (c := (dist o (u 0) + R) ^ 2) hb
    (Eventually.of_forall fun n => by
      gcongr
      linarith [dist_triangle o (u 0) (u n), hR 0 n])
  subst hB
  refine ⟨B, Metric.tendsto_atTop.2 fun ε hε => ?_⟩
  obtain ⟨M, hM⟩ := Metric.cauchySeq_iff.1 hu (ε / 2) (by positivity)
  refine ⟨M, fun n hn => ?_⟩
  have h := dist_sq_le_of_tendsto_pt hb (u n) (c := (ε / 2) ^ 2)
    (eventually_atTop.2 ⟨M, fun m hm => by gcongr; exact (hM n hn m hm).le⟩)
  nlinarith [dist_nonneg (x := u n) (y := B)]

end AuxiliaryTheory.EnvelopeBounds
