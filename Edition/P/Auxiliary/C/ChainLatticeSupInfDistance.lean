/- Reading edition
Defines meets and joins of shift-stable chain points, proves a parallelogram-type
inequality for squared distances via shift overlaps, and shows shifted meets vary
Lipschitz-continuously and converge.
-/

module

public import P.Auxiliary.I.ImportedChainMetricSpace
public import P.Auxiliary.V.ValuedLatticeDistanceBasics

@[expose] public section

open Filter Topology MeasureTheory Set
noncomputable section
namespace AuxiliaryTheory
namespace ImportedChain
open ShiftValuedLattice ValuedLattice
variable {L : Type*} [Lattice L] [ShiftValuedLattice L]

theorem shiftOverlap_nonneg (F G : ImportedChain L) (r : ℝ) : 0 ≤ shiftOverlap F G r := rel_nonneg _ _

theorem shiftOverlap_antitone (F G : ImportedChain L) : Antitone (shiftOverlap F G) :=
  fun _ _ h => rel_anti_right _ (G.monotone_shift_pt h)

theorem dist_sq_eq_integral_shiftOverlap (F G : ImportedChain L) : dist F G ^ 2 = 2 * ∫ r in Ioi (0:ℝ), (shiftOverlap F G r + shiftOverlap G F r) := by
  rw [dist_eq_sqrt_shiftOverlap, Real.sq_sqrt (mul_nonneg zero_le_two (setIntegral_nonneg measurableSet_Ioi
    fun r _ => add_nonneg (shiftOverlap_nonneg F G r) (shiftOverlap_nonneg G F r)))]

theorem monotone_shift_of_le_shift {a : L} (ha : ∀ s, 0 ≤ s → a ≤ ShiftValuedLattice.shift s a) :
    Monotone fun s => ShiftValuedLattice.shift s a := fun s t h => by
  simpa [← ShiftValuedLattice.shift_add] using (ShiftValuedLattice.shift s).monotone (ha (t - s) (sub_nonneg.2 h))

theorem integrableOn_rel_shift_of_le (x : L) {a : L} (ha : ∀ s, 0 ≤ s → a ≤ ShiftValuedLattice.shift s a)
    {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioi 0)) (h : ∀ r, rel x (ShiftValuedLattice.shift r a) ≤ f r) :
    IntegrableOn (fun r => rel x (ShiftValuedLattice.shift r a)) (Ioi 0) :=
  hf.mono' (Antitone.measurable fun _ _ h =>
    rel_anti_right x (monotone_shift_of_le_shift ha h)).aestronglyMeasurable
    (.of_forall fun r => (Real.norm_of_nonneg (rel_nonneg _ _)).trans_le (h r))

theorem inf_le_shift_inf (F G : ImportedChain L) (s : ℝ) (hs : 0 ≤ s) :
    F.pt ⊓ G.pt ≤ ShiftValuedLattice.shift s (F.pt ⊓ G.pt) :=
  (inf_le_inf (F.chain s hs) (G.chain s hs)).trans_eq (OrderIso.map_inf _ _ _).symm

theorem sup_le_shift_sup (F G : ImportedChain L) (s : ℝ) (hs : 0 ≤ s) :
    F.pt ⊔ G.pt ≤ ShiftValuedLattice.shift s (F.pt ⊔ G.pt) :=
  (sup_le_sup (F.chain s hs) (G.chain s hs)).trans_eq (OrderIso.map_sup _ _ _).symm

def inf2 (F G : ImportedChain L) : ImportedChain L where
  pt := F.pt ⊓ G.pt
  chain := inf_le_shift_inf F G
  integrableShift := integrableOn_rel_shift_of_le _ ShiftValuedLattice.baseLeShift F.integrableShift fun _ => rel_mono_left inf_le_left _
  integrablePt := integrableOn_rel_shift_of_le _ (inf_le_shift_inf F G) (Integrable.add F.integrablePt G.integrablePt) fun _ =>
    (congrArg (rel _) (OrderIso.map_inf _ _ _)).trans_le (rel_inf_right_le2 _ _ _)

def sup2 (F G : ImportedChain L) : ImportedChain L where
  pt := F.pt ⊔ G.pt
  chain := sup_le_shift_sup F G
  integrableShift := integrableOn_rel_shift_of_le _ ShiftValuedLattice.baseLeShift (Integrable.add F.integrableShift G.integrableShift)
    fun _ => rel_sup_left_le2 _ _ _
  integrablePt := integrableOn_rel_shift_of_le _ (sup_le_shift_sup F G) F.integrablePt
    fun r => rel_anti_right _ ((ShiftValuedLattice.shift r).monotone le_sup_left)

@[simp] theorem inf_pt (F G : ImportedChain L) : (F.inf2 G).pt = F.pt ⊓ G.pt := rfl
@[simp] theorem sup_pt (F G : ImportedChain L) : (F.sup2 G).pt = F.pt ⊔ G.pt := rfl

private theorem shiftOverlap_sup_inf_le (H A B : ImportedChain L) (r : ℝ) :
    shiftOverlap H (A.sup2 B) r + shiftOverlap (A.sup2 B) H r + (shiftOverlap H (A.inf2 B) r + shiftOverlap (A.inf2 B) H r) ≤
      shiftOverlap H A r + shiftOverlap A H r + (shiftOverlap H B r + shiftOverlap B H r) := by
  simp only [shiftOverlap, rel, sup_pt, inf_pt, OrderIso.map_sup, OrderIso.map_inf,
    inf_comm _ (ShiftValuedLattice.shift r H.pt)]
  linarith [val_inf_add_le_val_inf_sup H.pt (ShiftValuedLattice.shift r A.pt) (ShiftValuedLattice.shift r B.pt),
    val_inf_add_le_val_inf_sup (ShiftValuedLattice.shift r H.pt) A.pt B.pt, ValuedLattice.val_sup_add_val_inf2 A.pt B.pt]

private theorem integrableOn_shiftOverlap_symm (F G : ImportedChain L) :
    IntegrableOn (fun r => shiftOverlap F G r + shiftOverlap G F r) (Ioi 0) :=
  Integrable.add (integrableOn_pair F G) (integrableOn_pair G F)

theorem dist_sq_sup_add_dist_sq_inf_le (H A B : ImportedChain L) :
    dist H (A.sup2 B) ^ 2 + dist H (A.inf2 B) ^ 2 ≤ dist H A ^ 2 + dist H B ^ 2 := by
  simp only [dist_sq_eq_integral_shiftOverlap, ← mul_add]
  rw [← integral_add (integrableOn_shiftOverlap_symm H _) (integrableOn_shiftOverlap_symm H _),
    ← integral_add (integrableOn_shiftOverlap_symm H _) (integrableOn_shiftOverlap_symm H _)]
  refine mul_le_mul_of_nonneg_left (setIntegral_mono_on ((integrableOn_shiftOverlap_symm H _).add
    (integrableOn_shiftOverlap_symm H _)) ((integrableOn_shiftOverlap_symm H _).add (integrableOn_shiftOverlap_symm H _))
    measurableSet_Ioi fun r _ => shiftOverlap_sup_inf_le H A B r) zero_le_two

theorem rel_shift_le_abs_sub_mul_rank (F : ImportedChain L) (s t : ℝ) :
    rel (ShiftValuedLattice.shift s F.pt) (ShiftValuedLattice.shift t F.pt) ≤ |s - t| * rank L := by
  rcases le_total s t with h | h
  · exact (rel_eq_zero_of_le (F.monotone_shift_pt h)).trans_le (mul_nonneg (abs_nonneg _) ShiftValuedLattice.rank_nonneg2)
  · rw [rel, inf_eq_right.2 (F.monotone_shift_pt h), ShiftValuedLattice.volumeShift, ShiftValuedLattice.volumeShift,
      abs_of_nonneg (sub_nonneg.2 h)]
    linarith

theorem dist_shift_inf_le (F G : ImportedChain L) (s t : ℝ) :
    dist ((F.shift s).inf2 G) ((F.shift t).inf2 G) ≤ |s - t| * √(rank L) := by
  have key : ∀ s t : ℝ,
      ((F.shift s).inf2 G).pt ≤ ShiftValuedLattice.shift |s - t| ((F.shift t).inf2 G).pt := fun s t => by
    simpa [← ShiftValuedLattice.shift_add] using inf_le_inf (F.monotone_shift_pt
      (by linarith [le_abs_self (s - t)] : s ≤ |s - t| + t)) (G.chain _ (abs_nonneg _))
  exact dist_le_of_mutual_shift_le (abs_nonneg _) (key s t) (abs_sub_comm s t ▸ key t s)

theorem continuous_shift_inf (F G : ImportedChain L) : Continuous fun s => (F.shift s).inf2 G :=
  (LipschitzWith.of_dist_le' fun s t =>
    (dist_shift_inf_le F G s t).trans_eq (by rw [Real.dist_eq, mul_comm])).continuous

private theorem integral_shiftOverlap_shift (F G : ImportedChain L) (s : ℝ) :
    ∫ r in Ioi (0:ℝ), shiftOverlap G (F.shift s) r = ∫ u in Ioi s, shiftOverlap G F u := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
  conv_rhs => rw [← integral_add_right_eq_self _ s]
  congr 1 with r
  simp [Set.indicator, shiftOverlap, ← ShiftValuedLattice.shift_add]

theorem tendsto_shift_inf_atTop (F G : ImportedChain L) : Tendsto (fun s => (F.shift s).inf2 G) atTop (𝓝 G) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have hg := ((tendsto_setIntegral_of_antitone (μ := volume) (f := shiftOverlap G F)
    (fun _ => measurableSet_Ioi) (fun _ _ h => Ioi_subset_Ioi h)
    ⟨0, integrableOn_pair G F⟩).const_mul 2).sqrt
  simp only [(iInter_eq_empty_iff (f := (Ioi : ℝ → Set ℝ))).2 fun x => ⟨x, lt_irrefl x⟩,
    Measure.restrict_empty, integral_zero_measure, mul_zero, Real.sqrt_zero] at hg
  refine squeeze_zero (fun _ => dist_nonneg) (fun s => ?_) hg
  rw [← integral_shiftOverlap_shift F G s]
  refine (le_abs_self _).trans (Real.abs_le_sqrt ((dist_sq_eq_integral_shiftOverlap _ _).trans_le ?_))
  refine mul_le_mul_of_nonneg_left (setIntegral_mono_on (integrableOn_shiftOverlap_symm _ _)
    (integrableOn_pair _ _) measurableSet_Ioi fun r hr => ?_) zero_le_two
  have h := rel_inf_right_le2 G.pt (ShiftValuedLattice.shift r (F.shift s).pt) (ShiftValuedLattice.shift r G.pt)
  rw [rel_eq_zero_of_le (G.chain r hr.le)] at h
  simp only [shiftOverlap, inf_pt, OrderIso.map_inf, rel_eq_zero_of_le (inf_le_right.trans (G.chain r hr.le))]
  linarith

end ImportedChain
end AuxiliaryTheory
