/- Reading edition
Constructs meets and joins of chains, proves submodularity of squared distance, and shows
that meeting an increasingly shifted chain with a fixed chain converges to the latter.
-/

module

public import P.Auxiliary.I.ImportedChainMetricAndShiftIdentities
public import P.Auxiliary.V.ValuedLatticeDistanceLemmas

@[expose] public section

open Filter Topology MeasureTheory Set
noncomputable section
namespace AuxiliaryTheory
namespace IntegrableChain
open ShiftValuedLattice ValuedLattice
variable {L : Type*} [Lattice L] [ShiftValuedLattice L]

theorem shiftExcess_nonneg (F G : IntegrableChain L) (r : ℝ) : 0 ≤ shiftExcess F G r := rel_nonneg ..

theorem shiftExcess_antitone (F G : IntegrableChain L) : Antitone (shiftExcess F G) := fun _ _ h =>
    rel_anti_right _ (G.monotone_shift_pt h)

theorem dist_sq_eq_integral_shiftExcess (F G : IntegrableChain L) : dist F G ^ 2 = 2 * ∫ r in Ioi (0:ℝ),
    (shiftExcess F G r + shiftExcess G F r) := by
  rw [dist_eq_sqrt_shiftExcess, Real.sq_sqrt]
  exact mul_nonneg two_pos.le (integral_nonneg fun r => add_nonneg (shiftExcess_nonneg ..) (shiftExcess_nonneg ..))

theorem monotone_shift_of_le_shift {a : L} (ha : ∀ s, 0 ≤ s → a ≤ ShiftValuedLattice.shift s a) :
    Monotone fun s => ShiftValuedLattice.shift s a := fun s t h => by
  have := (ShiftValuedLattice.shift s).monotone (ha (t - s) (sub_nonneg.2 h))
  rwa [← shift_add, add_sub_cancel] at this

theorem integrableOn_rel_shift_of_le (x : L) {a : L} (ha : ∀ s, 0 ≤ s → a ≤ ShiftValuedLattice.shift s a) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioi 0)) (h : ∀ r, rel x (ShiftValuedLattice.shift r a) ≤ f r) :
    IntegrableOn (fun r => rel x (ShiftValuedLattice.shift r a)) (Ioi 0) := by
  have anti : Antitone fun r => rel x (ShiftValuedLattice.shift r a) := fun _ _ h => rel_anti_right _ (monotone_shift_of_le_shift ha h)
  exact Integrable.mono' hf anti.measurable.aestronglyMeasurable
    (ae_of_all _ fun r => by rw [Real.norm_of_nonneg (rel_nonneg ..)]; exact h r)

theorem inf_le_shift_inf (F G : IntegrableChain L) (s : ℝ) (hs : 0 ≤ s) : F.pt ⊓ G.pt ≤ ShiftValuedLattice.shift s (F.pt ⊓ G.pt) := by
  rw [OrderIso.map_inf]; exact inf_le_inf (F.chain s hs) (G.chain s hs)

theorem sup_le_shift_sup (F G : IntegrableChain L) (s : ℝ) (hs : 0 ≤ s) : F.pt ⊔ G.pt ≤ ShiftValuedLattice.shift s (F.pt ⊔ G.pt) := by
  rw [OrderIso.map_sup]; exact sup_le_sup (F.chain s hs) (G.chain s hs)

def inf2 (F G : IntegrableChain L) : IntegrableChain L where
  pt := F.pt ⊓ G.pt
  chain := inf_le_shift_inf F G
  integrablePtToShiftBase := integrableOn_rel_shift_of_le _ baseLeShift F.integrablePtToShiftBase fun _ => rel_mono_left inf_le_left _
  integrableBaseToShiftPt := integrableOn_rel_shift_of_le _ (inf_le_shift_inf F G) (F.integrableBaseToShiftPt.add G.integrableBaseToShiftPt) fun _ => by
    rw [OrderIso.map_inf]; exact rel_inf_right_le2 ..

def sup2 (F G : IntegrableChain L) : IntegrableChain L where
  pt := F.pt ⊔ G.pt
  chain := sup_le_shift_sup F G
  integrablePtToShiftBase := integrableOn_rel_shift_of_le _ baseLeShift (F.integrablePtToShiftBase.add G.integrablePtToShiftBase) fun _ => rel_sup_left_le2 ..
  integrableBaseToShiftPt := integrableOn_rel_shift_of_le _ (sup_le_shift_sup F G) F.integrableBaseToShiftPt fun r =>
    rel_anti_right _ ((ShiftValuedLattice.shift r).monotone le_sup_left)

@[simp] theorem inf_pt (F G : IntegrableChain L) : (F.inf2 G).pt = F.pt ⊓ G.pt := rfl
@[simp] theorem sup_pt (F G : IntegrableChain L) : (F.sup2 G).pt = F.pt ⊔ G.pt := rfl

theorem dist_sq_sup_add_dist_sq_inf_le (H A B : IntegrableChain L) :
    dist H (A.sup2 B) ^ 2 + dist H (A.inf2 B) ^ 2 ≤ dist H A ^ 2 + dist H B ^ 2 := by
  have int : ∀ C : IntegrableChain L, IntegrableOn (fun r => shiftExcess H C r + shiftExcess C H r) (Ioi 0) :=
    fun C => (integrableOn_pair H C).add (integrableOn_pair C H)
  simp only [dist_sq_eq_integral_shiftExcess, ← mul_add]
  rw [← integral_add (int _) (int _), ← integral_add (int _) (int _)]
  refine mul_le_mul_of_nonneg_left (integral_mono ((int _).add (int _)) ((int _).add (int _)) fun r => ?_) two_pos.le
  have h₁ := val_inf_add_le_val_inf_sup H.pt (ShiftValuedLattice.shift r A.pt) (ShiftValuedLattice.shift r B.pt)
  have h₂ := val_inf_add_le_val_inf_sup (ShiftValuedLattice.shift r H.pt) A.pt B.pt
  have h₃ := val_sup_add_val_inf2 A.pt B.pt
  simp only [inf_comm (ShiftValuedLattice.shift r H.pt)] at h₂
  simp only [shiftExcess, rel, sup_pt, inf_pt, OrderIso.map_inf, OrderIso.map_sup]
  linarith

theorem rel_shift_le_abs_sub_mul_rank (F : IntegrableChain L) (s t : ℝ) :
    rel (ShiftValuedLattice.shift s F.pt) (ShiftValuedLattice.shift t F.pt) ≤ |s - t| * rank L := by
  rcases le_total s t with h | h
  · rw [rel_eq_zero_of_le (F.monotone_shift_pt h)]; exact mul_nonneg (abs_nonneg _) rank_nonneg2
  · rw [rel, inf_eq_right.2 (F.monotone_shift_pt h), volumeShift, volumeShift, abs_of_nonneg (sub_nonneg.2 h)]
    exact le_of_eq (by ring)

theorem dist_shift_inf_le (F G : IntegrableChain L) (s t : ℝ) :
    dist ((F.shift s).inf2 G) ((F.shift t).inf2 G) ≤ |s - t| * √(rank L) := by
  have key : ∀ s t : ℝ, ((F.shift s).inf2 G).pt ≤ ShiftValuedLattice.shift |s - t| ((F.shift t).inf2 G).pt := fun s t => by
    simp only [inf_pt, shift_pt, OrderIso.map_inf, ← shift_add]
    exact inf_le_inf (F.monotone_shift_pt (by linarith [le_abs_self (s - t)])) (G.chain _ (abs_nonneg _))
  exact dist_le_of_mutual_shift_le (abs_nonneg _) (key s t) (by rw [abs_sub_comm]; exact key t s)

theorem continuous_shift_inf (F G : IntegrableChain L) : Continuous fun s => (F.shift s).inf2 G :=
  (LipschitzWith.of_dist_le' (K := √(rank L)) fun s t => by
    rw [Real.dist_eq, mul_comm]; exact dist_shift_inf_le F G s t).continuous

theorem tendsto_shift_inf_atTop (F G : IntegrableChain L) : Tendsto (fun s => (F.shift s).inf2 G) atTop (𝓝 G) := by
  have sq : ∀ s, dist ((F.shift s).inf2 G) G ^ 2 = 2 * ∫ r in Ioi s, shiftExcess G F r := fun s => by
    have e : EqOn (fun r => shiftExcess ((F.shift s).inf2 G) G r + shiftExcess G ((F.shift s).inf2 G) r) (fun r =>
        shiftExcess G F (r + s))
        (Ioi 0) := fun r hr => by
      have le := G.chain r (le_of_lt hr)
      simp only [shiftExcess, inf_pt, shift_pt, OrderIso.map_inf, ← shift_add]
      rw [rel_eq_zero_of_le (inf_le_right.trans le), zero_add, rel, rel, inf_left_comm, inf_eq_left.2 le, inf_comm]
    have move := (measurePreserving_add_right volume s).setIntegral_preimage_emb
      (measurableEmbedding_addRight s) (shiftExcess G F) (Ioi s)
    rw [preimage_add_const_Ioi, sub_self] at move
    rw [dist_sq_eq_integral_shiftExcess, setIntegral_congr_fun measurableSet_Ioi e, move]
  have lim := ((tendsto_integral_Ioi_zero (f := shiftExcess G F) (μ := volume) tendsto_id).const_mul 2).sqrt
  rw [mul_zero, Real.sqrt_zero] at lim
  exact tendsto_iff_dist_tendsto_zero.2 (lim.congr fun s => by rw [id, ← sq, Real.sqrt_sq dist_nonneg])

end IntegrableChain
end AuxiliaryTheory
