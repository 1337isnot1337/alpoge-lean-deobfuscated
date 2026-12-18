/- Reading edition
An IntegrableChain is a point increasing under positive shifts with integrable relative
excess against the base in both directions. The two directed shift excesses define chainDist.
-/

module

public import P.Auxiliary.V.ValuedModularLatticesAndCompleteness
public import P.Auxiliary.G.GeodesicConvexityAndRigidity
import P.Auxiliary.A.AntitoneIntegrableTail

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
universe u

@[ext] structure IntegrableChain (L : Type*) [Lattice L] [ShiftValuedLattice L] where
  pt : L
  chain : ∀ s, 0 ≤ s → pt ≤ ShiftValuedLattice.shift s pt
  integrablePtToShiftBase : IntegrableOn (fun r => ValuedLattice.rel pt (ShiftValuedLattice.shift r ShiftValuedLattice.base)) (Set.Ioi 0)
  integrableBaseToShiftPt : IntegrableOn (fun r => ValuedLattice.rel ShiftValuedLattice.base (ShiftValuedLattice.shift r pt)) (Set.Ioi 0)
namespace IntegrableChain
variable {L : Type*} [Lattice L] [ShiftValuedLattice L]
def shiftExcess (F G : IntegrableChain L) (r : ℝ) : ℝ := ValuedLattice.rel F.pt (ShiftValuedLattice.shift r G.pt)
def chainDist (F G : IntegrableChain L) : ℝ := √(2 * ∫ r in Set.Ioi (0:ℝ), (shiftExcess F G r + shiftExcess G F r))
theorem integrable_base_rel_shift_base : IntegrableOn
    (fun r => ValuedLattice.rel (ShiftValuedLattice.base : L) (ShiftValuedLattice.shift r ShiftValuedLattice.base)) (Set.Ioi 0) :=
  integrableOn_zero.congr_fun (fun r hr => (ValuedLattice.rel_eq_zero_of_le (ShiftValuedLattice.baseLeShift r (le_of_lt hr))).symm)
    measurableSet_Ioi
def o : IntegrableChain L := ⟨ShiftValuedLattice.base, ShiftValuedLattice.baseLeShift, integrable_base_rel_shift_base,
    integrable_base_rel_shift_base⟩
def pointValue (F : IntegrableChain L) : ℝ := val F.pt
end IntegrableChain
namespace ShiftValuedLattice
variable {L : Type*} [Lattice L] [ShiftValuedLattice L]
theorem shift_zero2 (a : L) : shift 0 a = a := (shift 0).injective (by rw [← shift_add, add_zero])
theorem shift_neg_shift2 (s : ℝ) (a : L) : shift (-s) (shift s a) = a := by rw [← shift_add, neg_add_cancel, shift_zero2]
theorem shift_comm (s t : ℝ) (a : L) : shift s (shift t a) = shift t (shift s a) := by
  rw [← shift_add, ← shift_add, add_comm]
theorem rel_shift_shift (s : ℝ) (a b : L) : ValuedLattice.rel (shift s a) (shift s b) = ValuedLattice.rel a b := by
  simp only [ValuedLattice.rel, ← OrderIso.map_inf, volumeShift]; ring
theorem rank_nonneg2 : 0 ≤ rank L := by
  have := ValuedLattice.val_mono (baseLeShift (L := L) 1 zero_le_one)
  rw [volumeShift] at this; linarith
end ShiftValuedLattice
namespace IntegrableChain
variable {L : Type*} [Lattice L] [ShiftValuedLattice L]
theorem monotone_shift_pt (F : IntegrableChain L) : Monotone fun s => ShiftValuedLattice.shift s F.pt := fun s t h => by
  have := (ShiftValuedLattice.shift s).monotone (F.chain (t - s) (sub_nonneg.2 h))
  rwa [← ShiftValuedLattice.shift_add, add_sub_cancel] at this
private theorem antitone_rel_shift_pt (a : L) (G : IntegrableChain L) : Antitone fun r =>
    ValuedLattice.rel a (ShiftValuedLattice.shift r G.pt) :=
  fun _ _ h => ValuedLattice.rel_anti_right a (G.monotone_shift_pt h)
theorem integrable_shift_pt (s : ℝ) (F : IntegrableChain L) :
    IntegrableOn (fun r => ValuedLattice.rel (ShiftValuedLattice.shift s F.pt)
        (ShiftValuedLattice.shift r ShiftValuedLattice.base)) (Set.Ioi 0) ∧
    IntegrableOn (fun r => ValuedLattice.rel ShiftValuedLattice.base (ShiftValuedLattice.shift r
        (ShiftValuedLattice.shift s F.pt))) (Set.Ioi 0) := by
  constructor
  · refine (integrableOn_Ioi_add_of_antitone (antitone_rel_shift_pt F.pt o) F.integrablePtToShiftBase (-s)).congr_fun (fun r _ => ?_)
      measurableSet_Ioi
    refine (ShiftValuedLattice.rel_shift_shift s _ _).symm.trans ?_
    rw [← ShiftValuedLattice.shift_add, add_add_neg_cancel'_right]
    rfl
  · simpa only [← ShiftValuedLattice.shift_add] using integrableOn_Ioi_add_of_antitone (antitone_rel_shift_pt _ F) F.integrableBaseToShiftPt s
def shift (s : ℝ) (F : IntegrableChain L) : IntegrableChain L where
  pt := ShiftValuedLattice.shift s F.pt
  chain t ht := by rw [ShiftValuedLattice.shift_comm]; exact (ShiftValuedLattice.shift s).monotone (F.chain t ht)
  integrablePtToShiftBase := (integrable_shift_pt s F).1
  integrableBaseToShiftPt := (integrable_shift_pt s F).2
@[simp] theorem shift_pt (s : ℝ) (F : IntegrableChain L) : (F.shift s).pt = ShiftValuedLattice.shift s F.pt := rfl
@[simp] theorem origin_pt : (o : IntegrableChain L).pt = ShiftValuedLattice.base := rfl
theorem volume_shift2 (s : ℝ) (F : IntegrableChain L) : (F.shift s).pointValue = F.pointValue + s * ShiftValuedLattice.rank L :=
    ShiftValuedLattice.volumeShift s F.pt
theorem integrable_of_between_chain_pts {F G : IntegrableChain L} {a : L} (h₁ : F.pt ≤ a) (h₂ : a ≤ G.pt) :
    IntegrableOn (fun r => ValuedLattice.rel a (ShiftValuedLattice.shift r ShiftValuedLattice.base)) (Set.Ioi 0) ∧
    IntegrableOn (fun r => ValuedLattice.rel ShiftValuedLattice.base (ShiftValuedLattice.shift r a)) (Set.Ioi 0) := by
  have back : ∀ r, ValuedLattice.rel ShiftValuedLattice.base (ShiftValuedLattice.shift r a) =
      ValuedLattice.rel (ShiftValuedLattice.shift (-r) o.pt) a :=
    fun r => by rw [← ShiftValuedLattice.rel_shift_shift (-r), ShiftValuedLattice.shift_neg_shift2, origin_pt]
  have anti : Antitone fun r => ValuedLattice.rel ShiftValuedLattice.base (ShiftValuedLattice.shift r a) := fun r r' h => by
    simpa only [back] using ValuedLattice.rel_mono_left (o.monotone_shift_pt (neg_le_neg h)) a
  exact ⟨G.integrablePtToShiftBase.mono_nonneg (antitone_rel_shift_pt a o).measurable.aestronglyMeasurable
      (.of_forall fun _ => ValuedLattice.rel_nonneg _ _) (.of_forall fun _ => ValuedLattice.rel_mono_left h₂ _),
    F.integrableBaseToShiftPt.mono_nonneg anti.measurable.aestronglyMeasurable (.of_forall fun _ => ValuedLattice.rel_nonneg _ _)
      (.of_forall fun r => ValuedLattice.rel_anti_right _ ((ShiftValuedLattice.shift r).monotone h₁))⟩
variable {L' : Type*} [Lattice L'] [ShiftValuedLattice L']
def mapChain (f : L → L') (hi : ∀ a b, f (a ⊓ b) = f a ⊓ f b) (hVal : ∀ a, val (f a) = val a)
    (hs : ∀ s a, f (ShiftValuedLattice.shift s a) = ShiftValuedLattice.shift s (f a)) (hb : f ShiftValuedLattice.base =
        ShiftValuedLattice.base)
    (F : IntegrableChain L) : IntegrableChain L' where
  pt := f F.pt
  chain s h := by rw [← hs, ← inf_eq_left, ← hi, inf_eq_left.2 (F.chain s h)]
  integrablePtToShiftBase := by simpa only [← hb, ← hs, ValuedLattice.rel, ← hi, hVal] using F.integrablePtToShiftBase
  integrableBaseToShiftPt := by simpa only [← hb, ← hs, ValuedLattice.rel, ← hi, hVal] using F.integrableBaseToShiftPt
end IntegrableChain

end AuxiliaryTheory
