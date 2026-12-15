/- Reading edition
Defines chains in a shift-valued lattice whose relations to shifted base points are
integrable, introduces a distance-type overlap, and proves shift commutation, monotonicity
and antitonicity lemmas used for integrability.
-/

module

public import P.Auxiliary.V.ValuedLatticeMetricAndCompleteness
public import P.Auxiliary.C.CATZeroGeodesicInterpolationPart2
import P.Auxiliary.A.AntitoneIntegrableTailLemmas

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
universe u

@[ext] structure ImportedChain (L : Type*) [Lattice L] [ShiftValuedLattice L] where
  pt : L
  chain : ∀ s, 0 ≤ s → pt ≤ ShiftValuedLattice.shift s pt
  integrableShift : IntegrableOn (fun r => ValuedLattice.rel pt (ShiftValuedLattice.shift r ShiftValuedLattice.base)) (Set.Ioi 0)
  integrablePt : IntegrableOn (fun r => ValuedLattice.rel ShiftValuedLattice.base (ShiftValuedLattice.shift r pt)) (Set.Ioi 0)
namespace ImportedChain
variable {L : Type*} [Lattice L] [ShiftValuedLattice L]
def shiftOverlap (F G : ImportedChain L) (r : ℝ) : ℝ := ValuedLattice.rel F.pt (ShiftValuedLattice.shift r G.pt)
def chainDist (F G : ImportedChain L) : ℝ := √(2 * ∫ r in Set.Ioi (0:ℝ), (shiftOverlap F G r + shiftOverlap G F r))
theorem integrable_base_rel_shift_base : IntegrableOn
    (fun r => ValuedLattice.rel (ShiftValuedLattice.base : L) (ShiftValuedLattice.shift r ShiftValuedLattice.base)) (Set.Ioi 0) := by
  exact integrableOn_zero.congr_fun
    (fun r hr => (ValuedLattice.rel_eq_zero_of_le (ShiftValuedLattice.baseLeShift r (le_of_lt hr))).symm) measurableSet_Ioi
def o : ImportedChain L := ⟨ShiftValuedLattice.base, ShiftValuedLattice.baseLeShift, integrable_base_rel_shift_base, integrable_base_rel_shift_base⟩
def volume3 (F : ImportedChain L) : ℝ := val F.pt
end ImportedChain
namespace ShiftValuedLattice
variable {L : Type*} [Lattice L] [ShiftValuedLattice L]
theorem shift_zero2 (a : L) : shift 0 a = a :=
  (shift 0).injective (by rw [← shift_add, add_zero])
theorem shift_neg_shift2 (s : ℝ) (a : L) : shift (-s) (shift s a) = a := by
  rw [← shift_add, neg_add_cancel, shift_zero2]
theorem shift_comm (s t : ℝ) (a : L) : shift s (shift t a) = shift t (shift s a) := by
  rw [← shift_add, ← shift_add, add_comm]
theorem rel_shift_shift (s : ℝ) (a b : L) : ValuedLattice.rel (shift s a) (shift s b) = ValuedLattice.rel a b := by
  simp only [ValuedLattice.rel, ← OrderIso.map_inf, volumeShift, add_sub_add_right_eq_sub]
theorem rank_nonneg2 : 0 ≤ rank L := by
  simpa [volumeShift] using ValuedLattice.val_mono (baseLeShift (L := L) 1 zero_le_one)
private theorem shift_monotone_of_chain {a : L} (h : ∀ s, 0 ≤ s → a ≤ shift s a) :
    Monotone fun s => shift s a := fun s t hst => by
  simpa [← shift_add] using (shift s).monotone (h (t - s) (sub_nonneg.2 hst))
private theorem rel_shift_left (s : ℝ) (a b : L) :
    ValuedLattice.rel (shift s a) b = ValuedLattice.rel a (shift (-s) b) := by
  rw [← rel_shift_shift s a, ← shift_add, add_neg_cancel, shift_zero2]
end ShiftValuedLattice
namespace ImportedChain
variable {L : Type*} [Lattice L] [ShiftValuedLattice L]
theorem monotone_shift_pt (F : ImportedChain L) : Monotone fun s => ShiftValuedLattice.shift s F.pt :=
  ShiftValuedLattice.shift_monotone_of_chain F.chain
private theorem rel_shift_antitone (a : L) {b : L} (hb : ∀ s, 0 ≤ s → b ≤ ShiftValuedLattice.shift s b) :
    Antitone fun r => ValuedLattice.rel a (ShiftValuedLattice.shift r b) :=
  fun _ _ h => ValuedLattice.rel_anti_right a (ShiftValuedLattice.shift_monotone_of_chain hb h)
private theorem rel_base_shift_antitone (a : L) :
    Antitone fun r => ValuedLattice.rel (ShiftValuedLattice.base : L) (ShiftValuedLattice.shift r a) := fun r r' h => by
  simpa [ShiftValuedLattice.rel_shift_left] using
    ValuedLattice.rel_mono_left (ShiftValuedLattice.shift_monotone_of_chain ShiftValuedLattice.baseLeShift (neg_le_neg h)) a
theorem integrable_shift_pt (s : ℝ) (F : ImportedChain L) :
    IntegrableOn (fun r => ValuedLattice.rel (ShiftValuedLattice.shift s F.pt) (ShiftValuedLattice.shift r ShiftValuedLattice.base))
      (Set.Ioi 0) ∧
    IntegrableOn (fun r => ValuedLattice.rel ShiftValuedLattice.base (ShiftValuedLattice.shift r (ShiftValuedLattice.shift s F.pt)))
      (Set.Ioi 0) := by
  refine ⟨?_, by simpa only [← ShiftValuedLattice.shift_add] using
    integrableOn_Ioi_add_of_antitone       (rel_base_shift_antitone F.pt) F.integrablePt s⟩
  simpa only [ShiftValuedLattice.rel_shift_left, ← ShiftValuedLattice.shift_add, add_comm] using
    integrableOn_Ioi_add_of_antitone (rel_shift_antitone F.pt ShiftValuedLattice.baseLeShift) F.integrableShift (-s)
def shift (s : ℝ) (F : ImportedChain L) : ImportedChain L where
  pt := ShiftValuedLattice.shift s F.pt
  chain t ht := ShiftValuedLattice.shift_comm s t F.pt ▸ (ShiftValuedLattice.shift s).monotone (F.chain t ht)
  integrableShift := (integrable_shift_pt s F).1
  integrablePt := (integrable_shift_pt s F).2
@[simp] theorem shifted_point_eq (s : ℝ) (F : ImportedChain L) : (F.shift s).pt = ShiftValuedLattice.shift s F.pt := rfl
@[simp] theorem origin_pt : (o : ImportedChain L).pt = ShiftValuedLattice.base := rfl
theorem volume_shift2 (s : ℝ) (F : ImportedChain L) : (F.shift s).volume3 = F.volume3 + s * ShiftValuedLattice.rank L :=
  ShiftValuedLattice.volumeShift s F.pt
theorem integrable_of_between_chain_pts {F G : ImportedChain L} {a : L} (h₁ : F.pt ≤ a) (h₂ : a ≤ G.pt) :
    IntegrableOn (fun r => ValuedLattice.rel a (ShiftValuedLattice.shift r ShiftValuedLattice.base)) (Set.Ioi 0) ∧
    IntegrableOn (fun r => ValuedLattice.rel ShiftValuedLattice.base (ShiftValuedLattice.shift r a)) (Set.Ioi 0) :=
  ⟨Integrable.mono' G.integrableShift (rel_shift_antitone a ShiftValuedLattice.baseLeShift).measurable.aestronglyMeasurable
      (ae_of_all _ fun _ => by
        simpa [abs_of_nonneg, ValuedLattice.rel_nonneg] using ValuedLattice.rel_mono_left h₂ _),
    Integrable.mono' F.integrablePt (rel_base_shift_antitone a).measurable.aestronglyMeasurable
      (ae_of_all _ fun r => by
        simpa [abs_of_nonneg, ValuedLattice.rel_nonneg] using
          ValuedLattice.rel_anti_right _ ((ShiftValuedLattice.shift r).monotone h₁))⟩
variable {L' : Type*} [Lattice L'] [ShiftValuedLattice L']
def mapChain (f : L → L') (hi : ∀ a b, f (a ⊓ b) = f a ⊓ f b) (hWitness : ∀ a, val (f a) = val a)
    (hs : ∀ s a, f (ShiftValuedLattice.shift s a) = ShiftValuedLattice.shift s (f a))
    (hb : f ShiftValuedLattice.base = ShiftValuedLattice.base)
    (F : ImportedChain L) : ImportedChain L' where
  pt := f F.pt
  chain s h := hs s F.pt ▸ inf_eq_left.1 (by rw [← hi, inf_eq_left.2 (F.chain s h)])
  integrableShift := by simpa only [← hb, ← hs, ValuedLattice.rel, ← hi, hWitness] using F.integrableShift
  integrablePt := by simpa only [← hb, ← hs, ValuedLattice.rel, ← hi, hWitness] using F.integrablePt
end ImportedChain

end AuxiliaryTheory
