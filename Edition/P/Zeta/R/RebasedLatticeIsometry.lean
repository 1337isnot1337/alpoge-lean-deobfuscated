/- Reading edition
Rebases a measured shift lattice at a downward-closed level Λ. It proves that relations,
shifts and integrability transfer, builds an isometry between the old and rebased spaces,
and shows the rebased subobjects keep saturation and growth rate.
-/

module
public import P.Zeta.R.RebasedClosedLatticeTheory
public import P.Zeta.R.RebaseSaturationPreservation
public import P.Zeta.R.RebasedHeightFormula
import P.Auxiliary.S.ShiftCalculusOnClosedSubobjects
import P.Auxiliary.I.ImportedChainMetricSpace
import P.Auxiliary.L.LatticeOperationsOnSubmoduleSystems
import P.Auxiliary.P.PowersOfSubspacesRelativeDimension

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal

noncomputable section

namespace ZetaTheory.ScalarExtensionEquiv.LatticeRebase

open AuxiliaryTheory ZetaTheory.ScalarExtensionEquiv ZetaTheory.ScalarExtensionEquiv.Closed2

section Auxiliary34

variable {L : Type*} [Lattice L] [ShiftValuedLattice L]

theorem monotone_shift_of_le_shift2 {a : L} (ha : ∀ s, 0 ≤ s → a ≤ ShiftValuedLattice.shift s a) :
    Monotone fun r : ℝ => ShiftValuedLattice.shift r a := by
  intro r r' hr
  show ShiftValuedLattice.shift r a ≤ ShiftValuedLattice.shift r' a
  have e : ShiftValuedLattice.shift r' a = ShiftValuedLattice.shift r (ShiftValuedLattice.shift (r' - r) a) := by
    rw [← ShiftValuedLattice.shift_add, show r + (r' - r) = r' by ring]
  rw [e]
  exact (ShiftValuedLattice.shift r).monotone (ha _ (sub_nonneg.2 hr))

theorem integrableOn_rel_shift_base_of_le {p b c : L} {E : ℝ} (hb : ∀ s, 0 ≤ s → b ≤ ShiftValuedLattice.shift s b)
    (hcb : c ≤ ShiftValuedLattice.shift E b)
    (hi : IntegrableOn (fun r => ValuedLattice.rel (ShiftValuedLattice.shift E p) (ShiftValuedLattice.shift r c)) (Set.Ioi 0)) :
    IntegrableOn (fun r => ValuedLattice.rel p (ShiftValuedLattice.shift r b)) (Set.Ioi 0) := by
  refine MeasureTheory.Integrable.mono' hi ?_ (ae_of_all _ fun r => ?_)
  · have anti : Antitone fun r : ℝ => ValuedLattice.rel p (ShiftValuedLattice.shift r b) :=
      fun r r' hr => ValuedLattice.rel_anti_right p (monotone_shift_of_le_shift2 hb hr)
    exact anti.measurable.aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg (ValuedLattice.rel_nonneg _ _)]
    calc ValuedLattice.rel p (ShiftValuedLattice.shift r b)
        = ValuedLattice.rel (ShiftValuedLattice.shift E p) (ShiftValuedLattice.shift E (ShiftValuedLattice.shift r b)) :=
          (ShiftValuedLattice.rel_shift_shift E _ _).symm
      _ ≤ ValuedLattice.rel (ShiftValuedLattice.shift E p) (ShiftValuedLattice.shift r c) := by
          refine ValuedLattice.rel_anti_right _ ?_
          rw [ShiftValuedLattice.shift_comm]
          exact (ShiftValuedLattice.shift r).monotone hcb

theorem integrableOn_rel_shift_point_of_le {p b c : L} {E : ℝ} (hp : ∀ s, 0 ≤ s → p ≤ ShiftValuedLattice.shift s p)
    (hbc : b ≤ ShiftValuedLattice.shift E c)
    (hi : IntegrableOn (fun r => ValuedLattice.rel c (ShiftValuedLattice.shift r (ShiftValuedLattice.shift (-E) p))) (Set.Ioi 0)) :
    IntegrableOn (fun r => ValuedLattice.rel b (ShiftValuedLattice.shift r p)) (Set.Ioi 0) := by
  refine MeasureTheory.Integrable.mono' hi ?_ (ae_of_all _ fun r => ?_)
  · have anti : Antitone fun r : ℝ => ValuedLattice.rel b (ShiftValuedLattice.shift r p) :=
      fun r r' hr => ValuedLattice.rel_anti_right b (monotone_shift_of_le_shift2 hp hr)
    exact anti.measurable.aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg (ValuedLattice.rel_nonneg _ _)]
    calc ValuedLattice.rel b (ShiftValuedLattice.shift r p) ≤ ValuedLattice.rel (ShiftValuedLattice.shift E c) (ShiftValuedLattice.shift r p) :=
          ValuedLattice.rel_mono_left hbc _
      _ = ValuedLattice.rel (ShiftValuedLattice.shift (-E) (ShiftValuedLattice.shift E c)) (ShiftValuedLattice.shift (-E) (ShiftValuedLattice.shift r p)) :=
          (ShiftValuedLattice.rel_shift_shift (-E) _ _).symm
      _ = ValuedLattice.rel c (ShiftValuedLattice.shift r (ShiftValuedLattice.shift (-E) p)) := by
          rw [ShiftValuedLattice.shift_neg_shift2, ShiftValuedLattice.shift_comm]

end Auxiliary34

variable {T : Closed2} {Λ : T.Sub Unit}

theorem base_pow_mem_closed : T.o ∈ T.C Unit := by
  have h := T.closure3 Unit (T.base_mem_closed Unit)
  rwa [AuxiliaryTheory.Closed2.pow_unit] at h

theorem shift_val_eq_tensorPow_neg (E : ℝ) (A : T.L Unit) : (T.shift E Unit A).1 = T.scale2 (-E) A.1 := by
  rw [T.tensorPowEqShift (-E) A, neg_neg]

theorem rel_rebase_eq (h : IsBoundedLattice T Λ) (a b : T.L Unit) :
    ValuedLattice.rel (L := ↥((T.absorb_shift Λ h).L Unit)) a b = ValuedLattice.rel a b := by
  have e1 := MeasuredLattice.rel_eq_ofReal (N := (T.absorb_shift Λ h).toMeasuredLattice) (ι := Unit) a b
  have e2 := MeasuredLattice.rel_eq_ofReal (N := T.toMeasuredLattice) (ι := Unit) a b
  exact (ENNReal.ofReal_eq_ofReal_iff (ValuedLattice.rel_nonneg _ _) (ValuedLattice.rel_nonneg _ _)).mp (e1.symm.trans e2)

theorem shift_rebase_eq (h : IsBoundedLattice T Λ) (r : ℝ) (b : T.L Unit) :
    ShiftValuedLattice.shift (L := ↥(T.L Unit)) r b = ShiftValuedLattice.shift (L := ↥((T.absorb_shift Λ h).L Unit)) r b :=
  (@id (ShiftValuedLattice.shift (L := ↥(T.L Unit)) r b = T.shift r Unit b) rfl).trans
    (@id (ShiftValuedLattice.shift (L := ↥((T.absorb_shift Λ h).L Unit)) r b = T.shift r Unit b) rfl).symm

theorem rel_shift_rebase_eq (h : IsBoundedLattice T Λ) (a b : T.L Unit) (r : ℝ) :
    ValuedLattice.rel (L := ↥(T.L Unit)) a (ShiftValuedLattice.shift (L := ↥(T.L Unit)) r b) =
      ValuedLattice.rel (L := ↥((T.absorb_shift Λ h).L Unit)) a (ShiftValuedLattice.shift (L := ↥((T.absorb_shift Λ h).L Unit)) r b) :=
  (congrArg (ValuedLattice.rel (L := ↥(T.L Unit)) a) (shift_rebase_eq h r b)).trans
    (rel_rebase_eq h a (ShiftValuedLattice.shift (L := ↥((T.absorb_shift Λ h).L Unit)) r b)).symm

theorem pow_le_shift_base_pow (h : IsBoundedLattice T Λ) {E : ℝ} (hb : T.Bounded2 Λ E) :
    (⟨Λ.pow Unit, pow_mem_lattice h Unit⟩ : T.L Unit) ≤ T.shift E Unit ⟨T.o.pow Unit, T.base_mem_closed Unit⟩ := by
  show Λ.pow Unit ≤ (T.shift E Unit ⟨T.o.pow Unit, T.base_mem_closed Unit⟩).1
  rw [shift_val_eq_tensorPow_neg]
  show Λ.pow Unit ≤ T.scale2 (-E) (T.o.pow Unit)
  rw [AuxiliaryTheory.Closed2.pow_unit, AuxiliaryTheory.Closed2.pow_unit]
  exact hb.2

theorem base_pow_le_shift_pow (h : IsBoundedLattice T Λ) {E : ℝ} (hb : T.Bounded2 Λ E) :
    (⟨T.o.pow Unit, T.base_mem_closed Unit⟩ : T.L Unit) ≤ T.shift E Unit ⟨Λ.pow Unit, pow_mem_lattice h Unit⟩ := by
  show T.o.pow Unit ≤ (T.shift E Unit ⟨Λ.pow Unit, pow_mem_lattice h Unit⟩).1
  rw [shift_val_eq_tensorPow_neg]
  show T.o.pow Unit ≤ T.scale2 (-E) (Λ.pow Unit)
  rw [AuxiliaryTheory.Closed2.pow_unit, AuxiliaryTheory.Closed2.pow_unit]
  have hOMem3 : T.o ∈ T.C Unit := base_pow_mem_closed
  have hLambdaMem : Λ ∈ T.C Unit := T.closure3 Unit h.1
  have e : T.scale2 (-E) (T.scale2 E T.o) = T.o := by
    rw [← AuxiliaryTheory.Closed2.shift_add5 _ _ hOMem3, neg_add_cancel, AuxiliaryTheory.Closed2.shift_zero hOMem3]
  calc T.o = T.scale2 (-E) (T.scale2 E T.o) := e.symm
    _ ≤ T.scale2 (-E) Λ := (AuxiliaryTheory.Closed2.shift_le_shift_iff (-E) (T.tensorPow_mem E _ hOMem3) hLambdaMem).mpr hb.1

end ZetaTheory.ScalarExtensionEquiv.LatticeRebase

namespace ZetaTheory.ScalarExtensionEquiv.Closed2

open AuxiliaryTheory ZetaTheory.ScalarExtensionEquiv.LatticeRebase

variable {T : Closed2} {Λ : T.Sub Unit} {ι : Type} [Fintype ι]

def rowSchedule (h : IsBoundedLattice T Λ) : ℝ := max 0 h.2.choose

theorem boundShift_nonneg (h : IsBoundedLattice T Λ) : 0 ≤ rowSchedule h := le_max_left _ _

theorem bounded_boundShift (h : IsBoundedLattice T Λ) : T.Bounded2 Λ (rowSchedule h) := by
  have hOMem3 : T.o ∈ T.C Unit := base_pow_mem_closed
  obtain ⟨h1, h2⟩ := h.2.choose_spec
  exact And.intro ((AuxiliaryTheory.Closed2.shift_antitone (le_max_right 0 _) hOMem3).trans h1)
    (h2.trans (AuxiliaryTheory.Closed2.shift_antitone (neg_le_neg (le_max_right 0 _)) hOMem3))

theorem integrableOn_pair_of_rebased (h : IsBoundedLattice T Λ) (x : (T.absorb_shift Λ h).toMeasuredLattice.X) :
    IntegrableOn (fun r => ValuedLattice.rel (⟨x.pt.1, x.pt.2⟩ : T.L Unit)
      (ShiftValuedLattice.shift r (ShiftValuedLattice.base : T.L Unit))) (Set.Ioi 0) ∧
    IntegrableOn (fun r => ValuedLattice.rel (ShiftValuedLattice.base : T.L Unit)
      (ShiftValuedLattice.shift r (⟨x.pt.1, x.pt.2⟩ : T.L Unit))) (Set.Ioi 0) := by
  have hb := bounded_boundShift h
  constructor
  · refine integrableOn_rel_shift_base_of_le (E := rowSchedule h) (c := (ShiftValuedLattice.base : (T.absorb_shift Λ h).L Unit))
      (fun s hs => ShiftValuedLattice.baseLeShift s hs) (pow_le_shift_base_pow h hb) ?_
    exact (ImportedChain.integrable_shift_pt (rowSchedule h) x).1.congr_fun (by intro r _; exact rel_rebase_eq h _ _) measurableSet_Ioi
  · refine integrableOn_rel_shift_point_of_le (E := rowSchedule h) (c := (ShiftValuedLattice.base : (T.absorb_shift Λ h).L Unit))
      (fun s hs => x.chain s hs) (base_pow_le_shift_pow h hb) ?_
    exact (ImportedChain.integrable_shift_pt (-rowSchedule h) x).2.congr_fun (by intro r _; exact rel_rebase_eq h _ _) measurableSet_Ioi

theorem integrable_on_rel_shift_base_both (h : IsBoundedLattice T Λ) (x : T.toMeasuredLattice.X) :
    IntegrableOn (fun r => ValuedLattice.rel (⟨x.pt.1, x.pt.2⟩ : (T.absorb_shift Λ h).L Unit)
      (ShiftValuedLattice.shift r (ShiftValuedLattice.base : (T.absorb_shift Λ h).L Unit))) (Set.Ioi 0) ∧
    IntegrableOn (fun r => ValuedLattice.rel (ShiftValuedLattice.base : (T.absorb_shift Λ h).L Unit)
      (ShiftValuedLattice.shift r (⟨x.pt.1, x.pt.2⟩ : (T.absorb_shift Λ h).L Unit))) (Set.Ioi 0) := by
  have hb := bounded_boundShift h
  constructor
  · refine integrableOn_rel_shift_base_of_le (E := rowSchedule h) (c := (ShiftValuedLattice.base : T.L Unit))
      (fun s hs => ShiftValuedLattice.baseLeShift s hs) (base_pow_le_shift_pow h hb) ?_
    exact (ImportedChain.integrable_shift_pt (rowSchedule h) x).1.congr_fun (by intro r _; exact (rel_rebase_eq h _ _).symm)
      measurableSet_Ioi
  · refine integrableOn_rel_shift_point_of_le (E := rowSchedule h) (c := (ShiftValuedLattice.base : T.L Unit))
      (fun s hs => x.chain s hs) (pow_le_shift_base_pow h hb) ?_
    exact (ImportedChain.integrable_shift_pt (-rowSchedule h) x).2.congr_fun (by intro r _; exact (rel_rebase_eq h _ _).symm)
      measurableSet_Ioi

def fromRebased (h : IsBoundedLattice T Λ) (x : (T.absorb_shift Λ h).toMeasuredLattice.X) : T.toMeasuredLattice.X :=
  ⟨⟨x.pt.1, x.pt.2⟩, x.chain, (integrableOn_pair_of_rebased h x).1, (integrableOn_pair_of_rebased h x).2⟩

def toRebased (h : IsBoundedLattice T Λ) (x : T.toMeasuredLattice.X) : (T.absorb_shift Λ h).toMeasuredLattice.X :=
  ⟨⟨x.pt.1, x.pt.2⟩, x.chain, (integrable_on_rel_shift_base_both h x).1, (integrable_on_rel_shift_base_both h x).2⟩

theorem isometry_fromRebased (h : IsBoundedLattice T Λ) : Isometry (fromRebased h) := by
  refine Isometry.of_dist_eq fun x y => ?_
  have key : ∀ (u v : (T.absorb_shift Λ h).toMeasuredLattice.X) (r : ℝ),
      ImportedChain.shiftOverlap (fromRebased h u) (fromRebased h v) r = ImportedChain.shiftOverlap u v r := fun u v r =>
    calc ImportedChain.shiftOverlap (fromRebased h u) (fromRebased h v) r
        = ValuedLattice.rel (L := ↥(T.L Unit)) (⟨u.pt.1, u.pt.2⟩ : T.L Unit)
            (ShiftValuedLattice.shift (L := ↥(T.L Unit)) r (⟨v.pt.1, v.pt.2⟩ : T.L Unit)) := rfl
      _ = ValuedLattice.rel (L := ↥((T.absorb_shift Λ h).L Unit)) (⟨u.pt.1, u.pt.2⟩ : T.L Unit)
            (ShiftValuedLattice.shift (L := ↥((T.absorb_shift Λ h).L Unit)) r (⟨v.pt.1, v.pt.2⟩ : T.L Unit)) :=
          rel_shift_rebase_eq h _ _ r
      _ = ImportedChain.shiftOverlap u v r := rfl
  rw [ImportedChain.dist_eq_sqrt_shiftOverlap, ImportedChain.dist_eq_sqrt_shiftOverlap]
  simp only [key]

theorem fromRebased_pt_val (h : IsBoundedLattice T Λ) (x : (T.absorb_shift Λ h).toMeasuredLattice.X) : (fromRebased h x).pt.1 = x.pt.1 :=
  congrArg Subtype.val (@id ((fromRebased h x).pt = (⟨x.pt.1, x.pt.2⟩ : T.L Unit)) rfl)

theorem toRebased_pt_val (h : IsBoundedLattice T Λ) (x : T.toMeasuredLattice.X) : (toRebased h x).pt.1 = x.pt.1 :=
  congrArg Subtype.val (@id ((toRebased h x).pt = (⟨x.pt.1, x.pt.2⟩ : (T.absorb_shift Λ h).L Unit)) rfl)

theorem toRebased_fromRebased (h : IsBoundedLattice T Λ) (x : (T.absorb_shift Λ h).toMeasuredLattice.X) : toRebased h (fromRebased h x) = x :=
  ImportedChain.ext (Subtype.ext ((toRebased_pt_val h (fromRebased h x)).trans (fromRebased_pt_val h x)))

theorem fromRebased_toRebased (h : IsBoundedLattice T Λ) (x : T.toMeasuredLattice.X) : fromRebased h (toRebased h x) = x :=
  ImportedChain.ext (Subtype.ext ((fromRebased_pt_val h (toRebased h x)).trans (toRebased_pt_val h x)))

def translateWitt (h : IsBoundedLattice T Λ) : (T.absorb_shift Λ h).toMeasuredLattice.X ≃ᵢ T.toMeasuredLattice.X where
  toFun := fromRebased h
  invFun := toRebased h
  left_inv := toRebased_fromRebased h
  right_inv := fromRebased_toRebased h
  isometry_toFun := isometry_fromRebased h

@[simp] theorem rebaseIsometry_apply_pt (h : IsBoundedLattice T Λ) (x : (T.absorb_shift Λ h).toMeasuredLattice.X) : (translateWitt h x).pt.1 = x.pt.1 :=
  congrArg Subtype.val (@id ((translateWitt h x).pt = (⟨x.pt.1, x.pt.2⟩ : T.L Unit)) rfl)

@[simp] theorem rebaseIsometry_symm_apply_pt (h : IsBoundedLattice T Λ) (x : T.toMeasuredLattice.X) : ((translateWitt h).symm x).pt.1 = x.pt.1 :=
  congrArg Subtype.val (@id (((translateWitt h).symm x).pt = (⟨x.pt.1, x.pt.2⟩ : (T.absorb_shift Λ h).L Unit)) rfl)

theorem rebaseIsometry_base_pt (h : IsBoundedLattice T Λ) : (translateWitt h ImportedChain.o).pt.1 = Λ :=
  (rebaseIsometry_apply_pt h ImportedChain.o).trans (AuxiliaryTheory.Closed2.pow_unit Λ)

def rebaseSub (h : IsBoundedLattice T Λ) (S : T.Sub ι) : T.Sub ι := Λ.pow ι ⊓ T.scale2 (-rowSchedule h) S

theorem inf_shift_eq_rebaseSub_of_le (h : IsBoundedLattice T Λ) {S : T.Sub ι} (hS : T.isIntegralSaturated S) {E : ℝ} (hE : rowSchedule h ≤ E) :
    Λ.pow ι ⊓ T.scale2 (-E) S = rebaseSub h S := by
  have hSC : S ∈ T.C ι := hS.1
  have hOMem3 : T.o.pow ι ∈ T.C ι := T.closure3 ι (T.base_mem_closed ι)
  have hle : Λ.pow ι ≤ T.scale2 (-rowSchedule h) (T.o.pow ι) := by
    rw [AuxiliaryTheory.Closed2.shift_pow _ base_pow_mem_closed]
    exact AuxiliaryTheory.SubmoduleModel.Sub.pow_mono (bounded_boundShift h).2
  have key : T.scale2 (-E) S ⊓ T.scale2 (-rowSchedule h) (T.o.pow ι) = T.scale2 (-rowSchedule h) S := by
    have e := congrArg (T.scale2 (-E)) (hS.2.2 (E - rowSchedule h) (sub_nonneg.2 hE))
    rw [AuxiliaryTheory.Closed2.shift_inf _ hSC (T.tensorPow_mem _ _ hOMem3), ← AuxiliaryTheory.Closed2.shift_add5 _ _ hOMem3, ← AuxiliaryTheory.Closed2.shift_add5 _ _ hSC,
      show -E + (E - rowSchedule h) = -rowSchedule h by ring] at e
    exact e
  unfold rebaseSub
  calc Λ.pow ι ⊓ T.scale2 (-E) S = (Λ.pow ι ⊓ T.scale2 (-rowSchedule h) (T.o.pow ι)) ⊓ T.scale2 (-E) S := by
        rw [inf_eq_left.2 hle]
    _ = Λ.pow ι ⊓ (T.scale2 (-E) S ⊓ T.scale2 (-rowSchedule h) (T.o.pow ι)) := by
        rw [inf_assoc, inf_comm (T.scale2 (-rowSchedule h) (T.o.pow ι))]
    _ = Λ.pow ι ⊓ T.scale2 (-rowSchedule h) S := by rw [key]

theorem rebaseSub_mono (h : IsBoundedLattice T Λ) {S S' : T.Sub ι} (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) (hle : S ≤ S') :
    rebaseSub h S ≤ rebaseSub h S' := by
  exact inf_le_inf_left _ ((AuxiliaryTheory.Closed2.shift_le_shift_iff _ hS hS').mpr hle)

theorem saturated_rebaseSub_and_growthRate (h : IsBoundedLattice T Λ) {S : T.Sub ι} (hS : T.isIntegralSaturated S) :
    (T.absorb_shift Λ h).isIntegralSaturated (rebaseSub (T := T) h S) ∧ (T.absorb_shift Λ h).growthRate (rebaseSub (T := T) h S) = T.growthRate S := by
  exact saturated_inf_shift_and_growthRate h (boundShift_nonneg h) (bounded_boundShift h) hS

theorem heightAt_rebaseSub (h : IsBoundedLattice T Λ) {S : T.Sub ι} (hS : T.isIntegralSaturated S) {n : T.Sub Unit} (hn : n ∈ T.L Unit) :
    (T.absorb_shift Λ h).heightAt (rebaseSub (T := T) h S) n = T.heightAt S n - T.heightAt S Λ := by
  exact heightAt_inf_shift_eq_sub h (boundShift_nonneg h) (bounded_boundShift h) hS hn

theorem rebaseSub_blockSum (h : IsBoundedLattice T Λ) {κ : Type} [Fintype κ] {S : T.Sub ι} {S' : T.Sub κ} (hS : T.isIntegralSaturated S)
    (hS' : T.isIntegralSaturated S') : rebaseSub h (S.blockSum S') = (rebaseSub h S).blockSum (rebaseSub h S') := by
  unfold rebaseSub
  rw [AuxiliaryTheory.Closed2.shift_blockSum _ hS.1 hS'.1, AuxiliaryTheory.SubmoduleModel.Sub.pow_sum_eq_block_sum, AuxiliaryTheory.SubmoduleModel.Sub.prod_inf_prod]

end ZetaTheory.ScalarExtensionEquiv.Closed2
