/- Reading edition
Expresses the difference of squared distances between chains as an integral of valuation
differences of meets with shifted points, after proving the relevant integrability on
half-lines.
-/

module

public import P.Auxiliary.I.ImportedChainMetricSpace

@[expose] public section

open Filter Topology MeasureTheory Set
noncomputable section
namespace AuxiliaryTheory
namespace ImportedChain
open ShiftValuedLattice
variable {L : Type*} [Lattice L] [ShiftValuedLattice L]

private theorem integrableOn_shift_val_diff (F H : ImportedChain L) :
    IntegrableOn (fun β => val (ShiftValuedLattice.shift β F.pt) - val (H.pt ⊓ ShiftValuedLattice.shift β F.pt))
      (Iic 0) := by
  have h0 : IntegrableOn (shiftOverlap F H) (Ici 0) :=
    (integrableOn_Ici_iff_integrableOn_Ioi).2 (integrableOn_pair F H)
  have h1 := h0.comp_neg
  rw [Set.neg_Ici, neg_zero] at h1
  refine h1.congr_fun (fun β _ => ?_) measurableSet_Iic
  have e : ShiftValuedLattice.shift β (ShiftValuedLattice.shift (-β) H.pt) = H.pt := by
    simpa using shift_neg_shift2 (-β) H.pt
  simp only [shiftOverlap]
  rw [← rel_shift_shift β F.pt, e, ValuedLattice.rel, inf_comm]

private theorem integrableOn_Ioi_val_sub_inf_shift (F H : ImportedChain L) :
    IntegrableOn (fun β => val H.pt - val (H.pt ⊓ ShiftValuedLattice.shift β F.pt)) (Ioi 0) :=
  integrableOn_pair H F

theorem dist_sq_sub_eq_integral (F H H' : ImportedChain L) : (dist F H' ^ 2 - dist F H ^ 2) / 2 =
    ∫ β, (val (H.pt ⊓ ShiftValuedLattice.shift β F.pt) - val (H'.pt ⊓ ShiftValuedLattice.shift β F.pt) -
      if 0 < β then val H.pt - val H'.pt else 0) := by
  set k : ℝ → ℝ := fun β =>
      val (H.pt ⊓ ShiftValuedLattice.shift β F.pt) - val (H'.pt ⊓ ShiftValuedLattice.shift β F.pt) -
      if 0 < β then val H.pt - val H'.pt else 0 with hk
  have lo : EqOn k (fun β => (val (ShiftValuedLattice.shift β F.pt) - val (H'.pt ⊓ ShiftValuedLattice.shift β F.pt)) -
      (val (ShiftValuedLattice.shift β F.pt) - val (H.pt ⊓ ShiftValuedLattice.shift β F.pt))) (Iic 0) := by
    intro β hβ
    simp only [hk, ite_eq_right (not_lt.2 (mem_Iic.1 hβ))]
    ring
  have hi : EqOn k (fun β => (val H'.pt - val (H'.pt ⊓ ShiftValuedLattice.shift β F.pt)) -
      (val H.pt - val (H.pt ⊓ ShiftValuedLattice.shift β F.pt))) (Ioi 0) := by
    intro β hβ
    simp only [hk, ite_eq_left (mem_Ioi.1 hβ)]
    ring
  have iL := ((integrableOn_shift_val_diff F H').sub (integrableOn_shift_val_diff F H)).congr_fun lo.symm
    measurableSet_Iic
  have hSubCongr := ((integrableOn_Ioi_val_sub_inf_shift F H').sub (integrableOn_Ioi_val_sub_inf_shift F H)).congr_fun hi.symm
    measurableSet_Ioi
  rw [← intervalIntegral.integral_Iic_add_Ioi iL hSubCongr, setIntegral_congr_fun measurableSet_Iic lo,
    setIntegral_congr_fun measurableSet_Ioi hi,
    integral_sub (integrableOn_shift_val_diff F H') (integrableOn_shift_val_diff F H),
    integral_sub (integrableOn_Ioi_val_sub_inf_shift F H') (integrableOn_Ioi_val_sub_inf_shift F H)]
  have e := dist_sq_div_two_eq_integrals F H
  have e' := dist_sq_div_two_eq_integrals F H'
  linarith

end ImportedChain
end AuxiliaryTheory
