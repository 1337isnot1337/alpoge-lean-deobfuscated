/- Reading edition
For integrable lattice chains F, H and H′, write (dist(F,H′)² − dist(F,H)²)/2 as
the integral over β of val(H.pt ⊓ shift β F.pt) − val(H′.pt ⊓ shift β F.pt),
subtracting val(H.pt) − val(H′.pt) when β > 0.
-/

module

public import P.Auxiliary.I.ImportedChainMetricAndShiftIdentities

@[expose] public section

open Filter Topology MeasureTheory Set
noncomputable section
namespace AuxiliaryTheory
namespace IntegrableChain
open ShiftValuedLattice
variable {L : Type*} [Lattice L] [ShiftValuedLattice L]

private theorem integrableOn_shift_val_diff (F H : IntegrableChain L) :
    IntegrableOn (fun β => val (ShiftValuedLattice.shift β F.pt) - val (H.pt ⊓ ShiftValuedLattice.shift β F.pt)) (Iic 0) := by
  have h : IntegrableOn (shiftExcess F H) (Ioi (-0)) := by rw [neg_zero]; exact integrableOn_pair F H
  refine (integrableOn_Iic_iff_integrableOn_Iio).2 (h.comp_neg_Iio.congr_fun (fun β _ => ?_) measurableSet_Iio)
  have back : ShiftValuedLattice.shift β (ShiftValuedLattice.shift (-β) H.pt) = H.pt := by
    rw [← shift_add, add_neg_cancel, shift_zero2]
  dsimp only
  rw [shiftExcess, ← rel_shift_shift β, back, ValuedLattice.rel, inf_comm]

theorem dist_sq_sub_eq_integral (F H H' : IntegrableChain L) : (dist F H' ^ 2 - dist F H ^ 2) / 2 =
    ∫ β, (val (H.pt ⊓ ShiftValuedLattice.shift β F.pt) - val (H'.pt ⊓ ShiftValuedLattice.shift β F.pt) -
      if 0 < β then val H.pt - val H'.pt else 0) := by
  have high : ∀ H : IntegrableChain L, IntegrableOn (fun β => val H.pt - val (H.pt ⊓ ShiftValuedLattice.shift β F.pt)) (Ioi 0) :=
    fun H => integrableOn_pair H F
  have e₁ : EqOn (fun β => (val (ShiftValuedLattice.shift β F.pt) - val (H'.pt ⊓ ShiftValuedLattice.shift β F.pt)) -
      (val (ShiftValuedLattice.shift β F.pt) - val (H.pt ⊓ ShiftValuedLattice.shift β F.pt)))
      (fun β => val (H.pt ⊓ ShiftValuedLattice.shift β F.pt) - val (H'.pt ⊓ ShiftValuedLattice.shift β F.pt) -
        if 0 < β then val H.pt - val H'.pt else 0) (Iic 0) := fun β hβ => by
    simp only [ite_eq_right (not_lt.2 (mem_Iic.1 hβ))]
    ring
  have e₂ : EqOn (fun β => (val H'.pt - val (H'.pt ⊓ ShiftValuedLattice.shift β F.pt)) -
      (val H.pt - val (H.pt ⊓ ShiftValuedLattice.shift β F.pt)))
      (fun β => val (H.pt ⊓ ShiftValuedLattice.shift β F.pt) - val (H'.pt ⊓ ShiftValuedLattice.shift β F.pt) -
        if 0 < β then val H.pt - val H'.pt else 0) (Ioi 0) := fun β hβ => by
    simp only [ite_eq_left (mem_Ioi.1 hβ)]
    ring
  rw [← intervalIntegral.integral_Iic_add_Ioi
      (((integrableOn_shift_val_diff F H').sub (integrableOn_shift_val_diff F H)).congr_fun e₁ measurableSet_Iic)
      (((high H').sub (high H)).congr_fun e₂ measurableSet_Ioi),
    ← setIntegral_congr_fun measurableSet_Iic e₁, ← setIntegral_congr_fun measurableSet_Ioi e₂,
    integral_sub (integrableOn_shift_val_diff F H') (integrableOn_shift_val_diff F H), integral_sub (high H') (high H), sub_div,
    dist_sq_div_two_eq_integrals, dist_sq_div_two_eq_integrals]
  ring

end IntegrableChain
end AuxiliaryTheory
