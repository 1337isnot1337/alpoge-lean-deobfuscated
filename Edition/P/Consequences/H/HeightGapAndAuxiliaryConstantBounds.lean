/- Reading edition
Combines a counting estimate with a height gap implication, proves positivity of the
resulting auxiliary constant, and applies two further conditional deductions.
-/

module
public import P.Consequences.E.EffectiveFermatOverNumberFields
public import P.Consequences.P.PrimeSupportCoverHeightBound
public import P.Consequences.H.HeightInvarianceByLogHeightScaling

@[expose] public section

namespace ArithmeticResults

open StatementData

theorem height_gap_of_specialized_count (hN : BoundedHeightCountHolds) (hG : LehmerFromNorthcott) :
    LehmerBoundHolds :=
  hG _ hN

theorem fourth_aux_const_pos (B : ℕ → ℕ → ℕ) (d : ℕ) : 0 < lehmerConst B d :=
  Nat.mul_pos d.succ_pos (Nat.succ_pos _)

theorem height_gap_consequence_with_aux_bound (hN : BoundedHeightCountHolds) (hG : LehmerFromNorthcott)
    (hF : GeneratedFermatFromInputs) (hD : GeneralizedFromGenerated) :
    GeneralizedFermatFromBounds := fun A C hA hC ↦
  hD _ height_invariant_under_extension (hF A C _ (fourth_aux_const_pos _) prime_support_cover_height_bound hC
    (height_gap_of_specialized_count hN hG) hA)

theorem height_gap_consequence_of_aux_data (hN : BoundedHeightCountHolds) (hG : LehmerFromNorthcott)
    (hF : GeneratedFermatFromInputs) (hD : FermatFromGenerated) : FermatExponentFromBounds :=
  fun A C hA hC ↦ hD _ (hF A C _ (fourth_aux_const_pos _) prime_support_cover_height_bound hC
    (height_gap_of_specialized_count hN hG) hA)

end ArithmeticResults
