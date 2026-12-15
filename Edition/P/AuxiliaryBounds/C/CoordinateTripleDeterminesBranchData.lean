/- Reading edition
Defines a coordinate triple map into residue rings, proves it is localized, bounds the
level modulus below by two, and shows certificate data are determined by this triple.
-/

module
public import P.AuxiliaryBounds.I.IdealCosetBranchCertificates
import P.AuxiliaryBounds.P.PrimeReductionAndWeightedBounds
import P.PrimeCoordinates.I.IndependentModularCoordinateShears
import P.PrimeCoordinates.L.LocalConfigurationsAndEventProbabilities

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.PrimeCoordinates.Locality MetricCone ZeroEstimates.Field

namespace CoordinateTriples

theorem digit_index_ne_of_level_ne2 {a b l l' : ℕ} (h : l ≠ l') : digitIndex a l ≠ digitIndex b l' := by
  intro e
  have := congrArg Prod.snd e
  simp [digitIndex] at this
  exact h this

def degree_blockSum_ge (Y M : ℕ) : SampleDomain → ZMod Y × ZMod M × ZMod M := pair2 (coord2 Y 0) (pair2 (coord2 M 1) (coord2 M 2))

theorem loc_coordinate_triple (Y M : ℕ) : Loc (degree_blockSum_ge Y M) :=
  Loc.pair2 ⟨_, FiniteProbability.coord_dependsOn_singleton Y 0⟩ (Loc.pair2 ⟨_, FiniteProbability.coord_dependsOn_singleton M 1⟩ ⟨_, FiniteProbability.coord_dependsOn_singleton M 2⟩)

theorem two_le_level_modulus {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : Setup2 L) {Y N' : ℕ}
    (hY : 2 ≤ Y) (hN : 2 ≤ N') : 2 ≤ w.cosetFiberSize Y N' := by
  obtain ⟨k, hk⟩ : ∃ k, Fintype.card w.D = k + 1 := ⟨Fintype.card w.D - 1, by have := w.card_slotIndex; omega⟩
  unfold Setup2.cosetFiberSize
  rw [hk, pow_succ, mul_comm ((Y * N') ^ k) (Y * N'), mul_assoc, Nat.mul_div_cancel_left _ (by omega : 0 < Y)]
  have : 1 ≤ (Y * N') ^ k := Nat.one_le_pow _ _ (by positivity)
  nlinarith

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : Setup2 L} {ω : PrimeWeights2} {Y : ℕ} {ζ : ℝ}

theorem u_determined_by_coordinate_triple (T : w.BranchCertificate ω Y ζ) (β : L ≃ₐ[ℚ] L) (N' : ℕ) [NeZero Y] [NeZero N'] :
    determinedBy (T.U β N') (degree_blockSum_ge Y (w.cosetFiberSize Y N')) := by
  intro o o' h
  have h0 : coord2 Y 0 o = coord2 Y 0 o' := congrArg Prod.fst h
  have h1 : coord2 (w.cosetFiberSize Y N') 1 o = coord2 (w.cosetFiberSize Y N') 1 o' := congrArg (fun x => x.2.1) h
  simp only [Setup2.BranchCertificate.U, Setup2.BranchCertificate.firstBranchVector, Setup2.galoisIntegerLift, h0, h1]

theorem u_alt_determined_by_coordinate_triple (T : w.BranchCertificate ω Y ζ) (β : L ≃ₐ[ℚ] L) (N' : ℕ) [NeZero Y] [NeZero N'] :
    determinedBy (T.U' β N') (degree_blockSum_ge Y (w.cosetFiberSize Y N')) := by
  intro o o' h
  have h0 : coord2 Y 0 o = coord2 Y 0 o' := congrArg Prod.fst h
  have h2 : coord2 (w.cosetFiberSize Y N') 2 o = coord2 (w.cosetFiberSize Y N') 2 o' := congrArg (fun x => x.2.2) h
  simp only [Setup2.BranchCertificate.U', Setup2.BranchCertificate.secondBranchVector, Setup2.galoisIntegerLift, h0, h2]

theorem branch_determined_by_coordinate_triple (T : w.BranchCertificate ω Y ζ) (β : L ≃ₐ[ℚ] L) (N' : ℕ) [NeZero Y] [NeZero N'] (l : Bool × 𝓞 L) :
    determinedBy (T.integerBranchValue β N' l) (degree_blockSum_ge Y (w.cosetFiberSize Y N')) := by
  intro o o' h
  have hU := u_determined_by_coordinate_triple T β N' o o' h
  have hU' := u_alt_determined_by_coordinate_triple T β N' o o' h
  have hFrameVariableEq : T.scaledDifferenceQuotient β N' o = T.scaledDifferenceQuotient β N' o' := by
    unfold Setup2.BranchCertificate.scaledDifferenceQuotient
    rw [hU, hU']
  simp only [Setup2.BranchCertificate.integerBranchValue, Setup2.BranchCertificate.affineBranchValue, hU, hU', hFrameVariableEq]

end CoordinateTriples

end ZeroEstimates.Field.Quantitative2
