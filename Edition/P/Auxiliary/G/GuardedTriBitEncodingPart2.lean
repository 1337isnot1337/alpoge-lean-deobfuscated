/- Reading edition
Defines three-bit field tuples with validity and activity guards, decoding into Boolean
choices, and expresses guarded phi factors as weighted sums over valid tri-bit encodings.
-/

module
public import P.Auxiliary.P.PermutationExpansionContractionFrameworkPart2

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.DecodeBudget.SquareStep
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Comp (DependsOnOneCoord binaryEncode binaryDecode binaryEncode_binaryDecode binaryEncode_lt_two_pow binaryEncode_injective binaryEncode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

abbrev TriBits := Bool ⊕ Unit → F

private def tripleEquivTriBits : F × F × F ≃ TriBits where
  toFun x := Sum.elim (fun c => cond c x.2.1 x.1) fun _ => x.2.2
  invFun b := (b (.inl false), b (.inl true), b (.inr ()))
  left_inv _ := rfl
  right_inv b := by
    funext c
    rcases c with (_ | _) | _ <;> rfl

def centeredMatrixOfCode (b : TriBits) : Bool ⊕ Bool :=
  if b (.inl false) = 1 then .inr false else if b (.inl true) = 1 then .inr true else .inl (b (.inr ()) = 1)
def valid (b : TriBits) : Prop :=
  (b (.inl false) = 1 → b (.inl true) = 0 ∧ b (.inr ()) = 0) ∧ (b (.inl true) = 1 → b (.inr ()) = 0)
def isValidAct (act : Prop) (b : TriBits) : Prop := (act → valid b) ∧ (¬ act → b = 0)

lemma sum_two {K : Type} [AddCommMonoid K] (f : F → K) : ∑ t, f t = f 0 + f 1 := by
  exact Fin.sum_univ_two f
lemma sum_triBits {K : Type} [AddCommMonoid K] (f : TriBits → K) :
    ∑ b, f b = ∑ u : F, ∑ v : F, ∑ w : F, f (Sum.elim (fun c => cond c v u) fun _ => w) := by
  rw [← (tripleEquivTriBits.sum_comp f)]
  simp only [Fintype.sum_prod_type]
  rfl

variable (ψ : Bool ⊕ Bool → LaurentPoly) (act : Prop)
def guardedPhi (s : TriState) : LaurentPoly :=
  if act then s.elim (ψ (.inl false) + ψ (.inl true)) fun b => ψ (.inr b) else indicator2 (s = none)
def stageCost (b : TriBits) : LaurentPoly := indicator2 (isValidAct act b) * if act then ψ (centeredMatrixOfCode b) else 1

variable {ψ act}
lemma guardedPhi_reduces {D i : ℕ} {p : GadgetParams} {I : Prop}
    (h : IsSplitGadget D i p I fun s => s.elim (ψ (.inl false) + ψ (.inl true)) fun b => ψ (.inr b)) :
    IsSplitGadget D i p (act → I) (guardedPhi ψ act) := by
  by_cases ha : act
  · have e : (act → I) = I := propext ⟨fun f => f ha, fun x _ => x⟩
    have g : guardedPhi ψ act = fun s => s.elim (ψ (.inl false) + ψ (.inl true)) fun b => ψ (.inr b) := by
      funext s; simp [guardedPhi, ha]
    rw [e, g]; exact h
  · have e : (act → I) = True := propext ⟨fun _ => trivial, fun _ x => absurd x ha⟩
    have g : guardedPhi ψ act = fun s => indicator2 (s = none) := by
      funext s; simp [guardedPhi, ha]
    rw [e, g]; exact IsSplitGadget.trivial_extension2 p

lemma guardedPhi_eq_sum (s : TriState) :
    guardedPhi ψ act s = ∑ b : TriBits, indicator2 (∀ c, b (.inl c) = indicator2 (s = some c)) * stageCost ψ act b := by
  rw [sum_triBits]
  by_cases ha : act <;> rcases s with _ | _ | _ <;>
    simp [sum_two, guardedPhi, stageCost, isValidAct, valid, centeredMatrixOfCode, indicator2, ha, Bool.forall_bool, funext_iff, Sum.forall]

lemma weight_zero_of_both {b : TriBits} (h0 : b (.inl false) = 1) (h1 : b (.inl true) = 1) : stageCost ψ act b = 0 := by
  have hn : ¬ isValidAct act b := by
    rintro ⟨hLeft, hz⟩
    by_cases ha : act
    · have h' := ((hLeft ha).1 h0).1
      rw [h1] at h'
      exact one_ne_zero h'
    · have h' := congrFun (hz ha) (.inl false)
      rw [h0] at h'
      exact one_ne_zero h'
  simp [stageCost, bool_indicator_of_false hn]

lemma flag_of_isRight {b : TriBits} (h : (centeredMatrixOfCode b).isRight) : b (.inl false) = 1 ∨ b (.inl true) = 1 := by
  unfold centeredMatrixOfCode at h
  split_ifs at h with h1 h2 <;> simp_all

end
end AuxiliaryTheory.SignedSumProduct.DecodeBudget.SquareStep
