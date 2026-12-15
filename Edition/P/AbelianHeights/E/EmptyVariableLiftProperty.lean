/- Reading edition
Shows that with no variables, positive-degree homogeneous pieces vanish, so the
power-annihilation lifting property holds trivially for quotient tensor modules.
-/

module
public import P.AbelianHeights.T.TwistedCechLiftStatements

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.AlgebraicTools

open MvPolynomial TensorProduct

variable {ι B : Type*} [IsEmpty ι] [CommRing B] {m : ℕ}

private lemma eq_zero_homogeneous_no_vars (hm : 1 ≤ m) {p : MvPolynomial ι B}
    (hp : p ∈ homogeneousSubmodule ι B m) : p = 0 := by
  refine MvPolynomial.ext _ _ fun s => ?_
  rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  by_contra h
  have hs := (mem_homogeneousSubmodule _ _).mp hp h
  rw [Subsingleton.elim s 0, map_zero] at hs
  omega

private lemma degreePiece_eq_zero_no_vars {𝔞 : Ideal (MvPolynomial ι B)} {P : Type*}
    [AddCommGroup P] [Module B P] (hm : 1 ≤ m) {x : (MvPolynomial ι B ⧸ 𝔞) ⊗[B] P}
    (hx : x ∈ gradedImageTensor 𝔞 P m) : x = 0 := by
  obtain ⟨y, rfl⟩ := hx
  have : Subsingleton (homogeneousSubmodule ι B m) :=
    ⟨fun a b => Subtype.ext <| (eq_zero_homogeneous_no_vars hm a.2).trans
      (eq_zero_homogeneous_no_vars hm b.2).symm⟩
  rw [Subsingleton.elim y 0, map_zero]

theorem liftProperty_no_vars : CechLiftEmptyVariables := by
  intro ι B B' ν _ _ _ _ _ 𝔞 q m hm N c hc _
  refine ⟨0, 0, fun _ _ => Submodule.zero_mem _, fun I hI => ?_⟩
  obtain rfl := Finset.eq_empty_of_isEmpty I
  have h0 := degreePiece_eq_zero_no_vars (hm.trans (Nat.le_add_right m (q * N))) (hc ∅ hI)
  simp [twistedCechDiff, h0]

end ArithmeticCore.AbelianHeights2.AlgebraicTools
