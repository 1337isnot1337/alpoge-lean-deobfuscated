/- Reading edition
Expresses relative valuation through dimensions and derives bounds for lifted subspaces,
including control of dimension differences for nested subspaces.
-/

import P.PrimeSelection.U.UniformLengthBoundAssembly

namespace ArithmeticCore.PrimeBounds
open AuxiliaryTheory AuxiliaryTheory.FiniteRankModel

theorem liftLengthBounds : liftDistortionBound := by
  intro p _ B _ _ j Ω N κ η r X P G τ L S S' hS
  have hrel : ∀ A A' : N.Sub Unit, ValuedLattice.rel A A' = relativeDimension A - relativeDimension (A ⊓ A') := fun _ _ => rfl
  have hRelEq2 : ∀ A A' : Ω.Sub Unit, ValuedLattice.rel A A' = relativeDimension A - relativeDimension (A ⊓ A') := fun _ _ => rfl
  have e1 := L.length S
  rw [inf_eq_left.2 hS] at e1
  refine ⟨fun h0 hS2 hS' => ?_, fun hle => ?_⟩
  · have e2 := L.length S'
    have hLengthSup := L.length (S ⊔ S')
    have hLengthInf := L.length (S ⊓ S')
    rw [inf_eq_right.2 h0] at e1
    rw [inf_eq_left.2 hS', inf_eq_right.2 hS2] at e2
    rw [inf_eq_left.2 (sup_le hS hS'), inf_eq_right.2 (h0.trans le_sup_left)] at hLengthSup
    rw [inf_eq_left.2 (inf_le_left.trans hS), inf_eq_right.2 (le_inf h0 hS2)] at hLengthInf
    simp only [Set.mem_Icc] at e1 e2 hLengthSup hLengthInf
    have hinf : L.lift (S ⊓ S') = L.lift S ⊓ L.lift S' := L.lift_inf S S' hS2
    have hsup : L.lift S ⊔ L.lift S' ≤ L.lift (S ⊔ S') :=
      sup_le (L.mono le_sup_left) (L.mono le_sup_right)
    have m1 := dim_sup_add_dim_inf S S'
    have hLiftModular := dim_sup_add_dim_inf (L.lift S) (L.lift S')
    rw [← hinf] at hLiftModular
    refine ⟨?_, ?_⟩
    · rw [hRelEq2, hrel, ← hinf, abs_le]
      constructor <;> linarith
    · rw [hrel, inf_eq_right.2 hsup]
      linarith
  · have e2 := L.length S'
    rw [inf_eq_left.2 (hle.trans hS)] at e2
    simp only [Set.mem_Icc] at e1 e2
    have hK : relativeDimension (S' ⊓ X.baseKernel P) ≤ relativeDimension (S ⊓ X.baseKernel P) := dim_strictMono.monotone (inf_le_inf_right _ hle)
    linarith

end ArithmeticCore.PrimeBounds
