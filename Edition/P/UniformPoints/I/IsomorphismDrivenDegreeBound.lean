/- Reading edition
Derives a bounded degree statement for function fields from an isomorphism hypothesis,
unpacking the generic point data and substituting the standard form of the defining
relation.
-/

import P.UniformPoints.S.SpecializationOfGeneralTypeSubfields
import P.UniformPoints.R.RationalFunctionFiberFiniteness
set_option autoImplicit false
namespace UniformPoints2.Specialization18.S
open MvPolynomial
theorem degree_bound_of_iso_input (iso : UniformPoints2.S.BezoutIsolatedPoints) : UniformPoints2.S.minimalRelationDegreeBound := by
  intro k _ _ _ L _ _ N δ X ξ ⟨T, hTDep, firstStandardForm⟩ h top c l σ _ a b w hDA2 hDistBound5 ind n
  subst firstStandardForm
  have H := reduction_main (c := c + 1) (B := (c + 1 + 1) ^ Fintype.card (Fin N)) (T := T) (ξ := ξ) (fun Ω _ _ _ T' d => iso Ω (Fin N) (c + 1) T' d)
    (fun A m => (hTDep A m).trans (Nat.le_succ_of_le l)) h top (Nat.le_add_left 1 c) (w := w) (fun i => by
      by_cases z : aeval ξ b = 0
      · exact ⟨0, 1, by simp, by simp, by simp, by simp [w, z]⟩
      · exact ⟨a i, b, (hDA2 i).trans c.le_succ, hDistBound5.trans c.le_succ, z, rfl⟩) ind n
  rw [Fintype.card_fin] at H
  exact H
end UniformPoints2.Specialization18.S
