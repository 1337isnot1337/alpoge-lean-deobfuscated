/- Reading edition
Defines the subtype of indices whose algebras are isomorphic to function fields of curves
over a field. Finiteness of this subtype then yields an enumeration by a finite index set.
-/

import P.Curves.C.CurveArithmeticDependencyAssembly

noncomputable section

namespace ArithmeticCore.SmoothCurveData

open MilnorWood2

namespace finite_curve_field_enumeration

def CurveFieldIndices (F ι : Type) [Field F] (K : ι → Type) [∀ i, CommRing (K i)] [∀ i, Algebra F (K i)] :
    Type := {i : ι // ∃ C : SmoothCurveData F, Nonempty (C.field ≃ₐ[F] K i)}

end finite_curve_field_enumeration

theorem finite_curve_field_enumeration : LaurentFramesOfBirational := by
  intro hB F ι _ _ K _ _
  let A := finite_curve_field_enumeration.CurveFieldIndices F ι K
  have : Finite A := Subtype.finite
  let e : A ≃ Fin (Nat.card A) := Finite.equivFin A
  refine ⟨Nat.card A, fun j => Classical.choose (e.symm j).2, ?_, ?_⟩
  · exact Finite.card_subtype_le _
  · intro C' i ⟨f⟩
    let x : A := ⟨i, C', ⟨f⟩⟩
    refine ⟨e x, ?_⟩
    have hy : e.symm (e x) = x := e.symm_apply_apply x
    show C'.IsIsomorphic (Classical.choose (e.symm (e x)).2)
    generalize e.symm (e x) = y at hy ⊢
    subst hy
    obtain ⟨g⟩ := Classical.choose_spec x.2
    exact (hB F C' _).2 ⟨f.trans g.symm⟩

end ArithmeticCore.SmoothCurveData
