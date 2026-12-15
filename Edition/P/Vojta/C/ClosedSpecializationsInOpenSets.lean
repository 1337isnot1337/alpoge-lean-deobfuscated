/- Reading edition
Uses the Jacobson property of a smooth projective model to find a closed specialization of
any point inside a prescribed open neighborhood.
-/

module
public import P.Vojta.A.ArithmeticHeightReductionStatements

@[expose] public section

namespace ArithmeticCore.V.SchemeSetting2

open AlgebraicGeometry Topology

private lemma model_jacobsonSpace (k : Type) [Field k] (V : SmoothProjModel k) :
    JacobsonSpace V.X :=
  LocallyOfFiniteType.jacobsonSpace V.toBase

theorem closed_point_specialization : ClosedPointSpecialization := by
  intro k _ V x U hx
  have := model_jacobsonSpace k V
  have hlc : IsLocallyClosed (closure ({x} : Set V.X) ∩ (U : Set V.X)) := by
    rw [Set.inter_comm]
    exact ⟨U, closure {x}, U.isOpen, isClosed_closure, rfl⟩
  obtain ⟨x', ⟨hClosed4, hU⟩, hx'⟩ := nonempty_inter_closedPoints
    (Z := closure ({x} : Set V.X) ∩ (U : Set V.X))
    ⟨x, subset_closure (Set.mem_singleton x), hx⟩ hlc
  exact ⟨x', hU, specializes_iff_mem_closure.mpr hClosed4, hx'⟩

end ArithmeticCore.V.SchemeSetting2
