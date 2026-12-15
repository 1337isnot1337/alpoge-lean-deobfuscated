/- Reading edition
Uses frame transport and valuation invariance under approximate comparison to replace an
arbitrary stage frame by the identity frame with new nondegenerate data.
-/

import P.NumberFields.S.StageFrameInvarianceCriteriaPart4

noncomputable section
namespace ArithmeticCore.NumberFields.CMFieldProperties2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels ArithmeticCore.NumberFields

namespace StageReductionToIdentityFrame

def pairModel {α : Type} : LatticeExpression α → List α
  | .atom a => [a]
  | .sup x y => pairModel x ++ pairModel y
  | .inf x y => pairModel x ++ pairModel y

theorem every_atom_mem_atom_list {α : Type} (x : LatticeExpression α) : x.everyAtom (· ∈ pairModel x) := by
  induction x with
  | atom a => exact List.mem_singleton_self a
  | sup x y ih ih' =>
    exact ⟨ih.mono fun _ h => List.mem_append_left _ h, ih'.mono fun _ h => List.mem_append_right _ h⟩
  | inf x y ih ih' =>
    exact ⟨ih.mono fun _ h => List.mem_append_left _ h, ih'.mono fun _ h => List.mem_append_right _ h⟩

end StageReductionToIdentityFrame

open StageReductionToIdentityFrame in
theorem stage_reduction_to_identity_frame (h₁ : WittShearFrameLaws) (h₂ : ApproximateEvalInvariance) : StageReductionToIdentityFrame := by
  intro p _ _ W n ζ ξ κ l ι A _ _ _ _ dep Z w σ x hc hxCond hw
  obtain ⟨E, hE, hETransport⟩ := hc.transport (τ := fun _ : Fin (pairModel x).length => G.IsPlaneNorm dep) Z (Matrix.of w)
    (fun i => wittShearMatrix dep ((pairModel x).get i).y)
    (fun i => G.wt dep ((pairModel x).get i).s ((pairModel x).get i).t) hxCond hw fun i => (h₁ p dep _ w).1
  refine ⟨E, hE, (h₂ x (fun a => ξ E (wittShearMatrix dep a.y) (G.wt dep a.s a.t))
    (fun a => ξ Z (Matrix.of (G.survives dep a.y w)) (G.wt dep a.s a.t)) (fun a => a.β * σ) ?_).symm⟩
  intro ε hε
  obtain ⟨Φ, -, hΦ, -, -, hn⟩ := hETransport ε hε
  refine ⟨(Φ.app Unit : _), fun u => hΦ Unit u, (every_atom_mem_atom_list x).mono fun a ha c => ?_⟩
  obtain ⟨i, rfl⟩ := List.get_of_mem ha
  have hi := hn i
  rw [← (h₁ p dep ((pairModel x).get i).y w).2] at hi
  exact ⟨hi.1 c, hi.2 c⟩

end ArithmeticCore.NumberFields.CMFieldProperties2
