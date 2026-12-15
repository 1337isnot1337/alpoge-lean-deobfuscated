/- Reading edition
Uses left continuity and valuation-preserving lattice homomorphisms to equate expression
valuations when corresponding filtration steps approximate one another arbitrarily
closely.
-/

import P.NumberFields.S.StageFrameInvarianceCriteriaPart3

open Filter Topology
noncomputable section
namespace ArithmeticCore.NumberFields.CMFieldProperties2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels

namespace ApproximateEvalInvariance

variable {α L : Type} [CompleteValuedLattice L]

theorem map_lattice_eval (Θ : LatticeHom L L) (s : α → L) (x : LatticeExpression α) :
    Θ (x.eval s) = x.eval fun a => Θ (s a) := by
  induction x with
  | atom a => simp [LatticeExpression.eval]
  | sup x y hx hy => simp [LatticeExpression.eval, hx, hy]
  | inf x y hx hy => simp [LatticeExpression.eval, hx, hy]

theorem eval_mono_of_every_atom {s t : α → L} (x : LatticeExpression α) (h : x.everyAtom fun a => s a ≤ t a) : x.eval s ≤ x.eval t := by
  induction x with
  | atom a => simpa [LatticeExpression.eval, LatticeExpression.everyAtom] using h
  | sup x y hx hy =>
    simp only [LatticeExpression.everyAtom] at h
    simpa [LatticeExpression.eval] using sup_le_sup (hx h.1) (hy h.2)
  | inf x y hx hy =>
    simp only [LatticeExpression.everyAtom] at h
    simpa [LatticeExpression.eval] using inf_le_inf (hx h.1) (hy h.2)

theorem every_atom_mono {p q : α → Prop} (x : LatticeExpression α) (h : x.everyAtom p) (hpq : ∀ a, p a → q a) : x.everyAtom q := by
  induction x with
  | atom a => simpa [LatticeExpression.everyAtom] using hpq a (by simpa [LatticeExpression.everyAtom] using h)
  | sup x y hx hy =>
    simp only [LatticeExpression.everyAtom] at h ⊢
    exact ⟨hx h.1, hy h.2⟩
  | inf x y hx hy =>
    simp only [LatticeExpression.everyAtom] at h ⊢
    exact ⟨hx h.1, hy h.2⟩

end ApproximateEvalInvariance

open ApproximateEvalInvariance in
theorem approximate_eval_invariance (h : FiltrationEvalLeftContinuity) : ApproximateEvalInvariance := by
  intro α L _ x f g b hΘ
  have key : ∀ (f g : α → Filtration2 L), (∀ ε > 0, ValuedLattice.val (x.eval fun a => (g a).step (b a)) ≤
      ValuedLattice.val (x.eval fun a => (f a).step (b a - ε))) →
      ValuedLattice.val (x.eval fun a => (g a).step (b a)) ≤ ValuedLattice.val (x.eval fun a => (f a).step (b a)) :=
    fun f g hfg => ge_of_tendsto (h x f b) (eventually_of_mem self_mem_nhdsWithin hfg)
  refine le_antisymm (key g f fun ε hε => ?_) (key f g fun ε hε => ?_)
  · obtain ⟨Θ, hValEq14, imported_bound_spec⟩ := hΘ ε hε
    have hle : (x.eval fun a => Θ ((f a).step (b a))) ≤ x.eval fun a => (g a).step (b a - ε) :=
      eval_mono_of_every_atom x (every_atom_mono x imported_bound_spec fun a ha => (ha (b a)).1)
    rw [← hValEq14, map_lattice_eval]
    exact ValuedLattice.strict.monotone hle
  · obtain ⟨Θ, hValEq14, imported_bound_spec⟩ := hΘ ε hε
    have hle : (x.eval fun a => (g a).step (b a)) ≤ Θ (x.eval fun a => (f a).step (b a - ε)) := by
      rw [map_lattice_eval]
      exact eval_mono_of_every_atom x (every_atom_mono x imported_bound_spec fun a ha => (ha (b a)).2)
    exact (ValuedLattice.strict.monotone hle).trans_eq (hValEq14 _)

end ArithmeticCore.NumberFields.CMFieldProperties2
