/- Reading edition
Combines an equation height bound with two auxiliary hypotheses to establish the bounded
presentation statement for irreducible sets using their vanishing ideals.
-/

import P.AdditionalResults.U.UniformPreperiodicClosureBounds
import P.AdditionalResults.L.LinearSubstitutionInMvPolynomials

set_option autoImplicit false
noncomputable section
namespace Complexes.IrreduciblePresentations
open MvPolynomial Filter Bound2.A

theorem bounded_presentation_irreducible (dot_killing_invariant : GenericFilterBasicFacts) (cut : EquationHeightBound) (cm : Bound2.FiniteMapWithFiberNorm.GenericPointAndConeClosure) : BoundedPresentationIrreducible := fun ι _ b Z ⟨r, _, a, _, ⟨π, B, p1, hp2, _, hB⟩, lt, h⟩ => by
  let I : Ideal (Place2 ι) := ⨅ y ∈ Z, RingHom.ker (eval y)
  have hMemI : ∀ P, P ∈ I ↔ ∀ y ∈ Z, eval y P = 0 := fun P => by simp only [I, Ideal.mem_iInf, RingHom.mem_ker]
  obtain ⟨w, wp, le, hw⟩ := paired_common_condition_proof π I fun A m => (mul_eq_zero.1 (MvPolynomial.funext (p := A * B) (q := 0) fun t => by
    rw [map_mul, map_zero, mul_eq_zero, or_iff_not_imp_right]
    intro n
    obtain ⟨x, hx, rfl⟩ := hB t n
    exact (eval_bind_eq_eval_comp π x A).symm.trans ((hMemI _).1 m x hx))).resolve_right hp2
  obtain ⟨q, hqProp, qp, hq, d⟩ := cm.1 ι Z w wp fun P m => le ((hMemI P).2 m)
  have d' := (((dot_killing_invariant ι q).1 qp).2.2 Z).2.1 d
  have rel : ∀ π' : Fin (r + 1) → Place2 ι, (∀ i, (π' i).totalDegree ≤ 1) → ∃ A ≠ 0, A.totalDegree ≤ a ∧ bind₁ π' A ∈ q := fun π' l =>
    (lt π' l).imp fun A ⟨n, t, z⟩ => ⟨n, t, hq _ fun y m => (eval_bind_eq_eval_comp π' y A).trans (z y m)⟩
  have var : CoordIndex q r := ⟨qp, translateWitt π q (fun A m => hw A (hqProp m)) fun i => (rel _ fun j => by
    cases _root_.finSuccEquiv r j with
    | none => exact (totalDegree_X i).le
    | some k => exact p1 k).imp fun A t => ⟨t.1, t.2.2⟩⟩
  have sub : ∀ x ∈ Z, x ∈ zeroLocus6 q := fun x hx => by_contra fun n => by
    obtain ⟨π', A₀, l, n0, hCut⟩ := cut ι q r var x n
    obtain ⟨A, hAProp, t, m⟩ := rel π' l
    obtain ⟨A', n', -, z⟩ := (h (bind₁ π' A₀) ((totalDegree_bind_le2 π' l A₀).trans ((totalDegree_le_of_dvd ((hCut A).1 m) hAProp).trans t))).resolve_left
      (fun z => n0 ((eval_bind_eq_eval_comp π' x A₀).symm.trans (z x hx))) π p1
    obtain ⟨y, hy, v, ne⟩ := d' (bind₁ π A') fun m => n' (hw _ (hqProp m))
    exact ne ((eval_bind_eq_eval_comp π y A').trans (z y ⟨hy, v ((hCut A₀).2 dvd_rfl)⟩))
  obtain ⟨y, hy, -⟩ := d' 1 ((Ideal.ne_top_iff_one q).1 qp.ne_top)
  exact ⟨⟨y, hy⟩, fun P Q z => (qp.mem_or_mem (hq _ z)).imp (fun m x hx => sub x hx m) fun m x hx => sub x hx m⟩
end Complexes.IrreduciblePresentations
