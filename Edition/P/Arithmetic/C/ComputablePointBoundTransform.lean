/- Reading edition
Proves that finite partial sums of a binary computable function are computable and applies
this to the transformed point bound.
-/

module
public import P.Arithmetic.P.PointBoundComputabilityStatement

@[expose] public section

namespace ArithmeticCore.UniformDegreeBound2.ExplicitInequalities2

namespace PointBoundTransformComputable

theorem computable_sum_range_right {B : ℕ → ℕ → ℕ} (hB : Computable₂ B) :
    Computable₂ fun δ n => ∑ d' ∈ Finset.range n, B δ d' := by
  have hBoundComp : Computable₂ fun (a : ℕ × ℕ) (p : ℕ × ℕ) => p.2 + B a.1 p.1 :=
    Primrec.nat_add.to_comp.comp (Computable.snd.comp Computable.snd)
      (hB.comp (Computable.fst.comp Computable.fst) (Computable.fst.comp Computable.snd))
  have hrec := Computable.nat_rec Computable.snd (Computable.const 0) hBoundComp
  refine (hrec.of_eq fun a => ?_ : Computable fun a : ℕ × ℕ => ∑ d' ∈ Finset.range a.2, B a.1 d')
  obtain ⟨δ, n⟩ := a
  induction n with
  | zero => simp
  | succ n ih => simp only [Finset.sum_range_succ] at ih ⊢; rw [← ih]

end PointBoundTransformComputable

open PointBoundTransformComputable in
theorem computable_point_bound_transform : PointBoundTransformComputable := by
  intro B hB
  have hS := computable_sum_range_right hB
  have h : Computable₂ fun δ d : ℕ => 2 * δ + 3 + ∑ d' ∈ Finset.range (d + 1), B δ d' :=
    Primrec.nat_add.to_comp.comp
      (Primrec.nat_add.to_comp.comp
        (Primrec.nat_mul.to_comp.comp (Computable.const 2) Computable.fst) (Computable.const 3))
      (hS.comp Computable.fst (Primrec.succ.to_comp.comp Computable.snd))
  exact h.of_eq fun _ => rfl

end ArithmeticCore.UniformDegreeBound2.ExplicitInequalities2
