/- Reading edition
Establishes computability of arithmetic operations, finite suprema, and
primitive-recursive iterations on ℕ, then proves that the lifted bound parameters preserve
computability.
-/

import P.Arithmetic.W.WeightedMinorHeightReductions

namespace ArithmeticCore.WeightedCopyFamily

namespace LiftComputability

theorem computable_add2 {α : Type} [Primcodable α] {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a + g a :=
  Primrec.nat_add.to_comp.comp hf hg

theorem computable_mul2 {α : Type} [Primcodable α] {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a * g a :=
  Primrec.nat_mul.to_comp.comp hf hg

theorem computable_pow2 {α : Type} [Primcodable α] {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a ^ g a :=
  (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp.comp hf hg

theorem computable_max {α : Type} [Primcodable α] {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => max (f a) (g a) :=
  Primrec.nat_max.to_comp.comp hf hg

theorem iterate_eq_nat_rec (f : ℕ → ℕ) (n j : ℕ) :
    f^[j] n = Nat.rec (motive := fun _ => ℕ) n (fun _ value => f value) j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', ih]

theorem sup_range_succ_eq_nat_rec (g : ℕ → ℕ) (n : ℕ) :
    (Finset.range (n + 1)).sup g = Nat.rec (motive := fun _ => ℕ) (g 0) (fun k value => max (g (k + 1)) value) n := by
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.range_add_one, Finset.sup_insert, ih]

theorem computable_sup_range_succ {α : Type} [Primcodable α] {g : α → ℕ → ℕ} {n : α → ℕ} (hg : Computable₂ g)
    (hn : Computable n) : Computable fun a => (Finset.range (n a + 1)).sup (g a) := by
  have step : Computable₂ fun (a : α) (q : ℕ × ℕ) => max (g a (q.1 + 1)) q.2 :=
    computable_max (hg.comp Computable.fst (computable_add2 (Computable.fst.comp Computable.snd) (Computable.const 1)))
      (Computable.snd.comp Computable.snd)
  exact (Computable.nat_rec hn (hg.comp Computable.id (Computable.const 0)) step).of_eq fun a =>
    (sup_range_succ_eq_nat_rec (g a) (n a)).symm

theorem computable_step_bound {e : ℕ → ℕ} (he : Computable e) : Computable (tagCoordMap e) := by
  have next : Computable fun n => e n + 1 := computable_add2 he (Computable.const 1)
  exact (computable_add2 Computable.id (computable_pow2 next next)).of_eq fun n => rfl

theorem computable_iterated_bound {e : ℕ → ℕ} (he : Computable e) : Computable₂ (iteratedTagCoordMap e) := by
  have step : Computable₂ fun (_ : ℕ × ℕ) (q : ℕ × ℕ) => tagCoordMap e q.2 :=
    (computable_step_bound he).comp (Computable.snd.comp Computable.snd)
  exact (Computable.nat_rec Computable.snd Computable.fst step).of_eq fun p =>
    (iterate_eq_nat_rec (tagCoordMap e) p.1 p.2).symm

theorem computable_initial_bound : Computable expandedSystemSize := by
  have three : Computable fun n : ℕ => n + 3 := computable_add2 Computable.id (Computable.const 3)
  have four : Computable fun n : ℕ => n + 4 := computable_add2 Computable.id (Computable.const 4)
  exact (computable_add2 (computable_add2 (computable_mul2 three (computable_pow2 four three)) Computable.id)
    (Computable.const 4)).of_eq fun n => rfl

theorem computable_outer_exp_bound : Computable isolatedPointHeightFactor := by
  have two : Computable fun n : ℕ => n + 2 := computable_add2 Computable.id (Computable.const 2)
  exact (computable_pow2 two (computable_mul2 (Computable.const 2) (computable_pow2 two (Computable.const 2)))).of_eq
    fun n => rfl

theorem computable_ternary_deg_bound : Computable fun n => homogeneousHeightErrorFactor 3 (n + 2) := by
  have two : Computable fun n : ℕ => n + 2 := computable_add2 Computable.id (Computable.const 2)
  have null : Computable fun n : ℕ => nullstellensatzDegreeBound 3 (n + 2) :=
    (computable_add2 (computable_mul2 (Computable.const 3) (computable_pow2 two (Computable.const (2 ^ 3))))
      (Computable.const 1)).of_eq fun n => rfl
  exact (computable_pow2 (computable_add2 null (Computable.const 1)) (Computable.const (2 * 3))).of_eq fun n => rfl

theorem computable_lifted_bound {e : ℕ → ℕ} (he : Computable e) : Computable (liftedBound e) := by
  have one : Computable fun n : ℕ => n + 1 := computable_add2 Computable.id (Computable.const 1)
  have size : Computable fun n => iteratedTagCoordMap e (expandedSystemSize n) (expandedSystemSize n) :=
    (computable_iterated_bound he).comp computable_initial_bound computable_initial_bound
  exact (computable_add2 (computable_add2 (computable_add2 (computable_add2
    (computable_mul2 one (computable_outer_exp_bound.comp size)) computable_initial_bound) (Computable.const 1))
    (computable_mul2 (Computable.const 8) (computable_pow2 one (Computable.const 3))))
    (computable_mul2 computable_ternary_deg_bound one)).of_eq fun n => rfl

theorem computable_lift {e : ℕ → ℕ} {C : ℕ → ℕ → ℕ} (he : Computable e) (hC : Computable₂ C) :
    Computable₂ (lift e C) := by
  have family : Computable₂ fun (p : ℕ × ℕ) (j : ℕ) => C (iteratedTagCoordMap e (expandedSystemSize p.1) j) p.2 :=
    hC.comp ((computable_iterated_bound he).comp (computable_initial_bound.comp (Computable.fst.comp Computable.fst))
      Computable.snd) (Computable.snd.comp Computable.fst)
  exact (computable_sup_range_succ family (computable_initial_bound.comp Computable.fst)).of_eq fun p => rfl

end LiftComputability

open LiftComputability in
theorem lift_computability : LiftComputability := fun _ _ he hC => ⟨computable_lifted_bound he, computable_lift he hC⟩

end ArithmeticCore.WeightedCopyFamily
