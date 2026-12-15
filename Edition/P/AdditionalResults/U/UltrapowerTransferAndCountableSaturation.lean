/- Reading edition
Transfers term evaluation, first-order formulas, and model axioms to ultrapowers along the
hyperfilter on natural numbers, defines internal predicates, proves their countable
saturation, and constructs elementarily equivalent saturated models.
-/

import P.AdditionalResults.U.UnboundedDegreeAndTranscendenceTypes
import P.AdditionalResults.P.PadicModelAxiomatizationAndStandardModel

namespace Computable2.FirstOrder2

open Polynomial Filter

variable {Ω : Type} [Field Ω] {P O : Set Ω}

abbrev Ultrapower (Ω : Type) := Germ (hyperfilter ℕ : Filter ℕ) Ω

def star (P : Set Ω) : Set (Ultrapower Ω) := {x | x.LiftPred (· ∈ P)}

theorem term_eval_ultrapower (w : ℕ → ℕ → Ω) (t : FieldTerm) :
    (t.eval fun i => (w i : Ultrapower Ω)) = ((fun m => t.eval fun i => w i m : ℕ → Ω) : Ultrapower Ω) := by
  induction t with
  | var i => rfl
  | nat n => rfl
  | add a b h h' => rw [FieldTerm.eval, h, h']; rfl
  | mul a b h h' => rw [FieldTerm.eval, h, h']; rfl
  | neg a h => rw [FieldTerm.eval, h]; rfl
  | inv a h => rw [FieldTerm.eval, h]; rfl

omit [Field Ω] in
theorem casesOn_ultrapower (x : ℕ → Ω) (w : ℕ → ℕ → Ω) :
    (fun i => Nat.casesOn i (x : Ultrapower Ω) fun i => (w i : Ultrapower Ω) : ℕ → Ultrapower Ω) =
      fun i => ((fun m => (Nat.casesOn i (x m) fun i => w i m : Ω) : ℕ → Ω) : Ultrapower Ω) :=
  funext fun i => by cases i <;> rfl

theorem realize_ultrapower_iff (φ : ValuedFieldFormula) (w : ℕ → ℕ → Ω) : (φ.realize3 (star P) (star O) fun i => (w i : Ultrapower Ω)) ↔
    ∀ᶠ m in hyperfilter ℕ, φ.realize3 P O fun i => w i m := by
  induction φ generalizing w with
  | eq a b => rw [ValuedFieldFormula.realize3, term_eval_ultrapower, term_eval_ultrapower]; exact Germ.coe_eq
  | base a => rw [ValuedFieldFormula.realize3, term_eval_ultrapower]; rfl
  | int a => rw [ValuedFieldFormula.realize3, term_eval_ultrapower]; rfl
  | not φ ih => exact (not_congr (ih w)).trans Ultrafilter.eventually_not.symm
  | and φ ψ ih ih' => exact (and_congr (ih w) (ih' w)).trans eventually_and.symm
  | reindex2 l φ ih => exact ih _
  | ex φ ih =>
    constructor
    · rintro ⟨x, hx⟩
      induction x using Germ.inductionOn with | h x => ?_
      rw [casesOn_ultrapower, ih] at hx
      exact hx.mono fun m k => ⟨_, k⟩
    · intro h
      obtain ⟨x, hx⟩ := Eventually.choice h
      exact ⟨x, by rwa [casesOn_ultrapower, ih]⟩

omit [Field Ω] in
theorem exists_rep2 (v : ℕ → Ultrapower Ω) : ∃ w : ℕ → ℕ → Ω, v = fun i => (w i : Ultrapower Ω) := by
  choose w hw using fun i => Quotient.exists_rep (v i)
  exact ⟨w, funext fun i => (hw i).symm⟩

theorem is_model_ultrapower {p : ℕ} (h : IsPadicValuedModel p P O) : IsPadicValuedModel p (star P) (star O) := by
  obtain ⟨φ, -, k⟩ := axiom_scheme_definable
  refine axiom_scheme_iff_is_model.1 fun n v => ?_
  obtain ⟨w, rfl⟩ := exists_rep2 v
  rw [k, realize_ultrapower_iff]
  exact Eventually.of_forall fun m => (k ..).1 (axiom_scheme_iff_is_model.2 h n _)

def IsInternal2 (S : Ultrapower Ω → Prop) : Prop :=
  ∃ T : ℕ → Ω → Prop, ∀ x : ℕ → Ω, S x ↔ ∀ᶠ m in hyperfilter ℕ, T m (x m)

theorem isInternal_of_definable {R : ∀ (Ω : Type) [Field Ω], Set Ω → Set Ω → Ω → (ℕ → Ω) → Prop}
    (h : IsComputablyDefinable fun (_ : ℕ) Ω _ P O v => R Ω P O (v 0) fun i => v (i + 1)) (v : ℕ → Ultrapower Ω) :
    IsInternal2 fun x => R _ (star P) (star O) x v := by
  obtain ⟨φ, -, k⟩ := h
  obtain ⟨w, rfl⟩ := exists_rep2 v
  refine ⟨fun m y => (φ 0).realize3 P O fun i => Nat.casesOn i y fun i => w i m, fun x => ?_⟩
  rw [← realize_ultrapower_iff, ← casesOn_ultrapower, ← k]
  rfl

theorem countable_saturation_internal {S : ℕ → Ultrapower Ω → Prop} (hS : ∀ i, IsInternal2 (S i))
    (h : ∀ k, ∃ x, ∀ i < k, S i x) : ∃ x, ∀ i, S i x := by
  classical
  choose T hT using hS
  have h1 : ∀ k, ∀ᶠ m in hyperfilter ℕ, ∃ y, ∀ i < k, T i m y := fun k => by
    obtain ⟨x, hx⟩ := h k
    induction x using Germ.inductionOn with | h x => ?_
    exact ((eventually_all_finite (Set.finite_lt_nat k)).2 fun i hi => (hT i x).1 (hx i hi)).mono
      fun m e => ⟨_, e⟩
  choose y hy using fun m => Nat.findGreatest_spec (P := fun k => ∃ y, ∀ i < k, T i m y)
    m.zero_le ⟨0, by simp⟩
  exact ⟨y, fun i => (hT i y).2 (((h1 (i + 1)).and
    ((eventually_ge_atTop (i + 1)).filter_mono Nat.hyperfilter_le_atTop)).mono
      fun m e => hy m i (Nat.le_findGreatest e.2 e.1))⟩

def TypeCondition (N n : ℕ) (Ω : Type) [Field Ω] (P O : Set Ω) (x : Ω) (v : ℕ → Ω) : Prop :=
  x ∈ P ∧ (¬ ∃ a ∈ O, a * ∑ i ∈ Finset.range N, v (3 * i) * x ^ i =
    ∑ i ∈ Finset.range N, v (3 * i + 1) * x ^ i) ∧ ∃ y ∈ P, y ^ n = v 2 * x

theorem exists_constraint_iff_val_and_pow (P : Subfield Ω) (O : ValuationSubring P) (g h : P[X]) (n : ℕ) (c : P) :
    ∃ N v, ∀ x : P, TypeCondition N n Ω P (Subtype.val '' (O : Set P)) x v ↔
      O.valuation (g.eval x) < O.valuation (h.eval x) ∧ ∃ y, y ^ n = c * x := by
  refine ⟨g.natDegree + h.natDegree + 1, fun i =>
    if i % 3 = 0 then g.coeff (i / 3) else if i % 3 = 1 then h.coeff (i / 3) else c, fun x => ?_⟩
  have e : ∀ i, (3 * i + 1) / 3 = i := fun i => by omega
  rw [eval_eq_sum_range' (p := g) (n := g.natDegree + h.natDegree + 1) (by omega),
    eval_eq_sum_range' (p := h) (n := g.natDegree + h.natDegree + 1) (by omega), ← not_le,
    O.valuation_le_iff]
  refine (and_iff_right x.2).trans (and_congr (not_congr ?_) ?_)
  · exact ⟨fun ⟨_, ⟨a, a1, rfl⟩, k⟩ => ⟨⟨a, a1⟩, Subtype.ext (by simpa [e] using k)⟩,
      fun ⟨a, k⟩ => ⟨_, ⟨a, a.2, rfl⟩, by simpa [e] using congrArg Subtype.val k⟩⟩
  · exact ⟨fun ⟨y, hyMem, k⟩ => ⟨⟨y, hyMem⟩, Subtype.ext k⟩, fun ⟨y, k⟩ => ⟨y, y.2, congrArg Subtype.val k⟩⟩

theorem saturated_model_ultrapower {p : ℕ} [Fact p.Prime] (h : IsPadicValuedModel p P O) : IsSaturatedPadicModel p (star P) (star O) := by
  obtain ⟨h1, P', O', e1, e2, h2⟩ := is_model_ultrapower h
  refine ⟨h1, P', O', e1, e2, h2, fun g h n c k => ?_, fun a => ?_⟩
  · choose N v hWitness using fun i => exists_constraint_iff_val_and_pow P' O' (g i) (h i) (n i) (c i)
    obtain ⟨x, hx⟩ := countable_saturation_internal (S := fun i x => TypeCondition (N i) (n i) _ (star P) (star O) x (v i))
      (fun i => isInternal_of_definable (by unfold TypeCondition; show_function_computable) _) fun m => by
        obtain ⟨x, hx⟩ := k m
        rw [e1, e2]
        exact ⟨x, fun i hi => (hWitness i x).2 (hx i hi)⟩
    rw [e1, e2] at hx
    exact ⟨⟨x, (hx 0).1⟩, fun i => (hWitness i _).1 (hx i)⟩
  · obtain ⟨b, hb⟩ := exists_basis_algebraic_witness P' a
    obtain ⟨x, hx⟩ := countable_saturation_internal (S := fun N x => ¬ IsAlgebraicWitness N (star P) b x)
      (fun N => isInternal_of_definable (O := O) (R := fun _ _ P _ x b => ¬ IsAlgebraicWitness N P b x) (by unfold IsAlgebraicWitness; show_function_computable) _)
      (e1 ▸ exists_not_bounded_alg_dep (unbounded_degree_of_padic_val h2) b)
    rw [e1] at hx ⊢
    exact ⟨x, fun k => (hb x k).elim hx⟩

end Computable2.FirstOrder2

namespace Computable2

theorem exists_saturated_model_equiv {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω] {P O : Set Ω}
    (h : IsPadicValuedModel p P O) : ∃ (Ω' : Type) (_ : Field Ω') (P' O' : Set Ω'), IsSaturatedPadicModel p P' O' ∧
      ∀ φ : ValuedFieldFormula, (φ.realize3 P O fun _ => 0) ↔ φ.realize3 P' O' fun _ => 0 := by
  exact ⟨_, _, _, _, FirstOrder2.saturated_model_ultrapower h,
    fun φ => Filter.eventually_const.symm.trans (FirstOrder2.realize_ultrapower_iff φ fun _ _ => 0).symm⟩

end Computable2
