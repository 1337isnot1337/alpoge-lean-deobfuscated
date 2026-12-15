/- Reading edition
Bounds the number of two-by-two matrices over a finite field with prescribed determinant
and prescribed nonzero linear functional value condition by 2|F|².
-/

module

public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.LinearCombination

@[expose] public section

open Finset

private lemma card_filter_eq_of_involution {F : Type*} [Fintype F]
    (f : F × F × F × F → F × F × F × F) (hf : ∀ x, f (f x) = x)
    (p r : F × F × F × F → Prop) [DecidablePred p] [DecidablePred r]
    (h : ∀ x, p x ↔ r (f x)) : #{x | p x} = #{x | r x} := by
  refine card_nbij' f f ?_ ?_ ?_ ?_
  · intro x hx
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx ⊢
    exact (h x).1 hx
  · intro x hx
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx ⊢
    exact (h (f x)).2 (by rwa [hf])
  · intro x _
    exact hf x
  · intro x _
    exact hf x

private lemma card_det_linear_le_of_first_ne_zero {F : Type*} [Field F]
    [Fintype F] [DecidableEq F] (α β γ δ e t : F) (hα : α ≠ 0) :
    #{x : F × F × F × F | x.1 * x.2.2.2 - x.2.1 * x.2.2.1 = e ∧
        α * x.1 + β * x.2.1 + γ * x.2.2.1 + δ * x.2.2.2 = t} ≤ 2 * Fintype.card F ^ 2 := by
  have hq : #(univ : Finset (F × F)) = Fintype.card F ^ 2 := by
    simp [sq]
  rw [← card_filter_add_card_filter_not (fun x : F × F × F × F ↦ α * x.2.2.1 + β * x.2.2.2 = 0),
    two_mul]
  apply add_le_add
  · refine (card_le_card_of_injOn (fun x ↦ (x.2.1, x.2.2.2)) (t := univ)
      (by intro _ _; exact mem_univ _) ?_).trans hq.le
    rintro ⟨a, b, c, d⟩ hx ⟨a', b', c', d'⟩ hy hxy
    simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx hy
    simp only [Prod.mk.injEq] at hxy
    obtain ⟨rfl, rfl⟩ := hxy
    obtain ⟨⟨-, h2⟩, h3⟩ := hx
    obtain ⟨⟨-, h2'⟩, hThirdEq⟩ := hy
    have hc : α * (c - c') = 0 := by linear_combination h3 - hThirdEq
    obtain rfl : c = c' := sub_eq_zero.mp ((mul_eq_zero.mp hc).resolve_left hα)
    have ha : α * (a - a') = 0 := by linear_combination h2 - h2'
    obtain rfl : a = a' := sub_eq_zero.mp ((mul_eq_zero.mp ha).resolve_left hα)
    rfl
  · refine (card_le_card_of_injOn (fun x ↦ (x.2.2.1, x.2.2.2)) (t := univ)
      (by intro _ _; exact mem_univ _) ?_).trans hq.le
    rintro ⟨a, b, c, d⟩ hx ⟨a', b', c', d'⟩ hy hxy
    simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx hy
    simp only [Prod.mk.injEq] at hxy
    obtain ⟨rfl, rfl⟩ := hxy
    obtain ⟨⟨h1, h2⟩, h3⟩ := hx
    obtain ⟨⟨hFirstEq, h2'⟩, -⟩ := hy
    have ha : (α * c + β * d) * (a - a') = 0 := by
      linear_combination c * (h2 - h2') + β * (h1 - hFirstEq)
    have hb : (α * c + β * d) * (b - b') = 0 := by
      linear_combination d * (h2 - h2') - α * (h1 - hFirstEq)
    obtain rfl : a = a' := sub_eq_zero.mp ((mul_eq_zero.mp ha).resolve_left h3)
    obtain rfl : b = b' := sub_eq_zero.mp ((mul_eq_zero.mp hb).resolve_left h3)
    rfl

theorem card_det_linear_fiber_le {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (α β γ δ e t : F) (h : α ≠ 0 ∨ β ≠ 0 ∨ γ ≠ 0 ∨ δ ≠ 0) :
    #{x : F × F × F × F | x.1 * x.2.2.2 - x.2.1 * x.2.2.1 = e ∧
        α * x.1 + β * x.2.1 + γ * x.2.2.1 + δ * x.2.2.2 = t} ≤ 2 * Fintype.card F ^ 2 := by
  rcases h with hα | hβ | hγ | hδ
  · exact card_det_linear_le_of_first_ne_zero α β γ δ e t hα
  · refine le_of_eq_of_le (card_filter_eq_of_involution
      (fun x ↦ (x.2.1, x.1, x.2.2.2, x.2.2.1)) (fun _ ↦ rfl) _
      (fun x ↦ x.1 * x.2.2.2 - x.2.1 * x.2.2.1 = -e ∧
        β * x.1 + α * x.2.1 + δ * x.2.2.1 + γ * x.2.2.2 = t) fun x ↦ ?_)
      (card_det_linear_le_of_first_ne_zero β α δ γ (-e) t hβ)
    constructor <;> rintro ⟨h1, h2⟩ <;> dsimp only at h1 h2 ⊢ <;> constructor <;>
      first | linear_combination h1 | linear_combination -h1 | linear_combination h2
  · refine le_of_eq_of_le (card_filter_eq_of_involution
      (fun x ↦ (x.2.2.1, x.2.2.2, x.1, x.2.1)) (fun _ ↦ rfl) _
      (fun x ↦ x.1 * x.2.2.2 - x.2.1 * x.2.2.1 = -e ∧
        γ * x.1 + δ * x.2.1 + α * x.2.2.1 + β * x.2.2.2 = t) fun x ↦ ?_)
      (card_det_linear_le_of_first_ne_zero γ δ α β (-e) t hγ)
    constructor <;> rintro ⟨h1, h2⟩ <;> dsimp only at h1 h2 ⊢ <;> constructor <;>
      first | linear_combination h1 | linear_combination -h1 | linear_combination h2
  · refine le_of_eq_of_le (card_filter_eq_of_involution
      (fun x ↦ (x.2.2.2, x.2.2.1, x.2.1, x.1)) (fun _ ↦ rfl) _
      (fun x ↦ x.1 * x.2.2.2 - x.2.1 * x.2.2.1 = e ∧
        δ * x.1 + γ * x.2.1 + β * x.2.2.1 + α * x.2.2.2 = t) fun x ↦ ?_)
      (card_det_linear_le_of_first_ne_zero δ γ β α e t hδ)
    constructor <;> rintro ⟨h1, h2⟩ <;> dsimp only at h1 h2 ⊢ <;> constructor <;>
      first | linear_combination h1 | linear_combination -h1 | linear_combination h2
