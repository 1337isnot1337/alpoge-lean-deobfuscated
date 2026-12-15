/- Reading edition
Defines a parameter context carrying integer bounds and an embedding of Fin z into a base
type, together with a scaling update operation and monotonicity, multiplicative, and
additive inequalities for its exponential budget function.
-/

module
public import Q.Analytic.I.IndicatorExtractionAndEndpointAgreement

@[expose] public section

namespace FiniteConstructions
open Finset TensorRestrictions
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Classical
noncomputable section

structure ValueContext (W : Type) (z : ℕ) where
  s : ℕ
  A : ℕ
  S : ℕ
  enc : Fin z ↪ W
  hs : 1 ≤ s

variable {E W O : Type} [Field E] [Fintype W] [Inhabited W] [Inhabited O]
  {Λ Λ' ι α β X X' R R' N : Type} {z : ℕ} [hz : Fact (2 ≤ z)] {c c' : ℕ} {Γ : ValueContext W z}

def ValueContext.budget (Γ : ValueContext W z) (c : ℕ) := 2 ^ c * (Γ.S + z ^ c)
def ValueContext.up (Γ : ValueContext W z) (c : ℕ) : ValueContext W z :=
  ⟨2 ^ c * Γ.s, Γ.A + c, Γ.budget c, Γ.enc, Nat.mul_pos (by positivity) Γ.hs⟩
lemma two_pow_mono (h : c ≤ c') : 2 ^ c ≤ 2 ^ c' := by
  exact Nat.pow_le_pow_right (by norm_num) h
lemma context_capacity_le (h : c ≤ c') : Γ.budget c ≤ Γ.budget c' := by
  have := hz.out
  unfold ValueContext.budget
  gcongr <;> omega
lemma pow_le_budget2 : z ^ c ≤ Γ.budget c :=
  (Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_left _ (by positivity))
lemma mul_budget_le_budget_add (n) : n * Γ.budget c ≤ Γ.budget (n + c) := by
  have := hz.out
  unfold ValueContext.budget
  rw [pow_add, ← mul_assoc]
  gcongr
  · exact Nat.lt_two_pow_self.le
  · omega
lemma add_le_budget_of_le {a b} (h : a ≤ Γ.budget c) (h' : b ≤ Γ.budget c') : a + b ≤ Γ.budget (2 + (c + c')) := by
  have h1 := context_capacity_le (Γ := Γ) (Nat.le_add_right c c')
  have h2 := context_capacity_le (Γ := Γ) (Nat.le_add_left c' c)
  have h3 := mul_budget_le_budget_add (Γ := Γ) (c := c + c') 2
  omega

variable {T T' : X → (R → O → W) → (Λ → W) → E}

variable {ν : X → (R → O → W) → N}
instance : NeZero z := ⟨by have := hz.out; omega⟩

variable {baseIndex4 : Type} [Fintype X] [Fintype X'] [Fintype R] [Fintype R'] [Fintype Λ] [Fintype Λ']

variable {val : (baseIndex4 → O → W) → E} {shareChannel : (baseIndex4 ⊕ R → O → W) → (X → Λ → W) → E}

end
end FiniteConstructions
