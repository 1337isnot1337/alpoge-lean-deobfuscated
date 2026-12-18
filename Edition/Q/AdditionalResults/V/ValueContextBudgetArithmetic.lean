/- Reading edition
Defines ValueContext, budget 2^c(Γ.S+z^c), and up. For z ≥ 2, proves monotonicity,
z^c ≤ budget c, n*budget c ≤ budget(n+c), and budget c + budget c' ≤ budget(2+c+c').
-/

module
public import Q.AdditionalResults.E.EndpointCoordinateAgreement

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
lemma two_pow_mono (h : c ≤ c') : 2 ^ c ≤ 2 ^ c' := Nat.pow_le_pow_right two_pos h
lemma budget_le_budget (h : c ≤ c') : Γ.budget c ≤ Γ.budget c' := Nat.mul_le_mul (two_pow_mono h) (by have := pow_mono_exponent (z := z) h; omega)
lemma z_pow_le_budget : z ^ c ≤ Γ.budget c := le_trans (by omega) (Nat.le_mul_of_pos_left _ (by positivity))
lemma mul_budget_le_budget_add (n) : n * Γ.budget c ≤ Γ.budget (n + c) := by
  unfold ValueContext.budget; rw [pow_add 2, mul_assoc]
  have := pow_mono_exponent (z := z) (c.le_add_left n)
  gcongr; exact Nat.lt_two_pow_self.le
lemma add_le_budget_of_le {a b} (h : a ≤ Γ.budget c) (h' : b ≤ Γ.budget c') : a + b ≤ Γ.budget (2 + (c + c')) := by
  have := budget_le_budget (Γ := Γ) (c.le_add_right c'); have := budget_le_budget (Γ := Γ) (c'.le_add_left c)
  have := mul_budget_le_budget_add (Γ := Γ) (c := c + c') 2; omega

variable {T T' : X → (R → O → W) → (Λ → W) → E}

variable {ν : X → (R → O → W) → N}
instance : NeZero z := ⟨by have := hz.out; omega⟩

variable {baseIndex4 : Type} [Fintype X] [Fintype X'] [Fintype R] [Fintype R'] [Fintype Λ] [Fintype Λ']

variable {val : (baseIndex4 → O → W) → E} {shareChannel : (baseIndex4 ⊕ R → O → W) → (X → Λ → W) → E}

end
end FiniteConstructions
