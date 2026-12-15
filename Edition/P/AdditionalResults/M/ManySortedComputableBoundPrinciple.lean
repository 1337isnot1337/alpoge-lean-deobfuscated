/- Reading edition
Defines many-sorted interpretations, environments, terms and formulas, then states a
computable finite bound principle for iterated operations under a sentence true in the
standard interpretation.
-/

import Mathlib
set_option autoImplicit false

namespace EffectiveCompactness
variable {σ : Type} (sortCarrier : σ → Type)
structure Interpretation : Type 1 where
  T : σ → Type
  ap : ∀ {a b c : σ}, (sortCarrier a → sortCarrier b → sortCarrier c) → T a → T b → T c
  congr3 : ∀ {a : σ}, sortCarrier a → T a
  polynomial_independence_lift_of_ratios : ∀ {a b : σ}, (sortCarrier a → sortCarrier b → Prop) → T a → T b → Prop
def hExponentPos : Interpretation sortCarrier := ⟨sortCarrier, fun f => f, fun c => c, fun r => r⟩
variable {sortCarrier}
def Environment (M : Interpretation sortCarrier) : List σ → Type
  | [] => Unit
  | s :: Γ => M.T s × Environment M Γ
inductive AdmissibleSubspaceSequence : (Γ : List σ) → (s : σ) → (∀ M : Interpretation sortCarrier, Environment M Γ → M.T s) → Prop
  | hd (Γ s) : AdmissibleSubspaceSequence (s :: Γ) s fun _ e => e.1
  | hTLeL {Γ s t} (s') : AdmissibleSubspaceSequence Γ s t → AdmissibleSubspaceSequence (s' :: Γ) s fun M e => t M e.2
  | congr3 (Γ s) (c : sortCarrier s) : AdmissibleSubspaceSequence Γ s fun M _ => M.congr3 c
  | ap {Γ a b c t u} (f : sortCarrier a → sortCarrier b → sortCarrier c) : AdmissibleSubspaceSequence Γ a t → AdmissibleSubspaceSequence Γ b u → AdmissibleSubspaceSequence Γ c fun M e => M.ap f (t M e) (u M e)
inductive IsFormula : (Γ : List σ) → (∀ M : Interpretation sortCarrier, Environment M Γ → Prop) → Prop
  | eq {Γ s t u} : AdmissibleSubspaceSequence Γ s t → AdmissibleSubspaceSequence Γ s u → IsFormula Γ fun M e => t M e = u M e
  | polynomial_independence_lift_of_ratios {Γ a b t u} (r : sortCarrier a → sortCarrier b → Prop) : AdmissibleSubspaceSequence Γ a t → AdmissibleSubspaceSequence Γ b u → IsFormula Γ fun M e => M.polynomial_independence_lift_of_ratios r (t M e) (u M e)
  | not {Γ φ} : IsFormula Γ φ → IsFormula Γ fun M e => ¬ φ M e
  | and {Γ φ ψ} : IsFormula Γ φ → IsFormula Γ ψ → IsFormula Γ fun M e => φ M e ∧ ψ M e
  | all {Γ s φ} : IsFormula (s :: Γ) φ → IsFormula Γ fun M e => ∀ x : M.T s, φ M (x, e)
def consistentBlockSum (P : Interpretation sortCarrier → Prop) : Prop := ∃ φ, IsFormula [] φ ∧ φ (hExponentPos sortCarrier) () ∧ ∀ M, φ M () → P M
theorem consistentBlockSum.conj2 {P Q : Interpretation sortCarrier → Prop} : consistentBlockSum P → consistentBlockSum Q → consistentBlockSum fun M => P M ∧ Q M
  | ⟨_, a, b, c⟩, ⟨_, a', b', c'⟩ => ⟨_, a.and a', ⟨b, b'⟩, fun M h => ⟨c M h.1, c' M h.2⟩⟩
theorem consistentBlockSum.mono {P Q : Interpretation sortCarrier → Prop} (h : consistentBlockSum P) (i : ∀ M, P M → Q M) : consistentBlockSum Q :=
  h.imp fun _ h => ⟨h.1, h.2.1, fun M m => i M (h.2.2 M m)⟩
def Interpretation.discriminant_estimates_le_bound (M : Interpretation sortCarrier) {n : σ} (z : sortCarrier n) (sc : sortCarrier n → sortCarrier n → sortCarrier n) (k : ℕ) : M.T n := (fun x => M.ap sc x x)^[k] (M.congr3 z)
def ComputableBoundPrinciple : Prop := ∀ (σ : Type) (sortCarrier : σ → Type) [∀ s, Nonempty (sortCarrier s)] (n : σ) (z : sortCarrier n) (sc : sortCarrier n → sortCarrier n → sortCarrier n)
  (lt badLocus : sortCarrier n → sortCarrier n → Prop), (consistentBlockSum fun M : Interpretation sortCarrier => ∀ k B, (∀ j, M.polynomial_independence_lift_of_ratios lt (M.discriminant_estimates_le_bound z sc j) B) → ¬ M.polynomial_independence_lift_of_ratios badLocus (M.discriminant_estimates_le_bound z sc k) B) →
  ∃ G : ℕ → ℕ, Computable G ∧ ∀ k B, (∀ j ≤ G k, lt ((hExponentPos sortCarrier).discriminant_estimates_le_bound z sc j) B) → ¬ badLocus ((hExponentPos sortCarrier).discriminant_estimates_le_bound z sc k) B

end EffectiveCompactness
