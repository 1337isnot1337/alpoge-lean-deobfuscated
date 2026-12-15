/- Reading edition
Defines many-sorted interpretations, environments, terms and formulas, then states a
computable finite bound principle for iterated operations under a sentence true in the
standard interpretation.
-/

import Mathlib
set_option autoImplicit false

namespace EffectiveCompactness
variable {σ : Type} (SubmoduleReindexing : σ → Type)
structure Interpretation : Type 1 where
  T : σ → Type
  ap : ∀ {a b c : σ}, (SubmoduleReindexing a → SubmoduleReindexing b → SubmoduleReindexing c) → T a → T b → T c
  height_bound_of_offdiag : ∀ {a : σ}, SubmoduleReindexing a → T a
  progression2 : ∀ {a b : σ}, (SubmoduleReindexing a → SubmoduleReindexing b → Prop) → T a → T b → Prop
def hExponentPos : Interpretation SubmoduleReindexing := ⟨SubmoduleReindexing, fun f => f, fun c => c, fun r => r⟩
variable {SubmoduleReindexing}
def Environment (M : Interpretation SubmoduleReindexing) : List σ → Type
  | [] => Unit
  | s :: Γ => M.T s × Environment M Γ
inductive AdmissibleSubspaceSequence : (Γ : List σ) → (s : σ) → (∀ M : Interpretation SubmoduleReindexing, Environment M Γ → M.T s) → Prop
  | hd (Γ s) : AdmissibleSubspaceSequence (s :: Γ) s fun _ e => e.1
  | hTLeL {Γ s t} (s') : AdmissibleSubspaceSequence Γ s t → AdmissibleSubspaceSequence (s' :: Γ) s fun M e => t M e.2
  | height_bound_of_offdiag (Γ s) (c : SubmoduleReindexing s) : AdmissibleSubspaceSequence Γ s fun M _ => M.height_bound_of_offdiag c
  | ap {Γ a b c t u} (f : SubmoduleReindexing a → SubmoduleReindexing b → SubmoduleReindexing c) : AdmissibleSubspaceSequence Γ a t → AdmissibleSubspaceSequence Γ b u → AdmissibleSubspaceSequence Γ c fun M e => M.ap f (t M e) (u M e)
inductive IsFormula : (Γ : List σ) → (∀ M : Interpretation SubmoduleReindexing, Environment M Γ → Prop) → Prop
  | eq {Γ s t u} : AdmissibleSubspaceSequence Γ s t → AdmissibleSubspaceSequence Γ s u → IsFormula Γ fun M e => t M e = u M e
  | progression2 {Γ a b t u} (r : SubmoduleReindexing a → SubmoduleReindexing b → Prop) : AdmissibleSubspaceSequence Γ a t → AdmissibleSubspaceSequence Γ b u → IsFormula Γ fun M e => M.progression2 r (t M e) (u M e)
  | not {Γ φ} : IsFormula Γ φ → IsFormula Γ fun M e => ¬ φ M e
  | and {Γ φ ψ} : IsFormula Γ φ → IsFormula Γ ψ → IsFormula Γ fun M e => φ M e ∧ ψ M e
  | all {Γ s φ} : IsFormula (s :: Γ) φ → IsFormula Γ fun M e => ∀ x : M.T s, φ M (x, e)
def consistentBlockSum (P : Interpretation SubmoduleReindexing → Prop) : Prop := ∃ φ, IsFormula [] φ ∧ φ (hExponentPos SubmoduleReindexing) () ∧ ∀ M, φ M () → P M
theorem consistentBlockSum.conj2 {P Q : Interpretation SubmoduleReindexing → Prop} : consistentBlockSum P → consistentBlockSum Q → consistentBlockSum fun M => P M ∧ Q M
  | ⟨_, a, b, c⟩, ⟨_, a', b', c'⟩ => ⟨_, a.and a', ⟨b, b'⟩, fun M h => ⟨c M h.1, c' M h.2⟩⟩
theorem consistentBlockSum.mono {P Q : Interpretation SubmoduleReindexing → Prop} (h : consistentBlockSum P) (i : ∀ M, P M → Q M) : consistentBlockSum Q :=
  h.imp fun _ h => ⟨h.1, h.2.1, fun M m => i M (h.2.2 M m)⟩
def Interpretation.discriminant_estimates_le_bound (M : Interpretation SubmoduleReindexing) {n : σ} (z : SubmoduleReindexing n) (sc : SubmoduleReindexing n → SubmoduleReindexing n → SubmoduleReindexing n) (k : ℕ) : M.T n := (fun x => M.ap sc x x)^[k] (M.height_bound_of_offdiag z)
def ComputableBoundPrinciple : Prop := ∀ (σ : Type) (SubmoduleReindexing : σ → Type) [∀ s, Nonempty (SubmoduleReindexing s)] (n : σ) (z : SubmoduleReindexing n) (sc : SubmoduleReindexing n → SubmoduleReindexing n → SubmoduleReindexing n)
  (lt badLocus : SubmoduleReindexing n → SubmoduleReindexing n → Prop), (consistentBlockSum fun M : Interpretation SubmoduleReindexing => ∀ k B, (∀ j, M.progression2 lt (M.discriminant_estimates_le_bound z sc j) B) → ¬ M.progression2 badLocus (M.discriminant_estimates_le_bound z sc k) B) →
  ∃ G : ℕ → ℕ, Computable G ∧ ∀ k B, (∀ j ≤ G k, lt ((hExponentPos SubmoduleReindexing).discriminant_estimates_le_bound z sc j) B) → ¬ badLocus ((hExponentPos SubmoduleReindexing).discriminant_estimates_le_bound z sc k) B

end EffectiveCompactness
