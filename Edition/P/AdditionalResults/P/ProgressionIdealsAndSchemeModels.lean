/- Reading edition
Defines arithmetic progressions, ideals of polynomials vanishing on all scalings of a
point sequence along a set, stability of such ideals under refining progressions, and a
structure modelling a projective map on a variety by a scheme.
-/

import Mathlib
import P.AdditionalResults.O.OrbitZeroSetProofSkeleton

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace BoundContext
open MvPolynomial ArithmeticBackground

noncomputable section

def arithProgression (a b : ℕ) : Set ℕ := {n | ∃ j : ℕ, n = a + b * j}

def coneVanishingIdeal3 {ι : Type} (p : ℕ → ι → Qbar) (s : Set ℕ) : Ideal (MvPolynomial ι Qbar) :=
  ⨅ n ∈ s, ⨅ c : Qbar, RingHom.ker (eval (c • p n))

def isStableProgression {ι : Type} (p : ℕ → ι → Qbar) (a b : ℕ) : Prop :=
  0 < b ∧ ∀ a' b' : ℕ, 0 < b' → coneVanishingIdeal3 p (arithProgression (a + b * a') (b * b')) = coneVanishingIdeal3 p (arithProgression a b)

def applyEndomorphism2 {N d : ℕ} (f : ProjectiveEndomorphism N d) (v : Fin (N + 1) → Qbar) : Fin (N + 1) → Qbar := fun i => eval v (f.F i)

structure OrbitSchemeModel {N : ℕ} (𝔭 : Ideal (MvPolynomial (Fin (N + 1)) Qbar))
    (g : (Fin (N + 1) → Qbar) → Fin (N + 1) → Qbar) where
  S : Scheme2 Qbar
  pr : (S.ι → Qbar) → Fin (N + 1) → Qbar
  lift : ∀ v : Fin (N + 1) → Qbar, (∀ A ∈ 𝔭, eval v A = 0) → ∃ z, S.On2 z ∧ ∃ c : Qbar, c ≠ 0 ∧ pr z = c • v
  comm : ∀ z, S.On2 z → ∃ c : Qbar, c ≠ 0 ∧ pr (S.map_mem2 z) = c • g (pr z)
  pull : ∀ (m : ℕ) (A : MvPolynomial (Fin (N + 1)) Qbar), A.IsHomogeneous m → A ∉ 𝔭 → ∃ (m' : ℕ) (P : S.R),
    P.IsHomogeneous m' ∧ P ∉ S.I ∧ ∀ z, S.On2 z → eval (pr z) A = 0 → eval z P = 0
  push : ∀ (m : ℕ) (P : S.R), P.IsHomogeneous m → P ∉ S.I → ∃ (m' : ℕ) (A : MvPolynomial (Fin (N + 1)) Qbar),
    A.IsHomogeneous m' ∧ A ∉ 𝔭 ∧ ∀ z, S.On2 z → eval z P = 0 → eval (pr z) A = 0

end
end BoundContext
