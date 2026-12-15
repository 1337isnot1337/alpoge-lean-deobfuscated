/- Reading edition
Defines joint evaluation and frame identities, formulates specialization principles for
polynomial relations, and establishes a column permutation preserving nonzero mixed
determinants.
-/

import P.ExplicitBounds.C.ColumnExchangeNonsingularMatrices
import P.ExplicitBounds.W.WittRelationsAndHeightCriteria


section

noncomputable section

namespace ArithBounds.FrameSpecialization

open MvPolynomial

def integerRelationIdeal {γ K : Type} [CommRing K] (c : γ → K) : Ideal (MvPolynomial γ ℤ) :=
  RingHom.ker (aeval c : MvPolynomial γ ℤ →ₐ[ℤ] K)

def jointAssignment {γ ι Φ S : Type} (c : γ → S) (x : ι → S) (Θ : S) (v : Φ → S) :
    (γ ⊕ ι) ⊕ Option Φ → S :=
  Sum.elim (Sum.elim c x) fun o => o.elim Θ v

def IsMinimalAtRoot {γ ι K : Type} [CommRing K] (c : γ → K) (x : ι → K) (ϑ : K)
    (W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) : Prop :=
  ∀ a, a.degree < W.degree → evalAtRoot c x ϑ a = 0 → ∀ k, evalParamsAndVars c x (a.coeff k) =
      0

def FrameIdentities {γ Φ B S : Type} [CommRing S] {s : ℕ} (𝓜 : Construction6.FrameSpecialization γ s Φ B) (e : Φ) (c :
    γ → S)
    (T : Fin s → S) (Θ : S) (v : Φ → S) : Prop :=
  v e * evalAtRoot c T Θ (Polynomial.derivative 𝓜.W) = 1 ∧ (∀ f, v f * v (𝓜.inv f) = 1) ∧
    (∀ i, v (𝓜.fr 𝓜.root i) = T i) ∧ v (𝓜.twistedBlock 𝓜.root) = ∏ i, T i ∧
    ∀ β ≠ 𝓜.root, evalParamsAndVars c (𝓜.parentCoords v β) (𝓜.P β) = 0 ∧
      v (𝓜.u β) * evalParamsAndVars c (𝓜.parentCoords v β) (pderiv (.inr none) (𝓜.P β)) = 1 ∧
      v (𝓜.u' β) * evalParamsAndVars c (𝓜.parentCoords v β) (pderiv (.inr (some (𝓜.pos β))) (𝓜.P β)) =
          1 ∧
      v (𝓜.twistedBlock β) * v (𝓜.fr (𝓜.par β) (𝓜.pos β)) * v (𝓜.u' β) =
        -(v (𝓜.twistedBlock (𝓜.par β)) * v (𝓜.fr β (𝓜.pos β)) * v (𝓜.u β))

def IndependentVariableSpecialization : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (κ : IntermediateField ℚ K) (γ ι : Type) (c : γ → K)
    (x : ι → K), (∀ g, c g ∈ κ) → AlgebraicIndependent κ x →
    ∀ (S : Type) [CommRing S] (c' : γ → S) (x' : ι → S), vanishesOnIdeal (integerRelationIdeal c) c' →
      ∀ f, evalParamsAndVars c x f = 0 → evalParamsAndVars c' x' f = 0

def RootRelationSpecialization : Prop :=
  ∀ (K S γ ι Φ : Type) [CommRing K] [CommRing S] (dl : MvPolynomial (γ ⊕ ι) ℤ)
    (W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) (el : Φ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ))
    (c : γ → K) (x : ι → K) (ϑ : K) (v : Φ → K) (c' : γ → S) (x' : ι → S) (Θ : S) (v' : Φ → S),
    W.Monic → IsMinimalAtRoot c x ϑ W → evalAtRoot c x ϑ W = 0 →
    (∀ f, evalParamsAndVars c x dl * v f = evalAtRoot c x ϑ (el f)) →
    (∀ f, evalParamsAndVars c x f = 0 → evalParamsAndVars c' x' f = 0) → IsUnit (evalParamsAndVars c' x' dl)
        →
    evalAtRoot c' x' Θ W = 0 → (∀ f, evalParamsAndVars c' x' dl * v' f = evalAtRoot c'
        x' Θ (el f)) →
    vanishesOnIdeal (integerRelationIdeal (jointAssignment c x ϑ v)) (jointAssignment c' x' Θ v')

def FrameIdentitySpecialization : Prop :=
  ∀ (K S γ Φ B : Type) [CommRing K] [CommRing S] (s : ℕ) (𝓜 : Construction6.FrameSpecialization γ s Φ B) (e : Φ)
    (c : γ → K) (T : Fin s → K) (ϑ : K) (v : Φ → K) (c' : γ → S) (T' : Fin s → S) (Θ : S)
    (v' : Φ → S),
    vanishesOnIdeal (integerRelationIdeal (jointAssignment c T ϑ v)) (jointAssignment c' T' Θ v') →
    FrameIdentities 𝓜 e c T ϑ v → FrameIdentities 𝓜 e c' T' Θ v'

def MixedColumnPermutation : Prop :=
  ∀ (K : Type) [Field K] (s : ℕ) (M N : Matrix (Fin s) (Fin s) K), M.det ≠ 0 → N.det ≠ 0 →
    ∃ π : Equiv.Perm (Fin s),
      ∀ k : ℕ, (Matrix.of fun a i : Fin s => if (i : ℕ) < k then M a (π i) else N a i).det ≠ 0

theorem mixed_column_permutation : MixedColumnPermutation := fun _ _ _ M N hM hN =>
  ArithBounds.ColumnExchange.exists_perm_all_mixed_det_ne_zero M N hM hN

end ArithBounds.FrameSpecialization
