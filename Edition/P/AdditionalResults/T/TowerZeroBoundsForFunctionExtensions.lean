/- Reading edition
Defines tower bounds for finite sets of qualifying common zeros and formulates their
preservation under algebraic extensions and bounded matrix differential systems.
-/

import P.AdditionalResults.P.PfaffianCountingProofFramework

set_option autoImplicit false
noncomputable section
namespace GrowthBounds
open PfaffianCounting

abbrev ComplexFunction (ι : Type) := (ι → ℝ) → ℂ
section
variable {I : Type} [Fintype I] [DecidableEq I]
def ComplexDegreeBound (L : List (hasGraphSizeBound I)) (D : ℕ) (f : ComplexFunction I) : Prop :=
  (fun x => (f x).re) ∈ W L ^ D ∧ (fun x => (f x).im) ∈ W L ^ D
def Ext {ν : Type} (L : List (hasGraphSizeBound I)) (F : ν → ComplexFunction I) (L' : List (hasGraphSizeBound I)) : Prop :=
  ∀ f ∈ L', f ∈ L ∨ ∃ a, f = (fun x => (F a x).re) ∨ f = fun x => (F a x).im
def wittAdditionPullback {κ : Type} {n : ℕ} (e : Fin n × I ↪ κ) (L : List (hasGraphSizeBound I)) : List (hasGraphSizeBound κ) :=
  (List.finRange n).flatMap fun i => L.map (pull fun j => e (i, j))
def TowerZeroBound (L : List (hasGraphSizeBound I)) (c b : ℕ) : Prop :=
  ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (n : ℕ) (e : Fin n × I ↪ κ) (S : ℕ) (H : κ → hasGraphSizeBound κ) (P : Finset (κ → ℝ)),
    b ≤ S → Fintype.card κ ≤ S → n ≤ S → (∀ i, H i ∈ W (wittAdditionPullback e L) ^ S) →
    (∀ p ∈ P, (∀ i, H i p = 0) ∧ weightedSimplex H p) → P.card ≤ slotDegree c S
def IsSmoothComplexFunction (f : ComplexFunction I) : Prop := ∀ k : ℕ, ContDiff ℝ k f
def complexPartial (j : I) (f : ComplexFunction I) : ComplexFunction I := fun x => fderiv ℝ f x (Pi.single j 1)
end

def InitialChainZeroBound : Prop := ∀ (I : Type) [Fintype I] [DecidableEq I] (L : List (hasGraphSizeBound I)) (b : ℕ), 16 ≤ b → L.length ≤ b →
  IsPfaffianChain b L → TowerZeroBound L 4 b
def AlgebraicExtensionZeroBound : Prop := ∀ (I : Type) [Fintype I] [DecidableEq I] (L L' : List (hasGraphSizeBound I)) (c b : ℕ) (ν : Type) [Fintype ν]
  (φ : ν → ComplexFunction I) (q : ν → ℕ → ComplexFunction I), 16 ≤ b → TowerZeroBound L c b → (∀ f ∈ L, Condition f) → Fintype.card ν ≤ b → (∀ a, IsSmoothComplexFunction (φ a)) →
  (∀ a k, ComplexDegreeBound L b (q a k)) → (∀ a x, ∑ k ∈ Finset.range (b + 1), q a k x * φ a x ^ k = 0) →
  (∀ a, Dense {x | ∑ k ∈ Finset.range b, (k + 1) * q a (k + 1) x * φ a x ^ k ≠ 0}) → Ext L φ L' → TowerZeroBound L' (c + 1) b
def GaloisAnnihilatorHeightBound : Prop := ∀ (I : Type) [Fintype I] [DecidableEq I] (L L' : List (hasGraphSizeBound I)) (c b : ℕ) (r μ : Type) [Fintype r]
  [DecidableEq r] [Fintype μ] (G G' : (I → ℝ) → Matrix r r ℂ) (Ω : I → (I → ℝ) → Matrix r r ℂ) (ψ : μ → hasGraphSizeBound I),
  16 ≤ b → 2 ≤ c → TowerZeroBound L c b → HasBoundedPartials b L → Fintype.card r ≤ b → Fintype.card μ ≤ b →
  (∀ a a', IsSmoothComplexFunction fun x => G x a a') → (∀ j a a', ComplexDegreeBound L b fun x => Ω j x a a') →
  (∀ j x a a', complexPartial j (fun y => G y a a') x = (G x * Ω j x) a a') →
  (∀ x, G x * G' x = 1 ∧ ∀ a a', ‖G x a a'‖ ≤ b ∧ ‖G' x a a'‖ ≤ b) →
  (∀ l, ψ l ∈ W L ^ b ∧ ∀ x, |ψ l x| ≤ b) →
  (∀ x ξ a a', ‖fderiv ℝ (fun y => G y a a') x ξ‖ ≤ b * ∑ l, |fderiv ℝ (ψ l) x ξ|) →
  Ext L (fun (p : r × r) x => G x p.1 p.2) L' → TowerZeroBound L' (c + 4) b
def SchemeClassFromZeroBound : Prop := ∀ (I : Type) [Fintype I] [DecidableEq I] (L : List (hasGraphSizeBound I)) (c b : ℕ), 16 ≤ b → 2 ≤ c → HasBoundedPartials b L →
  TowerZeroBound L c b → ∃ K : SchemeClass c, ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (e : I ↪ κ) (S : ℕ), b ≤ S → Fintype.card κ ≤ S →
    K.ok S (L.map (pull e))
def ComplexDegreeClosureRules : Prop := ∀ (I : Type) [Fintype I] [DecidableEq I] (L : List (hasGraphSizeBound I)) (D D' : ℕ) (f f' : ComplexFunction I),
  (∀ z : ℂ, ComplexDegreeBound L D fun _ => z) ∧ (∀ u ∈ W L ^ D, ComplexDegreeBound L D fun x => (u x : ℂ)) ∧
  (ComplexDegreeBound L D f → (D ≤ D' → ComplexDegreeBound L D' f) ∧ (ComplexDegreeBound L D f' → ComplexDegreeBound L D (f + f')) ∧ (ComplexDegreeBound L D' f' → ComplexDegreeBound L (D + D') (f * f')) ∧
    (fun x => ‖f x‖ ^ 2) ∈ W L ^ (2 * D) ∧ (∀ L', (∀ u ∈ L, u ∈ L') → ComplexDegreeBound L' D f) ∧
    ∀ α, HasBoundedPartials α L → IsSmoothComplexFunction f ∧ ∀ j, ComplexDegreeBound L (D + α) (complexPartial j f)) ∧
  (∀ (ν : Type) (F : ν → ComplexFunction I) (P : MvPolynomial ν ℂ), (∀ a, ComplexDegreeBound L D (F a)) → P.totalDegree ≤ D' →
    ComplexDegreeBound L (D' * D) fun x => MvPolynomial.eval (fun a => F a x) P) ∧
  ∀ (ν : Type) [Fintype ν] (F : ν → ComplexFunction I), ∃ L', Ext L F L' ∧ (∀ u ∈ L, u ∈ L') ∧ (∀ a, ComplexDegreeBound L' 1 (F a)) ∧
    (HasBoundedPartials D L → (∀ a, IsSmoothComplexFunction (F a) ∧ ∀ j, ComplexDegreeBound L' D (complexPartial j (F a))) → HasBoundedPartials D L')

end GrowthBounds
