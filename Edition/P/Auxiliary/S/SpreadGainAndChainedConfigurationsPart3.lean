/- Reading edition
Defines replicated tensors and the property that spreading positions raises every flat
value by a multiple of the half-perimeter, plus layered integrals of log fiber sizes and
symmetric chained configuration structures.
-/

module

public import P.Auxiliary.S.SymmetricTaggingValuationGainPart2

@[expose] public section

open Finset
noncomputable section
namespace AuxiliaryTheory.PlanarValuation
open Flat (halfSupportIntegral)
variable {V : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]

def replicate3 (T : (∀ v, X v) → ℚ) (A : Type) (z : ∀ p : V × A, X p.1) : ℚ :=
  open Classical in ∑ x : ∀ v, X v, if ∀ p, z p = x p.1 then T x else 0

def HasSpreadGain (G : Flat) (T : (∀ v, X v) → ℚ) (y : V → EuclideanPlane) (c : ℝ) : Prop :=
  ∀ (A : Type) [Fintype A] [DecidableEq A] [Nonempty A] (k : A → EuclideanPlane),
    G.val (mkLabeled T y) + c * halfSupportIntegral k ≤ G.val (mkLabeled (replicate3 T A) fun p => y p.1 + k p.2)

def HasUniformSpreadGain (T : (∀ v, X v) → ℚ) (y : V → EuclideanPlane) (f₀ c : ℝ) : Prop :=
  ∀ G : Flat, f₀ ≤ G.val (mkLabeled T y) → HasSpreadGain G T y c

section chain
variable {E : Type} [Fintype E] [DecidableEq E] {X : Bool ⊕ E → Type} [∀ v, Fintype (X v)]

def trapezoidPositions (ξ : E → ℝ) (L : ℝ) : Bool ⊕ E → EuclideanPlane
  | .inl false => 0
  | .inl true => !₂[0, L]
  | .inr e => !₂[ξ e, 0]

open Classical in
def logFiberCard (T : (∀ v, X v) → ℚ) (v : Bool ⊕ E) : ℝ := Real.log #{a : X v | ∃ x, T x ≠ 0 ∧ x v = a}

def layerIntegral (T : (∀ v, X v) → ℚ) (ξ : E → ℝ) : ℝ :=
  (∫ s in Set.Ioi (0 : ℝ), ⨆ e, if s ≤ ξ e then logFiberCard T (.inr e) else 0) / 2

structure ChainedSymmetricConfig (T : (∀ v, X v) → ℚ) (ξ : E → ℝ) (Y : ℝ) (Γ : Type) [Group Γ]
    (ρ : ∀ v, Γ →* Equiv.Perm (X v)) : Prop where
  ne : T ≠ 0
  hYNonneg3 : 0 ≤ Y
  range : ∀ e, 0 ≤ ξ e ∧ ξ e ≤ Y
  reindex_pullback : ∀ x x', T x ≠ 0 → T x' ≠ 0 → x (.inl false) = x' (.inl false) → ∀ e, x (.inr e) = x' (.inr e)
  chain : ∀ x x', T x ≠ 0 → T x' ≠ 0 → ∀ e e', ξ e ≤ ξ e' → x (.inr e) = x' (.inr e) → x (.inr e') = x' (.inr e')
  inv : ∀ g x, T (fun v => ρ v g (x v)) = T x
  trans : ∀ (s : Bool) x x', T x ≠ 0 → T x' ≠ 0 → ∃ g, ρ (.inl s) g (x (.inl s)) = x' (.inl s)

end chain

end AuxiliaryTheory.PlanarValuation
