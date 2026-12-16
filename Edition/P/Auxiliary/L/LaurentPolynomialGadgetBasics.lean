/- Reading edition
Introduces integer Laurent polynomials in many variables with dyadic evaluation, weighted
norms, variable-range support, prefix-bounded exponent filters, gadget parameter records
and low-rank tensor factorizations used throughout the construction.
-/

module

public import P.Auxiliary.D.DyadicApproximationsBySignNetworks

@[expose] public section

open Finset

namespace AuxiliaryTheory.SignedSumProduct
noncomputable section

abbrev ExponentVector := ℕ →₀ ℤ
abbrev LaurentPoly := AddMonoidAlgebra ℤ ExponentVector

def mono (i : ℕ) (p : SignType × ℤ) : LaurentPoly := AddMonoidAlgebra.single (Finsupp.single i p.2) (p.1 : ℤ)
def monomialOf (e : ExponentVector) : LaurentPoly := AddMonoidAlgebra.single e 1

def exponentSum (e : ExponentVector) : ℤ := e.sum fun _ a => a
def exponentWeight (e : ExponentVector) : ℕ := e.sum fun _ a => a.natAbs

def weightedCoeffNorm (D : ℕ) (w : LaurentPoly) : ℝ := w.coeff.sum fun e a => |(a : ℝ)| * 2 ^ ((exponentWeight e : ℝ) / D)

def VarsInRange (lo hi : ℕ) (w : LaurentPoly) : Prop := ∀ e ∈ w.coeff.support, ∀ j ∈ e.support, lo ≤ j ∧ j < hi

open Classical in
def evalOn (P : ExponentVector → Prop) (w : LaurentPoly) : ℚ := w.coeff.sum fun e a => if P e then a * (2 : ℚ) ^ (-exponentSum e) else 0
def ev (w : LaurentPoly) : ℚ := evalOn (fun _ => True) w

def PrefixBounded (H : ℕ → ℕ) (i : ℕ) (e : ExponentVector) : Prop :=
  ∀ j < i, 0 < ∑ k ∈ range (j + 1), e k ∧ ∑ k ∈ range (j + 1), e k ≤ H j
def frameEval (H : ℕ → ℕ) (i : ℕ) (w : LaurentPoly) : ℚ := evalOn (PrefixBounded H i) w

def CloseModInt (ε a b : ℚ) : Prop := ∃ z : ℤ, |a - b - z| ≤ ε

def AgreesOffVar (i : ℕ) (g' g : LaurentPoly) : Prop :=
  ∀ P : ExponentVector → Prop, (∀ e h, P (e + Finsupp.single i h) ↔ P e) → ∀ L, evalOn P (L * g') = evalOn P (L * g)

def IsDyadicMultiple (k : ℤ) (q : ℚ) : Prop := ∃ z : ℤ, q = 2 ^ k * z

structure GadgetParams where
  e : ℕ
  b : ℕ
  ζ : ℕ
  m : ℕ

abbrev TriState := Option Bool

open Classical in
structure IsSplitGadget (D i : ℕ) (p : GadgetParams) (I : Prop) (g : TriState → LaurentPoly) : Prop where
  varsInRange : ∀ s, VarsInRange i (i + 1) (g s)
  sum : ∑ s, ev (g s) = if I then 1 else 0
  small : |ev (g (some false))| ≤ 1 / 2 ^ p.e
  pole : IsDyadicMultiple (-p.b) (ev (g (some false)))
  div : IsDyadicMultiple p.ζ (ev (g (some true)))
  norm : ∀ s, weightedCoeffNorm D (g s) ≤ 2 ^ p.m

structure Frame where
  H : ℕ → ℕ
  D : ℕ
  s : ℕ
  Δ : ℕ
  D_pos : 0 < D

def Frame.Flat (Frame2 : Frame) (i i' h : ℕ) : Prop :=
  1 ≤ i ∧ Frame2.H (i - 1) ≤ h ∧ ∀ j, i ≤ j → j < i' → Frame2.H j = h
lemma Frame.Flat.sub2 {Frame2 : Frame} {i i' h j j' : ℕ} (H : Frame2.Flat i i' h) (h1 : i ≤ j) (h2 : j ≤ i') (h3 : j' ≤ i') :
    Frame2.Flat j j' h := by
  obtain ⟨a, b, c⟩ := H
  refine ⟨by omega, ?_, fun k p q => c k (by omega) (by omega)⟩
  rcases h1.eq_or_lt with rfl | l
  exacts [b, (c _ (by omega) (by omega)).le]

def GadgetParams.AdmissibleScale (p : GadgetParams) (h u σ : ℕ) : Prop := h + 2 * u ≤ p.e * σ ∧ h + p.b * u ≤ p.ζ * σ

def HasRankAtMost {X Y : Type} (n : ℝ) (T : X → Y → LaurentPoly) : Prop :=
  ∃ (M : Type) (_ : Fintype M) (A : M → X → LaurentPoly) (B : M → Y → LaurentPoly), (Fintype.card M : ℝ) ≤ n ∧
    ∀ x y, T x y = ∑ m, A m x * B m y

end
end AuxiliaryTheory.SignedSumProduct
