/- Reading edition
Project 02 · P.M58841

An IntegerValuedPlace comes with a uniformizer of order one. Every positive
natural number has order zero. By convention ord 0 = 0, so poleOrder 0 = 0.
HasOrderAtLeast admits zero at every level. In particular, each center c ∈ I
belongs to its own cluster because c − c = 0.

The predicate isNontrivialCluster allows the starting level ρ. The sum F
uses nontrivialClustersByLevel, which takes ρ < l ≤ σ. At a fixed level
equal clusters count once, even if they have several centers. The same
cluster can contribute again at a different level.

One field of Flat bounds the order of Δ e from above. Given the degree N,
a homogeneous Δ that is nonzero somewhere and η > 0, choose u ≠ 0 and
M ≥ 1 once for all v ∈ 𝒱. At each v one can then choose e ∈ v.T k
preserving the valuation ring, with Δ e ≠ 0. Both e and the right hand
side of the inequality may depend on v.

The separate logDifferentialDependence criterion uses the span of logarithmic
differentials over each valuation ring of L containing the image of k.
-/

import Mathlib

noncomputable section

open Polynomial Finset
open scoped Classical

namespace ArithmeticCore.hasBasicBound

structure IntegerValuedPlace (K : Type) [Field K] where
  ord : K → ℤ
  π : K
  pi_ne_zero : π ≠ 0
  ordPi : ord π = 1
  zero : ord 0 = 0
  mul : ∀ a b, a ≠ 0 → b ≠ 0 → ord (a * b) = ord a + ord b
  add : ∀ a b, a ≠ 0 → b ≠ 0 → a + b ≠ 0 → min (ord a) (ord b) ≤ ord (a + b)
  nat : ∀ n : ℕ, n ≠ 0 → ord (n : K) = 0

variable {k K L : Type} [Field k] [Field K] [Field L] [Algebra k K]

namespace IntegerValuedPlace

variable (v : IntegerValuedPlace K)

def HasOrderAtLeast (n : ℤ) (a : K) : Prop := a = 0 ∨ n ≤ v.ord a

def poleOrder (a : K) : ℤ := max 0 (-v.ord a)

def taylorOrderBound (c : K) (l n : ℤ) (h : K[X]) : Prop :=
  ∀ j : ℕ, v.HasOrderAtLeast (n - j * l) ((taylor c h).coeff j)

def clusterAt (I : Finset K) (c : K) (l : ℤ) : Finset K :=
  I.filter fun x => v.HasOrderAtLeast l (x - c)

def pairwiseOrderBounds (I : Finset K) (ρ σ : ℤ) : Prop :=
  ∀ x ∈ I, ∀ y ∈ I, x ≠ y → ρ ≤ v.ord (x - y) ∧ v.ord (x - y) ≤ σ

def nontrivialClustersByLevel (I : Finset K) (ρ σ : ℤ) : Finset (ℤ × Finset K) :=
  ((Ioc ρ σ ×ˢ I).image fun p => (p.1, v.clusterAt I p.2 p.1)).filter fun E => 2 ≤ #E.2

def isNontrivialCluster (I : Finset K) (ρ : ℤ) (c : K) (l : ℤ) : Prop :=
  c ∈ I ∧ ρ ≤ l ∧ 2 ≤ #(v.clusterAt I c l)

def up (I : Finset K) (ρ : ℤ) (μ : ℤ × Finset K → ℤ) (c : K) (l : ℤ) : ℤ :=
  ∑ i ∈ Ioc ρ l, μ (i, v.clusterAt I c i)

def maxAbsDiffOrder (I : Finset K) : ℕ := (I ×ˢ I).sup fun p => (v.ord (p.1 - p.2)).natAbs

def T (k : Type) [Field k] [Algebra k K] : Set (Derivation k K K) :=
  {e | ∀ a, v.HasOrderAtLeast 0 a → v.HasOrderAtLeast 0 (e a)}

def Over [Algebra K L] (V : ValuationSubring L) : Prop :=
  ∀ a : K, algebraMap K L a ∈ V ↔ v.HasOrderAtLeast 0 a

end IntegerValuedPlace

def wt (c : ℝ) (n j : ℕ) : ℝ := if 2 ≤ j ∧ j < n then j * (n + 1 - j) / n - c else 0

def IntegerValuedPlace.F (v : IntegerValuedPlace K) (c : ℝ) (I : Finset K) : ℝ :=
  ∑ E ∈ v.nontrivialClustersByLevel I (-v.maxAbsDiffOrder I) (v.maxAbsDiffOrder I),
    wt c #I #E.2

inductive IsHomogeneousDerivationPolynomial : ℕ → (Derivation k K K → K) → Prop
  | const (a : K) : IsHomogeneousDerivationPolynomial 0 fun _ => a
  | lin (x : K) : IsHomogeneousDerivationPolynomial 1 fun e => e x
  | zero (n : ℕ) : IsHomogeneousDerivationPolynomial n fun _ => 0
  | add {n : ℕ} {f g : Derivation k K K → K} :
      IsHomogeneousDerivationPolynomial n f → IsHomogeneousDerivationPolynomial n g →
      IsHomogeneousDerivationPolynomial n fun e => f e + g e
  | mul {m n : ℕ} {f g : Derivation k K K → K} :
      IsHomogeneousDerivationPolynomial m f → IsHomogeneousDerivationPolynomial n g →
      IsHomogeneousDerivationPolynomial (m + n) fun e => f e * g e

def logDifferentialSpan (k : Type) [Field k] [Algebra k L] (V : ValuationSubring L) :
    Submodule V Ω[L⁄k] :=
  Submodule.span V (Set.range fun a : L => a⁻¹ • KaehlerDifferential.D k L a)

def logDifferentialDependence : Prop :=
  ∀ (k L Λ : Type) [Field k] [CharZero k] [Field L] [Algebra k L] [Fintype Λ] (τ : Λ → Ω[L⁄k]) (m : ℕ)
  (s : L) (y : Option Λ → L), (⊤ : IntermediateField k L).FG → LinearIndependent L τ → 1 ≤ m → s ≠ 0 →
  (∀ V : ValuationSubring L, (∀ a, algebraMap k L a ∈ V) → ∃ c : Λ → L,
    (∀ i, c i ≠ 0 ∧ (c i)⁻¹ • τ i ∈ logDifferentialSpan k V) ∧
    s * ∏ i, c i ^ m ∈ V ∧ ∀ j, (s * ∏ i, c i ^ m) * y j ∈ V) → ¬ AlgebraicIndependent k y

def IntegerValuedPlace.sumPoleOrders (v : IntegerValuedPlace K) (Z : Finset K) : ℝ :=
  ∑ z ∈ Z, (v.poleOrder z : ℝ)

variable (k) in
structure Flat (Z : Finset K) (γ : IntegerValuedPlace K → ℕ)
    (𝒱 : Set (IntegerValuedPlace K)) : Prop where
  bdd : ∀ a : K, ∃ M : ℤ, ∀ v ∈ 𝒱, |v.ord a| ≤ M
  dual : ∀ v ∈ 𝒱, ∀ w : Ω[K⁄k], (∀ e ∈ v.T k, v.HasOrderAtLeast 0 (e.liftKaehlerDifferential w)) →
    ∃ (n : ℕ) (a b : Fin n → K), (∀ i, v.HasOrderAtLeast 0 (a i) ∧ v.HasOrderAtLeast 0 (b i)) ∧
      w = ∑ i, a i • KaehlerDifferential.D k K (b i)
  exists_uniform_derivation_order_bound :
    ∀ (N : ℕ) (Δ : Derivation k K K → K), IsHomogeneousDerivationPolynomial N Δ →
    (∃ e, Δ e ≠ 0) → ∀ η : ℝ, 0 < η →
    ∃ (u : K) (M : ℕ), u ≠ 0 ∧ 1 ≤ M ∧
    ∀ v ∈ 𝒱, ∃ e ∈ v.T k, Δ e ≠ 0 ∧
      (v.ord (Δ e) : ℝ) ≤ v.ord u / M + N * γ v + η * v.sumPoleOrders Z
  fib : ∀ S : Finset K, ∃ k' : IntermediateField k K, (∃ z ∈ Z, Transcendental k' z) ∧
    ∀ V : ValuationSubring K, (∀ a ∈ k', a ∈ V) → (∀ a ∈ S, a ∈ V) ∨ ∃ v ∈ 𝒱, v.Over V

end ArithmeticCore.hasBasicBound
