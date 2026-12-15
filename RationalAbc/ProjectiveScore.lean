import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Basic.NNReal.Basic
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.RingTheory.Coprime.Basic
/-!
# The polynomial optimization problem on the projective line

A pair of polynomials (f,g) represents the quotient g/f. Each input
point b carries a target l and a weight a. The order of agreement
with l at b determines a local score, capped at a. The total score
subtracts twice the degree of the pair. In the diagonal problem the
target at b is b itself.

Reading edition of Alpöge–Anonymous–Claude, project 11, P.M64412.
-/

open Polynomial
open scoped NNReal
noncomputable section

namespace RationalAbcReading.Preliminary.Exchange.ProjectiveScore

variable {k : Type} [Field k] {ι : Type}

-- Project 11 · P.M64412 · lines 14–16
def pairDegree (f g : k[X]) : ℕ := max f.natDegree g.natDegree

/-- The equation for a finite target v is g − vf = 0. At infinity use f = 0. -/
def targetEquation (l : OnePoint k) (f g : k[X]) : k[X] :=
  l.elim f fun v => g - C v * f

/-- The order at infinity counts missing powers up to the ambient degree D. -/
def pointOrder (b : OnePoint k) (D : ℕ) (q : k[X]) : ℕ :=
  b.elim (D - q.natDegree) fun v => rootMultiplicity v q

-- Project 11 · P.M64412 · lines 17–22
open Classical in
/-- An identically zero equation receives full credit. A nonzero
equation of order r receives min(a, 2r − a), possibly negative. -/
def localScore (a : ℕ) (b l : OnePoint k) (f g : k[X]) : ℤ :=
  if targetEquation l f g = 0 then a
  else min (a : ℤ) (2 * pointOrder b (pairDegree f g) (targetEquation l f g) - a)

def totalScore (a : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) (f g : k[X]) : ℤ :=
  ∑ v ∈ N, localScore (a v) (b v) (l v) f g - 2 * pairDegree f g

def score (a : OnePoint k → ℕ) (N : Finset (OnePoint k)) (f g : k[X]) : ℤ :=
  totalScore a N id id f g

-- Project 11 · P.M64412 · lines 23–28
open Classical in
def ratio (x y : k) : OnePoint k :=
  if x = 0 then OnePoint.infty else ((y / x : k) : OnePoint k)

/-- At infinity evaluate both polynomials at their common top degree,
so the lower-degree polynomial contributes a zero coordinate. -/
def projectiveMap (f g : k[X]) (s : OnePoint k) : OnePoint k :=
  s.elim (ratio (f.coeff (pairDegree f g)) (g.coeff (pairDegree f g)))
    fun v => ratio (f.eval v) (g.eval v)

def Maximizes (a : OnePoint k → ℕ) (N : Finset (OnePoint k)) (f g : k[X]) : Prop :=
  IsCoprime f g ∧ ∀ f' g', IsCoprime f' g' → score a N f' g' ≤ score a N f g

-- Project 11 · P.M64412 · lines 31–37
/-- Simultaneous order constraints on a pair with degree bound D. -/
def MeetsOrders (n : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) (D : ℕ) (x y : k[X]) : Prop :=
  x.natDegree ≤ D ∧ y.natDegree ≤ D ∧ ∀ v ∈ N, targetEquation (l v) x y = 0 ∨
    2 * n v ≤ pointOrder (b v) D (targetEquation (l v) x y)

/-- The finite constraints contribute factors. Infinity is handled by degree. -/
def finiteModulus (n : ι → ℕ) (N : Finset ι) (b : ι → OnePoint k) : k[X] :=
  ∏ v ∈ N, (b v).elim 1 fun c => (X - C c) ^ (2 * n v)

-- Project 11 · P.M64412 · lines 38–40
/-- Round each scaled weight down to an even integer. -/
def evenWeight (p : ℕ) (ω : OnePoint (ZMod p) → ℝ≥0) (e : ℕ) (v : OnePoint (ZMod p)) : ℕ :=
  2 * ⌊(p : ℝ≥0) ^ e * ω v / 2⌋₊

def threeNodes (p : ℕ) : Finset (OnePoint (ZMod p)) :=
  ({0, 2, 3} : Finset (ZMod p)).map ⟨(↑), OnePoint.coe_injective⟩

end RationalAbcReading.Preliminary.Exchange.ProjectiveScore
