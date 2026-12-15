/- Reading edition
Defines a rational function with simple and double poles, abstract Weierstrass coordinate
laws, division lattices and subfield-valued torsion coordinates.
-/

module
public import P.Consequences.F.FrickeTransportToScaledSuperlattices

@[expose] public section

namespace ArithmeticResults.DegreeTheory

open StatementData IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix Polynomial
open scoped MatrixGroups Classical NNReal

noncomputable def partialFractionMap {ι k : Type*} [Field k] (a c d : ι → k) (s : Finset ι) (x : k) : k :=
  x + ∑ t ∈ s, (c t / (x - a t) ^ 2 + d t / (x - a t))

noncomputable def partialFractionDenominator {ι k : Type*} [Field k] (a : ι → k) (s : Finset ι) : k[X] :=
  ∏ t ∈ s, (X - C (a t)) ^ 2

noncomputable def partialFractionNumerator {ι k : Type*} [Field k] (a c d : ι → k) (s : Finset ι) : k[X] :=
  X * partialFractionDenominator a s + ∑ t ∈ s, (C (c t) + C (d t) * (X - C (a t))) *
    ∏ u ∈ s.erase t, (X - C (a u)) ^ 2

structure WeierstrassCoordinateLaws {A K : Type*} [AddCommGroup A] [Field K] (N : AddSubgroup A) (g₂ g₃ : K)
    (X Y : A → K) : Prop where
  saturated_of_lift_base : ∀ a ∉ N, Y a ^ 2 = 4 * X a ^ 3 - g₂ * X a - g₃
  neg : ∀ a ∉ N, X (-a) = X a ∧ Y (-a) = -Y a
  periodic : ∀ a b, a - b ∈ N → X a = X b ∧ Y a = Y b
  add : ∀ a b, a ∉ N → b ∉ N → a + b ∉ N → X a ≠ X b →
    X (a + b) = ((Y a - Y b) / (X a - X b)) ^ 2 / 4 - X a - X b ∧
      Y (a + b) = -(Y a + (Y a - Y b) / (X a - X b) * (X (a + b) - X a))
  double : ∀ a ∉ N, a + a ∉ N →
    X (a + a) = ((12 * X a ^ 2 - g₂) / (2 * Y a)) ^ 2 / 4 - 2 * X a ∧
      Y (a + a) = -(Y a + (12 * X a ^ 2 - g₂) / (2 * Y a) * (X (a + a) - X a))
  fibre : ∀ a b, a ∉ N → b ∉ N → X a = X b → a - b ∈ N ∨ a + b ∈ N
  cellsFromWires : ∀ a ∉ N, Y a = 0 ↔ a + a ∈ N

def divisionLattice (M : PeriodPair) (m : ℕ) : AddSubgroup ℂ :=
  M.lattice.toAddSubgroup.comap (AddMonoidHom.mulLeft (m : ℂ))

def periodSubgroup (M : PeriodPair) (m : ℕ) : AddSubgroup (divisionLattice M m) :=
  M.lattice.toAddSubgroup.comap (divisionLattice M m).subtype

noncomputable def divisionPointX (M : PeriodPair) (K : Subfield ℂ) (m : ℕ) (a : divisionLattice M m) : K :=
  if h : M.weierstrassP a ∈ K then ⟨_, h⟩ else 0

noncomputable def divisionPointY (M : PeriodPair) (K : Subfield ℂ) (m : ℕ) (a : divisionLattice M m) : K :=
  if h : M.derivWeierstrassP a ∈ K then ⟨_, h⟩ else 0

end ArithmeticResults.DegreeTheory
