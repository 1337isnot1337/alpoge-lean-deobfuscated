import RationalAbc.LocalEstimate.Constraints
import RationalAbc.UniformTransfer

/-!
# The local selection problem

A rule asks for an inequality between lengths of pairs of lattice expressions.
There are two types of atom. An atPoint test prescribes vanishing after translation
by an integer Witt point. A weightCut bounds the weighted degree. The space
attached to a join is an intersection. A meet gives a sum of submodules.

The local theorem must choose primes so that one length function satisfies
all the rules at once, for each compatible choice of representatives.
This file gives the precise conditions used in preliminary prime selection.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open scoped NNReal
open MvPolynomial
open RationalAbcReading.Auxiliary RationalAbcReading.Certificates
open RationalAbcReading.UniformTransfer RationalAbcReading.WeightedPoint
open RationalAbcReading.WeightedCount.Support

noncomputable section

namespace RationalAbcReading.LocalEstimate

-- Project 11 · P.M41727 · lines 18–21
namespace LatticeExpression
variable {α : Type}
instance : Max (LatticeExpression α) := ⟨sup⟩
instance : Min (LatticeExpression α) := ⟨inf⟩

-- Project 11 · P.M41727 · lines 31–35
def All (q : α → Prop) : LatticeExpression α → Prop
  | atom a => q a
  | sup x y => x.All q ∧ y.All q
  | inf x y => x.All q ∧ y.All q
def joinList (x₀ : LatticeExpression α) (l : List (LatticeExpression α)) : LatticeExpression α := l.foldr sup x₀
end LatticeExpression

-- Project 11 · P.M56484 · lines 18–26
namespace Constraint
variable {ι V : Type}
def Bounded (k : ℕ) : Constraint ι V → Prop
  | .atPoint _ T θ => T.Nonempty ∧ 0 ≤ θ ∧ θ ≤ k
  | .weightCut ω γ => (∀ l, ω l ≤ 1) ∧ (∃ l, 1 / 2 ≤ ω l) ∧ 0 ≤ γ ∧ γ ≤ k
def Supported (A : Set V) : Constraint ι V → Prop
  | .atPoint z _ _ => z ∈ A
  | .weightCut _ _ => True
end Constraint

end RationalAbcReading.LocalEstimate

namespace RationalAbcReading.Preliminary

open RationalAbcReading.LocalEstimate
  (LatticeExpression Constraint weightBelow truncatedSpace translatedWeightAbove truncatedConstraints)

-- Project 11 · P.M52671 · lines 14–17
def leafCount {α : Type} : LatticeExpression α → ℕ
  | .atom _ => 1
  | .sup x y => leafCount x + leafCount y
  | .inf x y => leafCount x + leafCount y

-- Project 11 · P.M56484 · lines 37–76
structure Factor (ι V : Type) where
  ϖ : ι
  g : ℝ
  P : LatticeExpression (Constraint ι V)

structure Rule (ι V : Type) where
  z : V
  T : Finset ι
  θ : ℝ
  ω : ι → ℝ≥0
  γ : ℝ
  pl : List (Factor ι V)

-- The rule compares a test at z with a cutoff joined to one expression
-- per factor. Each factor contributes its own slot ϖ.
def Rule.S {ι V : Type} (r : Rule ι V) : LatticeExpression (Constraint ι V) := .atom (.atPoint r.z r.T r.θ)
def Rule.K {ι V : Type} (o : V) (r : Rule ι V) : LatticeExpression (Constraint ι V) :=
  .joinList (.atom (.weightCut r.ω r.γ)) (r.pl.map fun f => f.P ⊓ .atom (.atPoint o {f.ϖ} (f.g + r.θ)))

-- The origin o and all other small vertices have zero denominator exponents.
structure RuleSystem : Type 1 where
  ι : Type
  V : Type
  [fin : Fintype ι]
  [dec : DecidableEq ι]
  k : ℕ
  n : ℕ
  dep : ι → ℕ
  τ : ι → ℝ≥0
  o : V
  small : Set V
  rules : List (Rule ι V)
attribute [instance] RuleSystem.fin RuleSystem.dec

namespace RuleSystem
variable (T : RuleSystem)
structure WellFormed : Prop where
  card : Fintype.card T.ι ≤ T.k ∧ T.n ≤ T.k ∧ 0 < T.k
  ne : Nonempty T.ι
  dep : ∀ l, 0 < T.dep l ∧ T.dep l ≤ T.n
  tau : ∀ l, 2 / (T.k : ℝ) ≤ T.τ l ∧ (T.τ l : ℝ) ≤ 2 - 1 / T.k
  zero : T.o ∈ T.small
  size : (T.rules.map fun r => leafCount (r.K T.o)).sum ≤ T.k
  rule : ∀ r ∈ T.rules, r.S.All (Constraint.Bounded T.k) ∧ (r.K T.o).All (fun a => a.Bounded T.k ∧ a.Supported T.small) ∧
    ∀ f ∈ r.pl, T.dep f.ϖ = 1 ∧ 0 ≤ f.g
end RuleSystem

-- Project 11 · P.M18430 · lines 25–32
-- Vanishing on the bounded integer box gives vanishing with a loss of θ
-- at every integer point. The characteristic must exceed the grid bound.
def GridExtension (B : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (d n M : ℕ) (p : ℕ) [Fact p.Prime], B d n M < p →
    ∀ (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
      (Ξ : ι → MvPolynomial (Fin d) ℤ) (e₀ : ℕ) (T : Finset ι) (N θ θ' : ℝ) (Q : WittCoordinatePolynomial K dep),
      (∀ l, dep l ≤ n) → (∀ l, (Ξ l).totalDegree ≤ e₀) → 0 < θ → e₀ * N ≤ M * θ → Q ∈ weightAtMost p dep K 1 N →
      (∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ B d n M) →
        Q ∈ translatedWeightAbove dep K (integerWittPoint p K fun l => eval ω (Ξ l)) (indicatorWeight T) (θ' + θ)) →
      ∀ z : Fin d → ℤ, Q ∈ translatedWeightAbove dep K (integerWittPoint p K fun l => eval z (Ξ l)) (indicatorWeight T) θ'

-- Project 11 · P.M44363 · lines 14–21
structure AdmissibleData (T : RuleSystem) (Q : ℕ) (J : ℝ) (q : ℕ) (y : T.V → T.ι → ℤ)
    (e : T.V → T.ι → ℕ) : Prop where
  zero : y T.o = 0
  adm : ∀ v l, e v l * Real.log q ≤ (T.τ l - 1 / T.k) * J ∧ Q * (integerLogHeight (y v l) - e v l * Real.log q) ≤ J
  small : ∀ v ∈ T.small, e v = 0
  wt : ∀ r ∈ T.rules, ∀ l, r.ω l = T.τ l ∨ r.ω l = 0 ∧ y r.z l = 0
  factors : ∀ r ∈ T.rules, (∀ f ∈ r.pl, 0 < y r.z f.ϖ ∧ ¬ (q : ℤ) ∣ y r.z f.ϖ ∧
          2 * integerLogHeight (y r.z f.ϖ) ≤ (T.τ f.ϖ - 1 / T.k) * J) ∧
    r.pl.Pairwise fun f f' => IsCoprime (y r.z f.ϖ) (y r.z f'.ϖ)

-- Project 11 · P.M67108 · lines 25–28
section Length
variable {ι V : Type}
def jointTest (w : V) (ws : List V) (T : Finset ι) (x : ℝ) : LatticeExpression (Constraint ι V) :=
  .joinList (.atom (.atPoint w T x)) (ws.map fun v => .atom (.atPoint v T x))

-- Project 11 · P.M67108 · lines 32–52
def ThresholdAtLeast (x : ℝ) : Constraint ι V → Prop
  | .atPoint _ _ θ => x ≤ θ
  | .weightCut _ _ => True
def sourceTest (threshold : V → ℝ) (r : Rule ι V) : LatticeExpression (Constraint ι V) := .atom (.atPoint r.z r.T (threshold r.z))

-- The upper bound transfers a vanishing implication to a short length.
-- The lower bound uses a nonzero value whose small multiples lie in the
-- expression space.
structure LengthBounds [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (N e : ℝ) (k : ℕ)
    (y : V → ι → ℤ) (len : LatticeExpression (Constraint ι V) → LatticeExpression (Constraint ι V) → ℝ) : Prop where
  nonneg : ∀ x x', 0 ≤ len x x'
  triangle : ∀ x x' x'', len x x'' ≤ len x x' + len x' x''
  inf_le : ∀ x x' x'', len x (x' ⊓ x'') ≤ len x x' + len x x''
  upper : ∀ (z w : V) (ws : List V) (T T' : Finset ι) (a c : ℝ), T.Nonempty → T ⊆ T' →
    (∀ F ∈ weightBelow p dep (PrimeFieldClosure p) 1 ((1 + 3 * e) * N),
      (∀ v ∈ w :: ws, F ∈ translatedWeightAbove dep (PrimeFieldClosure p) (integerWittPoint p (PrimeFieldClosure p) (y v))
        (indicatorWeight T) ((c - a - 2 * e) * N)) →
      evalWitt (PrimeFieldClosure p) dep (integerWittPoint p (PrimeFieldClosure p) (y z)) F = 0) →
    len (.atom (.atPoint z T' a)) (jointTest w ws T c) ≤ 1 / k
  lower : ∀ (z : V) (T : Finset ι) (a : ℝ) (K : LatticeExpression (Constraint ι V))
      (F : WittCoordinatePolynomial (PrimeFieldClosure p) dep), T.Nonempty → 3 * e ≤ a →
    K.All (Constraint.Bounded k) → leafCount K ≤ k →
    evalWitt (PrimeFieldClosure p) dep (integerWittPoint p (PrimeFieldClosure p) (y z)) F ≠ 0 →
    (∀ G ∈ weightBelow p dep (PrimeFieldClosure p) 1 (3 * e * N), ∃ h : F * G ∈ truncatedSpace p dep (PrimeFieldClosure p) N,
      (⟨F * G, h⟩ : truncatedSpace p dep (PrimeFieldClosure p) N) ∈ truncatedConstraints p dep N y K) →
    1 ≤ len (.atom (.atPoint z T a)) K
end Length

-- Project 11 · P.M67108 · lines 63–68
section Rules
variable (T : RuleSystem) (threshold : T.V → ℝ)
def RuleInequalities (len : LatticeExpression (Constraint T.ι T.V) → LatticeExpression (Constraint T.ι T.V) → ℝ)
    (dp : T.V → T.ι → ℝ) (u η : ℝ) : Prop :=
  ∀ r ∈ T.rules, ((r.pl.map fun f => dp r.z f.ϖ * f.g).sum - r.γ - u) * len (sourceTest threshold r) (r.K T.o) ≤
    (r.pl.map fun f => dp r.z f.ϖ * f.g *
      (len (sourceTest threshold r) f.P + len (sourceTest threshold r) (.atom (.atPoint r.z {f.ϖ} r.θ)))).sum + η

-- Project 11 · P.M67108 · lines 77–84
-- The first prime q is uniform over admissible data. The second prime p
-- and N are uniform over their representatives, but len may vary.
def LocalSelection (e : ℝ) (J₀ Q : ℕ) : Prop :=
  ∀ J : ℝ, J₀ ≤ J → ∀ M : ℤ, M ≠ 0 → integerLogHeight M ≤ T.k * J →
    ∃ q : ℕ, q.Prime ∧ ¬ (q : ℤ) ∣ M ∧ (q : ℝ) ≤ 2 * J ^ 10 ∧
    ∀ y a, AdmissibleData T Q J q y a → ∃ (p : ℕ) (_ : Fact p.Prime) (N : ℝ), ¬ (p : ℤ) ∣ q * M ∧ T.k < p ∧ T.k ≤ N ∧
      N ^ 3 ≤ p ∧ ∀ y', (∀ v, CompatibleRepresentative q ((p : ℤ) ^ T.n) (y v) (a v) (y' v)) → ∃ len,
        LengthBounds p T.dep N e T.k y' len ∧
        RuleInequalities T threshold len (fun v l => integerLogHeight (y v l) / J) (2 * e) (1 / T.k)

def Separated (e : ℝ) : Prop :=
  ∀ r ∈ T.rules, 2 * e ≤ threshold r.z ∧ threshold r.z ≤ T.k ∧ 2 * e ≤ r.θ ∧ (r.K T.o).All (ThresholdAtLeast (2 * e))
end Rules

-- Project 11 · P.M67108 · lines 88–90
-- One common bound for both thresholds, using only c, n, E and k.
def UniformLocalSelection (F : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (T : RuleSystem) (threshold : T.V → ℝ) (c E : ℕ), T.WellFormed →
    (∀ l, T.τ l ≤ 1) → Fintype.card T.ι ≤ c → 4 ≤ E → Separated T threshold (1 / E) →
    LocalSelection T threshold (1 / E) (F c T.n E T.k) (F c T.n E T.k)

end RationalAbcReading.Preliminary
