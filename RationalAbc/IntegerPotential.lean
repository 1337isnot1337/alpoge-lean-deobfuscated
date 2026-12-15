import Mathlib.Topology.Algebra.InfiniteSum.Basic
import RationalAbc.PotentialScale

/-!
# Arithmetic inputs to the unscaled rank model

The first prime q singles out one place. The correction term in the
lattice law is the total logarithmic defect with that place removed.
The potential adds the local height at the translated point to the
global degree. Congruence costs take a positive integer modulus and
a real level, independently of the rule that supplied them.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open scoped NNReal Real
open RationalAbcReading.LocalEstimate RationalAbcReading.UniformTransfer
open RationalAbcReading.WeightedCount.Support

noncomputable section

namespace RationalAbcReading.Preliminary

namespace Selection

namespace IntegerFrame

variable {A : ArithmeticData} {G : ResidueGeometry A} {T : RuleSystem}
  {S : SizeWitness A T.n} {J : ℝ}

-- Project 11 · P.M99433 · lines 27–28
-- Project 11 · P.M12104 · lines 24–25
def awayDefect (D : RankReduction G) (q : Nat.Primes) (X Y : D.carrier) : ℝ :=
  (∑' P : Nat.Primes, Real.log (P : ℕ) * D.defect P X Y) -
    Real.log (q : ℕ) * D.defect q X Y

-- Project 11 · P.M12104 · lines 18–19
def potential (D : RankReduction G) (q : Nat.Primes)
    (height : (T.ι → ℤ) → D.carrier → ℝ) (z : T.ι → ℤ) (X : D.carrier) : ℝ :=
  D.degree X + Real.log (q : ℕ) * height z X

-- A fixed global valuation f and all its regular cuts. The arithmetic
-- inequalities below are hypotheses on integers and arbitrary lattice
-- elements, before choosing a rule or a representative.
structure IntegerPotential (B : IntegerFrame (T := T) S J) (D : RankReduction G)
    (Q : ℕ) (f : IntegerAtom T → D.carrier) (directions : List (T.ι → ℝ≥0)) where
  height : (T.ι → ℤ) → D.carrier → ℝ
  cost : ℕ → ℝ → D.carrier → D.carrier → ℝ
  regular : ∀ a, D.regular (f a)
  -- Project 11 · P.M99433 · lines 45–50
  cost_le : ∀ u φ X Y, 0 ≤ φ → cost u φ X Y ≤ Real.log u * φ * rel D.rank X Y
  triangle : ∀ u φ X Y Z, 0 ≤ φ → cost u φ X Z ≤ cost u φ X Y + cost u φ Y Z
  -- Project 11 · P.M12104 · lines 68–72
  lattice : ∀ z X Y, D.regular X → D.regular Y → 0 ≤ awayDefect D B.q X Y ∧
    potential (T := T) D B.q height z X + potential (T := T) D B.q height z Y +
      awayDefect D B.q X Y ≤ potential (T := T) D B.q height z (X ⊔ Y) +
        potential (T := T) D B.q height z (X ⊓ Y) + 4
  -- Project 11 · P.M12104 · lines 86–100
  cost_lattice : ∀ X Y, D.regular X → D.regular Y →
    ∀ u φ Z, 0 ≤ φ → ¬ (B.q : ℕ) ∣ u →
      cost u φ (X ⊔ Y) Z ≤ cost u φ X Z + cost u φ Y Z + awayDefect D B.q X Y ∧
      cost u φ Z (X ⊓ Y) ≤ cost u φ Z X + cost u φ Z Y + awayDefect D B.q X Y
  coprime : ∀ X Y, D.regular X → D.regular Y →
    ∀ (ι : Type) [Fintype ι] (u : ι → ℕ) (φ : ι → ℝ),
      (∀ i, 0 ≤ φ i) → (∀ i, ¬ (B.q : ℕ) ∣ u i) → Pairwise (fun i j => Nat.Coprime (u i) (u j)) →
      ∑ i, (Real.log (u i) * φ i * rel D.rank X Y - cost (u i) (φ i) X Y) ≤ awayDefect D B.q X Y
  -- Project 11 · P.M11911 · lines 65–67, 104–107
  top : ∀ z (x : LatticeExpression (IntegerAtom T)), InBox B.q B.cap J Q z →
    x.All (B.admissible Q) → leafCount x ≤ Q →
    potential (T := T) D B.q height z (x.eval f) ≤ (S.lam : ℝ) / (Q : ℝ) ^ 2 * J
  atom : ∀ z (a : IntegerAtom T), InBox B.q B.cap J Q z → B.admissible Q a →
    (a.y = z ∨ (a.y = 0 ∧ a.s ≤ a.t) ∨ (z = 0 ∧ SmallPoint B.q B.cap J Q a.y)) →
    -((S.lam : ℝ) / (Q : ℝ) ^ 2 * J) ≤ potential (T := T) D B.q height z (f a)
  -- Project 11 · P.M40186 · lines 60–66
  congruence : ∀ z l (u : ℕ) (g b : ℝ) (s : WittCoordIdx T.dep → ℝ≥0),
    InBox B.q B.cap J Q z → T.dep l = 1 → 0 < z l → (u : ℤ) ∣ z l → 0 ≤ g → g ≤ Q →
    (∀ β, s β = if slotOf β = l then 1 else 0) →
    cost u (g * √S.κ') (f ⟨z, s, 0, b⟩) (f ⟨0, s, 0, b - g⟩) ≤
      3 * ((S.lam : ℝ) / (Q : ℝ) ^ 2) * J
  -- Project 11 · P.M99090 · lines 50–61
  liouville : ∀ z ω (γ : ℝ) (x y : LatticeExpression (IntegerAtom T)),
    InBox B.q B.cap J Q z → ω ∈ directions → (∀ l, ω l = T.τ l ∨ ω l = 0) →
    (∀ l, ω l ≤ 1) → (∀ l, ω l ≠ T.τ l → z l = 0) →
    x.All (B.admissible Q) → y.All (B.admissible Q) → leafCount x + leafCount y ≤ Q →
    (∀ β, x.eval f ≤ f ⟨0, 0, Pi.single β 1, 0⟩) →
    (x.eval f ⊔ y.eval f) ⊓ f ⟨0, 0, fun β => ω (slotOf β), γ⟩ ≤ y.eval f →
    awayDefect D B.q (x.eval f) (y.eval f) ≤
      γ * √S.κ' * J * rel D.rank (x.eval f) (y.eval f) -
        potential (T := T) D B.q height z (x.eval f) - potential (T := T) D B.q height 0 (y.eval f) +
        (S.lam : ℝ) / (Q : ℝ) ^ 2 * J

end IntegerFrame

end Selection

end RationalAbcReading.Preliminary
