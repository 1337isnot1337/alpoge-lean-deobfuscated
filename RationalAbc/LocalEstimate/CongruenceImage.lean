import RationalAbc.LocalEstimate.CongruenceDegrees

/-!
# Why a divisor controls every translated coefficient

Project 11, P.M66005:42–102. The endpoint F n uses the parameter −n.
At level R−j, j+1 translated coefficients control evaluation at zero.
For index i below G, antitonicity puts the contribution inside the
desired step. For i at least G, divisibility makes the shift at least
G times the valuation of u. Taking the join handles every coefficient.

The polynomial change of variables and the identification of its
local image are inputs. The relative-index estimate follows below.
-/

noncomputable section
open scoped NNReal ENNReal
namespace RationalAbcReading.LocalGeometry
open LinearSystems PrimeGeometry.Estimates Preliminary Preliminary.Selection
namespace PrimeCosts
namespace Congruence

variable {A : PrimeArithmetic} {U : UnitModel A} {k R : ℕ} {F : ℕ → A.Global}

/-- At a prime, the shifted target is a join with a shifted copy of
the unit lattice (P.M52314:43). The local relative index obeys the
triangle inequality and vanishes on pairs x, y with x ≤ y. -/
structure Projection (P : Places) (p : Nat.Primes) where
  space : Type
  [lattice : Lattice space]
  index : space → space → ℝ≥0∞
  zero : ∀ {x y}, x ≤ y → index x y = 0
  triangle : ∀ x y z, index x z ≤ index x y + index y z
  unit : space
  embed : P.space →o space
  shift : ℝ → space → space
  fixed : ∀ x, shift 0 (embed x) = embed x
  decreases : ∀ x {a b}, a ≤ b → shift b (embed x) ≤ shift a (embed x)
  into_unit : ∀ x a, shift a (embed x) ≤ shift a unit
  unit_anti : ∀ {a b}, a ≤ b → shift b unit ≤ shift a unit
  shifted_eq : ∀ φ x y, P.shifted p φ x y = index (embed x) (embed y ⊔ shift φ unit)

attribute [instance] Projection.lattice

/-- At level R−j, `image j` is the local evaluation of the reduced
coefficient space of length j+1. The expansion is the projected consequence
of P.M66005:10–40,82–93 after translating the polynomial variable.
It is independent of the divisor and of G. -/
structure Evaluation (U : UnitModel A) (k R : ℕ) (F : ℕ → A.Global) (p : Nat.Primes)
    extends Projection U.P p where
  image : ℕ → space
  finite : ∀ j : ℕ, index (embed (U.step (F 0) ((R : ℝ) - j))) (image j) ≠ ⊤
  expansion : ∀ n : ℕ, 0 < n → ∀ (j : ℕ) (Z : space),
    (∀ i : Fin (j + 1), shift (((i : ℕ) : ℝ) * n.factorization p)
      (embed (U.step (F n) ((R : ℝ) - j - (i : ℕ) * k))) ≤ Z) → image j ≤ Z

namespace Evaluation

variable {p : Nat.Primes} (E : Evaluation U k R F p)

def loss (j : ℕ) : ℝ≥0∞ := E.index (E.embed (U.step (F 0) ((R : ℝ) - j))) (E.image j)

theorem shifted_le (anti : ∀ i, Antitone (U.step (F i))) {n u : ℕ} (hn : 0 < n)
    (hu : u ∣ n) (G j : ℕ) :
    U.P.shifted p (G * (u.factorization p : ℝ)) (U.step (F 0) ((R : ℝ) - j))
      (U.step (F n) ((R : ℝ) - j - G * k)) ≤ E.loss j := by
  let φ := (G : ℝ) * u.factorization p
  let step := fun m : ℕ => U.step (F n) ((R : ℝ) - j - m * k)
  let Z := E.embed (step G) ⊔ E.shift φ E.unit
  have hu' : 0 < u := Nat.pos_of_dvd_of_pos hu hn
  have val : (u.factorization p : ℝ) ≤ n.factorization p := by
    exact_mod_cast (Nat.factorization_prime_le_iff_dvd hu'.ne' hn.ne').2 hu p p.property
  have h : E.image j ≤ Z := by
    apply E.expansion n hn j Z
    intro i
    let a := ((i : ℕ) : ℝ) * n.factorization p
    change E.shift a (E.embed (step i)) ≤ E.embed (step G) ⊔ E.shift φ E.unit
    rcases lt_or_ge (i : ℕ) G with hi | hi
    · have ha : 0 ≤ a := by unfold a; positivity
      have le : step i ≤ step G := by
        apply anti n
        exact sub_le_sub_left (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi.le)
          (Nat.cast_nonneg k)) _
      exact ((E.decreases _ ha).trans_eq (E.fixed _)).trans ((E.embed.monotone le).trans le_sup_left)
    · have ha : φ ≤ a := mul_le_mul (Nat.cast_le.mpr hi) val
        (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      exact ((E.into_unit _ a).trans (E.unit_anti ha)).trans le_sup_right
  rw [E.shifted_eq]
  refine (E.triangle _ (E.image j) Z).trans_eq ?_
  rw [E.zero h, add_zero]
  rfl

/-- P.M80180:16–22,42–50. This supplies the prime losses together with
their comparison at every integer level ≤ R and positive path index. -/
def localLoss (E : ∀ p, Evaluation U k R F p)
    (anti : ∀ i, Antitone (U.step (F i))) (low : ∀ i, U.step (F i) (-(R : ℝ)) = ⊤)
    (high : U.step (F 0) (R + 1) = ⊥) : LocalLoss U k R F where
  anti := anti
  low := low
  high := high
  loss j p := (E p).loss j
  finite j p := (E p).finite j
  local_le _ _ G hi hu p j := (E p).shifted_le anti hi hu G j

end Evaluation
end Congruence
end PrimeCosts
end RationalAbcReading.LocalGeometry
