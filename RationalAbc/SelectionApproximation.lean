import RationalAbc.SelectionFrame
import RationalAbc.SelectionExceptions
import RationalAbc.RankBudgets
import RationalAbc.SelectionClearing

/-!
# One prime and one sample for a whole list

An integer frame assigns a global rank to each lattice expression on
integer points. For one expression a local approximation can fail at
a number of primes proportional to its leaf count. Add those exceptions,
exclude the prime divisors of M and the first prime, then choose one
sample for all remaining comparisons.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open scoped NNReal Real
open RationalAbcReading.LocalEstimate RationalAbcReading.UniformTransfer
open RationalAbcReading.WeightedCount.Support

noncomputable section

namespace RationalAbcReading.Preliminary

namespace Selection

variable {A : ArithmeticData} {G : ResidueGeometry A} {T : RuleSystem}
  {S : SizeWitness A T.n} {J t : ℝ} {b C Q : ℕ}

abbrev IntegerAtom (T : RuleSystem) := RankConstraint T.dep (T.ι → ℤ)

-- Project 11 · P.M97351 · lines 170–183, 200–206, 213, 218–219
structure IntegerFrame (S : SizeWitness A T.n) (J : ℝ) where
  q : Nat.Primes
  mem : q ∈ S.primes
  cap : T.ι → ℕ
  lower : ∀ l, (T.τ l : ℝ) * J ≤ cap l * Real.log (q : ℕ)
  Z : Label T.dep → A.Ω → ℤ
  value : LatticeExpression (IntegerAtom T) → ℝ

namespace IntegerFrame
variable (B : IntegerFrame (T := T) S J)

def admissible (Q : ℕ) (x : IntegerAtom T) : Prop :=
  InBox B.q B.cap J Q x.y ∧
    (∀ β, x.s β ≤ 1 ∧ x.t β ≤ 1) ∧ ∃ β, 1 / 2 ≤ x.s β ∨ 1 / 2 ≤ x.t β

def localAtom (G : ResidueGeometry A) (P : Nat.Primes)
    (E : Label T.dep → A.Ω → ZMod ((P : ℕ) ^ T.n)) (x : IntegerAtom T) : G.Space P :=
  G.step P (S.ζ' P (frame B.q B.cap x.y E) (weights T.dep x.s x.t)) (x.β * √S.κ')

def discrepancy (G : ResidueGeometry A) (P : Nat.Primes)
    (E : Label T.dep → A.Ω → ZMod ((P : ℕ) ^ T.n))
    (x : LatticeExpression (IntegerAtom T)) : ℝ :=
  |B.value x - G.rank P (x.eval (B.localAtom G P E))|

-- Project 11 · P.M14276 · line 150
def tolerance (J : ℝ) : ℝ := J ^ (-1 / 2 : ℝ)

-- Project 11 · P.M40161 · lines 167–170
-- Project 11 · P.M18426 · lines 13–14
def HasSamples : Prop :=
  S.exceptAtMost 0 fun P => ∃ E, A.coupled ((P : ℕ) ^ T.n) B.Z E (tolerance J)

-- Project 11 · P.M99090 · lines 158–171, 199–202
-- This only compares one expression at a time. The exceptional set
-- may depend on that expression. The inequality is the numerical
-- consequence of the lattice distance and preservation of rank.
def Compares (G : ResidueGeometry A) (Q : ℕ) : Prop :=
  ∀ x : LatticeExpression (IntegerAtom T), x.All (B.admissible Q) → leafCount x ≤ Q →
    S.exceptAtMost (leafCount x * (4 * J ^ 6)) fun P => P ≠ B.q ∧
      ∀ E, A.coupled ((P : ℕ) ^ T.n) B.Z E (90 * tolerance J) →
        B.discrepancy G P E x ≤ leafCount x * (5 / (Q : ℝ) ^ 4 + 1 / (Q : ℝ) ^ 60)

-- Project 11 · P.M99090 · lines 148–204
theorem simultaneous (pre : Preconditions S b C J t Q)
    (samples : B.HasSamples) (compare : B.Compares G Q)
    (tests : List (LatticeExpression (IntegerAtom T))) (M : ℤ)
    (hadm : ∀ x ∈ tests, x.All (B.admissible Q)) (hw : (tests.map leafCount).sum ≤ Q)
    (hM : M ≠ 0) (hsize : |(M : ℝ)| ≤ Real.exp (Q * J)) :
    ∃ P ∈ S.primes, P ≠ B.q ∧ ¬ ((P : ℕ) : ℤ) ∣ M ∧
      ∃ E : Label T.dep → A.Ω → ZMod ((P : ℕ) ^ T.n), A.uniform (fun ω α => E α ω) ∧
      ∀ x ∈ tests, B.discrepancy G P E x ≤ leafCount x * (6 / (Q : ℝ) ^ 4) := by
  have per_test : ∀ x ∈ tests, S.exceptAtMost (leafCount x * (4 * J ^ 6)) fun P =>
      P ≠ B.q ∧ ∀ E, A.coupled ((P : ℕ) ^ T.n) B.Z E (90 * tolerance J) →
        B.discrepancy G P E x ≤ leafCount x * (5 / (Q : ℝ) ^ 4 + 1 / (Q : ℝ) ^ 60) :=
    fun x hx => compare x (hadm x hx) ((List.le_sum_of_mem (List.mem_map_of_mem hx)).trans hw)
  have different : S.exceptAtMost 1 (fun P => P ≠ B.q) :=
    ⟨{B.q}, by simp, fun P _ hP => by simpa using hP⟩
  have room := pre.room hw
  have room' : ((tests.map leafCount).sum : ℝ) * (4 * J ^ 6) + 2 * (Q * J) + 1 + 0 <
      S.primes.card := by simpa only [add_zero] using room
  obtain ⟨P, hP, ⟨⟨all_tests, hdiv⟩, hne⟩, E, hE⟩ :=
    exception_exists S _ _ (exception_and S _ _ _ _
      (exception_and S _ _ _ _
        (exception_and S _ _ _ _ (exception_list S leafCount (4 * J ^ 6) _ tests per_test)
          (exception_divisor S M (Q * J) hM hsize)) different) samples) room'
  refine ⟨P, hP, hne, hdiv.1, E, hE.1, fun x hx => ?_⟩
  have hJ : 0 < J := by linarith [pre.scale.J_large]
  have htol : 0 ≤ tolerance J := by unfold tolerance; positivity
  have hd := (all_tests x hx).2 E ⟨hE.1, hE.2.trans (by linarith)⟩
  have hQ : (100 : ℝ) ≤ Q := by exact_mod_cast pre.large
  have hQpos : 0 < (Q : ℝ) := by linarith
  have h₁ : 1 / (Q : ℝ) ^ 60 ≤ 1 / (Q : ℝ) ^ 4 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by linarith) (by norm_num))
  have h₂ : (6 : ℝ) / (Q : ℝ) ^ 4 = 5 / (Q : ℝ) ^ 4 + 1 / (Q : ℝ) ^ 4 := by ring
  exact hd.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))

end IntegerFrame

end Selection

end RationalAbcReading.Preliminary
