import ClassGroupsAndFields.Basic

/-!
# The published statement

Reading edition of project 11, `Statements.ClassGroupsAndFields`. The statement joins two
versions of the five counts.

* `CountsFiveExponentials` lets the constant depend on the degree `d` and the saving `g`
  separately: `tower 5 (2 ^ (7 (d + 4) ^ 4) (g + 1) ^ 6)`. The torsion count uses the same
  constant at degree `(d + 1) l`.
* `CountsSixExponentials` uses one constant `tower 6 ((g + 2) ^ 27)` for every degree `d ≤ g`,
  and for the torsion count every `l ≤ g`.

The first version reuses the counts in `ClassGroupsAndFields.Basic`. The statement repeats
those five definitions under the namespace `Arithmetic.Variants.ExplicitInequalities.Torsion`,
and the checker compares them with the reading definitions.
-/

noncomputable section

namespace ClassGroupsAndFieldsReading

open NumberField Module

-- Project 11 · Statements.ClassGroupsAndFields · lines 14–16
def tower : ℕ → ℕ → ℕ
  | 0, x => x
  | h + 1, x => 2 ^ tower h x

/-! ## Six exponentials, uniform in the degree -/

-- Project 11 · Statements.ClassGroupsAndFields · lines 53–54
def UnramifiedOutsideUpTo (C : ℕ → ℕ) : Prop := ∀ g d : ℕ, d ≤ g → ∀ m : ℕ, 0 < m →
  AtMost {K | finrank ℚ K.1 = d ∧ ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K.1 → p ∣ m} (C g * (m : ℝ) ^ (1 / (g + 1) : ℝ))

-- Project 11 · Statements.ClassGroupsAndFields · lines 56–57
def DiscriminantMultiplicityUpTo (C : ℕ → ℕ) : Prop := ∀ g d : ℕ, d ≤ g → ∀ D : ℕ, 0 < D →
  AtMost {K | finrank ℚ K.1 = d ∧ (discr K.1).natAbs = D} (C g * (D : ℝ) ^ (1 / (g + 1) : ℝ))

-- Project 11 · Statements.ClassGroupsAndFields · lines 59–60
def NearlyLinearUpTo (C : ℕ → ℕ) : Prop := ∀ g d : ℕ, d ≤ g → ∀ X : ℝ, 1 ≤ X →
  AtMost {K | finrank ℚ K.1 = d ∧ |(discr K.1 : ℝ)| ≤ X} (C g * X ^ (1 + 1 / (g + 1) : ℝ))

-- Project 11 · Statements.ClassGroupsAndFields · lines 62–64
def MalleUpperUpTo (C : ℕ → ℕ) : Prop := ∀ g d a : ℕ, d ≤ g → 0 < a → ∀ X : ℝ, 1 ≤ X →
  AtMost {K | finrank ℚ K.1 = d ∧ |(discr K.1 : ℝ)| ≤ X ∧ ∀ σ, index K σ = 0 ∨ a ≤ index K σ}
    (C g * X ^ (1 / (a : ℝ) + 1 / (g + 1)))

-- Project 11 · Statements.ClassGroupsAndFields · lines 66–68
def ClassGroupTorsionUpTo (C : ℕ → ℕ) : Prop := ∀ g l : ℕ, 0 < l → l ≤ g →
  ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K ≤ g →
    (Nat.card {c : ClassGroup (𝓞 K) // c ^ l = 1} : ℝ) ≤ C g * |(discr K : ℝ)| ^ (1 / (g + 1) : ℝ)

-- Project 11 · Statements.ClassGroupsAndFields · lines 80–82
def AllCountsUpTo (C : ℕ → ℕ) : Prop :=
    UnramifiedOutsideUpTo C ∧ DiscriminantMultiplicityUpTo C ∧ NearlyLinearUpTo C ∧
  MalleUpperUpTo C ∧ ClassGroupTorsionUpTo C

-- Project 11 · Statements.ClassGroupsAndFields · line 90
def sixTowerConstant (g : ℕ) : ℕ := tower 6 ((g + 2) ^ 27)

-- Project 11 · Statements.ClassGroupsAndFields · line 96
def CountsSixExponentials : Prop := AllCountsUpTo sixTowerConstant

/-! ## Five exponentials, with separate parameters -/

-- Project 11 · Statements.ClassGroupsAndFields · line 129
def fiveTowerConstant (d g : ℕ) : ℕ := tower 5 (2 ^ (7 * (d + 4) ^ 4) * (g + 1) ^ 6)

-- Project 11 · Statements.ClassGroupsAndFields · lines 131–133
def CountsFiveExponentials : Prop := UnramifiedOutsideCount fiveTowerConstant ∧
  DiscriminantMultiplicityCount fiveTowerConstant ∧ NearlyLinearCount fiveTowerConstant ∧
    MalleUpperCount fiveTowerConstant ∧
      ClassGroupTorsionCount fun d l g => fiveTowerConstant ((d + 1) * l) g

-- Project 11 · Statements.ClassGroupsAndFields · lines 137–138
def ClassGroupsAndFieldsStatement : Prop := CountsFiveExponentials ∧ CountsSixExponentials

end ClassGroupsAndFieldsReading
