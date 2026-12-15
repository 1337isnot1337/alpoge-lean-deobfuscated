/- Reading edition
Defines explicit constants and conditional estimates for counting consecutive powerful
integers and bounding cubefull integers whose difference is two.
-/

module
public import P.Arithmetic.I.IndexedArithmeticInequalityFamilies
public import P.Arithmetic.P.PowerfulPairsAndCubeFullShifts

@[expose] public section

namespace ArithmeticCore.ExplicitTowerInstances.ExplicitInequalities2

open StatementData ArithmeticResults ArithmeticCore.ExplicitTowerInstances

def powerfulPairCountConstant (K : ℕ → ℕ) (j : ℕ) : ℕ := 16 * K (5 * j + 4) ^ 4 * (10 * j + 11)

def cubefullGapTwoConstant (K : ℕ → ℕ) : ℕ := (5 * K 9) ^ 4

def powerfulPairCountBound (C : ℕ → ℕ) : Prop :=
  ∀ j x : ℕ, 1 ≤ x →
    ({n : ℕ | 1 ≤ n ∧ n ≤ x ∧ IsPowerful2 n ∧ IsPowerful2 (n + 1)}.ncard : ℝ) ≤
      (C j : ℝ) * (x : ℝ) ^ (1 / ((j : ℝ) + 1))

def cubefullGapTwoBound (B : ℕ) : Prop := ∀ n : ℕ, IsKFull 3 n → IsKFull 3 (n + 2) → n ≤ B

def PowerfulPairCountFromEstimates : Prop :=
  PowerfulSquareCubeDecomposition → CubicCoeffPellCountBound → AbcCubeBaseProductBound →
    ∀ j K x : ℕ, AbcInequalityAt (1 / (5 * ((j : ℝ) + 1))) K → 1 ≤ x →
      ({n : ℕ | 1 ≤ n ∧ n ≤ x ∧ IsPowerful2 n ∧ IsPowerful2 (n + 1)}.ncard : ℝ) ≤
        ((16 * K ^ 4 * (10 * j + 11) : ℕ) : ℝ) * (x : ℝ) ^ (1 / ((j : ℝ) + 1))

def cubefullGapTwoFromWeightedInequality : Prop :=
  ∀ K : ℕ, WeightedFullTripleInequalityAt (1 / 10) K → cubefullGapTwoBound ((5 * K) ^ 4)

def PowerfulPairConstantComputable : Prop :=
  ∀ K : ℕ → ℕ, Computable K → Computable (powerfulPairCountConstant K)

end ArithmeticCore.ExplicitTowerInstances.ExplicitInequalities2
