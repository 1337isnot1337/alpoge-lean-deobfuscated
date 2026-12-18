/- Reading edition
Separate the abc hypotheses in three reductions. The n-term form governs power
sums and injective polynomials. The small-exponent four-term form gives finiteness
for four powers, and the generalized form gives finiteness for powerful values.
-/

module
public import P.AdditionalResults.G.GeneralizedAbcAndLogarithmicPairBounds
public import P.Consequences.A.AbcConjectureArithmeticConsequences

@[expose] public section

namespace ArithmeticResults

open StatementData MvPolynomial

def NoVanishingSubsum {n : ℕ} (a : Fin n → ℤ) : Prop :=
  ∀ s : Finset (Fin n), s.Nonempty → s ≠ Finset.univ → ∑ i ∈ s, a i ≠ 0

def NTermAbcBound (n : ℕ) (κ C : ℝ) : Prop :=
  ∀ a : Fin n → ℤ, ∑ i, a i = 0 → Finset.univ.gcd a = 1 → NoVanishingSubsum a →
    ∀ i, |(a i : ℝ)| ≤ C * (abcRadical (∏ j, a j).natAbs : ℝ) ^ κ

def NTermAbcConjecture : Prop := ∀ n : ℕ, 3 ≤ n → ∃ κ C : ℝ, NTermAbcBound n κ C

def EqualPowerSumsRigidity : Prop :=
  ∀ r s : ℕ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ (x : Fin r → ℕ) (y : Fin s → ℕ),
    (∀ i, 0 < x i) → (∀ j, 0 < y j) → ∑ i, x i ^ N = ∑ j, y j ^ N →
      Finset.univ.val.map x = Finset.univ.val.map y

def InjectiveRationalPolynomial : Prop :=
  ∃ f : MvPolynomial (Fin 2) ℚ, Function.Injective fun p : ℚ × ℚ => eval ![p.1, p.2] f

def OddPowerFormInjective : Prop :=
  ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Odd N → Function.Injective fun p : ℚ × ℚ => p.1 ^ N + 3 * p.2 ^ N

def FourPowersFinite : Prop :=
  ∀ N : ℕ, 13 ≤ N → {v : Fin 4 → ℤ | v 0 ^ N + v 1 ^ N = v 2 ^ N + v 3 ^ N ∧
    Finset.univ.gcd v = 1 ∧ NoVanishingSubsum ![v 0 ^ N, v 1 ^ N, -v 2 ^ N, -v 3 ^ N]}.Finite

def PowerfulHomogeneousFiniteness : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ e : ℝ, 0 < e → ∃ (G : MvPolynomial (Fin n) ℤ) (k : ℕ),
    G.IsHomogeneous k ∧ ¬ (∑ i, X i) ∣ G ∧
    {u : Fin n → ℤ | ∑ i, u i = 0 ∧ Finset.univ.gcd u = 1 ∧ (∀ i, u i ≠ 0) ∧
      (∃ p : Fin n → ℕ, (∀ i, 1 ≤ p i) ∧ ∑ i, (1 : ℝ) / p i ≤ 1 - e ∧
        ∀ i, IsKFull (p i) (u i).natAbs) ∧ eval u G ≠ 0}.Finite

def FourTermAbcSmallExponent : Prop := ∃ κ C : ℝ, κ < 13 / 4 ∧ NTermAbcBound 4 κ C

def pairHeight_implies_nTermAbc : Prop := PairHeightConjecture → NTermAbcConjecture

def nTermAbc_implies_powerSums : Prop := NTermAbcConjecture → EqualPowerSumsRigidity

def nTermAbc_implies_injectivePoly : Prop := NTermAbcConjecture → InjectiveRationalPolynomial

def fourTermAbc_implies_fourPowers : Prop := FourTermAbcSmallExponent → FourPowersFinite

def generalizedAbc_implies_powerful : Prop := GeneralizedAbcConjecture → PowerfulHomogeneousFiniteness

def NTermAbcMonoExponent : Prop :=
  ∀ (n : ℕ) (κ κ' C : ℝ), κ ≤ κ' → 0 ≤ C → NTermAbcBound n κ C → NTermAbcBound n κ' C

def GcdDividesCoeffProduct : Prop :=
  ∀ (n N : ℕ) (c x : Fin n → ℤ), (∀ i, c i ≠ 0) → Finset.univ.gcd x = 1 →
    Finset.univ.gcd (fun i => c i * x i ^ N) ∣ ∏ i, c i

def WeightedPowerSumBound (n : ℕ) (κ C : ℝ) : Prop :=
  ∀ (c x : Fin n → ℤ) (N : ℕ), (∀ i, c i ≠ 0) → ∑ i, c i * x i ^ N = 0 →
    Finset.univ.gcd x = 1 → NoVanishingSubsum (fun i => c i * x i ^ N) →
    ∀ H : ℝ, (∀ j, |(x j : ℝ)| ≤ H) →
      ∀ i, |(x i : ℝ)| ^ N ≤ |((∏ j, c j : ℤ) : ℝ)| * C * (|((∏ j, c j : ℤ) : ℝ)| * H ^ n) ^ κ

def NTermAbcToWeighted : Prop :=
  ∀ (n : ℕ) (κ C : ℝ), 0 ≤ κ → GcdDividesCoeffProduct → NTermAbcBound n κ C → WeightedPowerSumBound n κ C

def WeightedPowerSumFinite (n : ℕ) (κ : ℝ) : Prop :=
  ∀ c : Fin n → ℤ, (∀ i, c i ≠ 0) → ∀ N : ℕ, (n : ℝ) * κ < N →
    {x : Fin n → ℤ | ∑ i, c i * x i ^ N = 0 ∧ Finset.univ.gcd x = 1 ∧
      NoVanishingSubsum (fun i => c i * x i ^ N)}.Finite

def WeightedBoundToFinite : Prop :=
  ∀ (n : ℕ) (κ C : ℝ), 0 ≤ κ → WeightedPowerSumBound n κ C → WeightedPowerSumFinite n κ

def MinimalZeroSumPartition : Prop :=
  ∀ (n : ℕ) (a : Fin n → ℤ), (∀ i, a i ≠ 0) → ∑ i, a i = 0 →
    ∃ B : Finset (Finset (Fin n)), (B : Set (Finset (Fin n))).PairwiseDisjoint id ∧
      B.biUnion id = Finset.univ ∧ ∀ b ∈ B, b.Nonempty ∧ ∑ i ∈ b, a i = 0 ∧
        ∀ s ⊆ b, s.Nonempty → s ≠ b → ∑ i ∈ s, a i ≠ 0

def SignVectorMinimalLength : Prop :=
  ∀ (n : ℕ) (a : Fin n → ℤ), 0 < n → (∀ i, a i = 1 ∨ a i = -1) → ∑ i, a i = 0 →
    NoVanishingSubsum a → n = 2

def powerSumsReduction : Prop :=
  NTermAbcToWeighted → GcdDividesCoeffProduct → NTermAbcMonoExponent → MinimalZeroSumPartition → SignVectorMinimalLength →
    nTermAbc_implies_powerSums

def fourPowersReduction : Prop :=
  NTermAbcToWeighted → GcdDividesCoeffProduct → NTermAbcMonoExponent → WeightedBoundToFinite → fourTermAbc_implies_fourPowers

def NoRationalRootOfThree : Prop := ∀ N : ℕ, 2 ≤ N → ∀ q : ℚ, q ^ N ≠ 3 ∧ q ^ N ≠ -3

def oddPowerFormReduction : Prop :=
  NTermAbcToWeighted → GcdDividesCoeffProduct → NTermAbcMonoExponent → MinimalZeroSumPartition → NoRationalRootOfThree →
    NTermAbcConjecture → OddPowerFormInjective

def oddPowerForm_implies_injectivePoly : Prop := OddPowerFormInjective → InjectiveRationalPolynomial

def PowerfulRadicalBound : Prop :=
  ∀ k m : ℕ, 1 ≤ k → IsKFull k m → (abcRadical m : ℝ) ≤ (m : ℝ) ^ ((1 : ℝ) / k)

def RadicalProdSubmultiplicative : Prop :=
  ∀ (n : ℕ) (u : Fin n → ℤ), abcRadical (∏ i, u i).natAbs ≤ ∏ i, abcRadical (u i).natAbs

def powerfulReduction : Prop :=
  PowerfulRadicalBound → RadicalProdSubmultiplicative → generalizedAbc_implies_powerful

end ArithmeticResults
