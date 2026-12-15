/- Reading edition
States the reduction steps showing that, assuming an n-term abc bound and an abc modulus,
aⁿ + bⁿ = a′ⁿ + b′ⁿ with ordered pairs forces equal pairs once N exceeds an explicit
computable threshold.
-/

module
public import P.Arithmetic.I.IndexedArithmeticInequalityFamilies
public import P.Consequences.N.NTermAbcApplications

@[expose] public section

namespace ArithmeticCore.ExplicitTowerInstances.ExplicitInequalities2

open StatementData ArithmeticResults

def equalPowerSumThreshold (k κ C : ℕ) : ℕ := k + 4 * κ + C + 8

def TwoPowerSumsUniqueAbove (N₀ : ℕ) : Prop :=
  ∀ N : ℕ, N₀ ≤ N → ∀ a b a' b' : ℕ, a ≤ b → a' ≤ b' →
    a ^ N + b ^ N = a' ^ N + b' ^ N → a = a' ∧ b = b'

def FermatReducesToCoprime : Prop :=
  ∀ N x y z : ℕ, 1 ≤ N → 0 < x → 0 < y → x ^ N + y ^ N = z ^ N →
    ∃ X Y Z : ℕ, 0 < X ∧ 0 < Y ∧ X.Coprime Y ∧ X ^ N + Y ^ N = Z ^ N

def FermatExponentBoundFromRadical : Prop :=
  ∀ K : ℕ → ℕ, naturalInequalityFamily K → ∀ N X Y Z : ℕ, 0 < X → 0 < Y → X.Coprime Y →
    X ^ N + Y ^ N = Z ^ N → K 0 + 7 ≤ N → False

def EqualPowerSumsGcdReduction : Prop :=
  ∀ N a b a' b' : ℕ, 1 ≤ N → 0 < a → 0 < b → 0 < a' → 0 < b' →
    a ^ N + b ^ N = a' ^ N + b' ^ N →
    ∃ g A B A' B' : ℕ, 0 < g ∧ a = g * A ∧ b = g * B ∧ a' = g * A' ∧ b' = g * B' ∧
      (∀ d : ℕ, d ∣ A → d ∣ B → d ∣ A' → d ∣ B' → d = 1) ∧ A ^ N + B ^ N = A' ^ N + B' ^ N

def EqualPowerSumsNoVanishingSubsum : Prop :=
  ∀ N A B A' B' : ℕ, 1 ≤ N → 0 < A → 0 < B → 0 < A' → 0 < B' → A ≠ A' → A ≠ B' →
    A ^ N + B ^ N = A' ^ N + B' ^ N →
    NoVanishingSubsum ![(A : ℤ) ^ N, (B : ℤ) ^ N, -(A' : ℤ) ^ N, -(B' : ℤ) ^ N]

def PrimitiveQuadrupleGcdOne : Prop :=
  ∀ N A B A' B' : ℕ, (∀ d : ℕ, d ∣ A → d ∣ B → d ∣ A' → d ∣ B' → d = 1) →
    Finset.univ.gcd ![(A : ℤ) ^ N, (B : ℤ) ^ N, -(A' : ℤ) ^ N, -(B' : ℤ) ^ N] = 1

def NTermAbcExcludesEqualPowerSums : Prop :=
  ∀ κ C : ℕ, NTermAbcBound 4 κ C → ∀ N A B A' B' : ℕ, 0 < A → 0 < B → 0 < A' → 0 < B' → A ≠ A' →
    A ^ N + B ^ N = A' ^ N + B' ^ N →
    Finset.univ.gcd ![(A : ℤ) ^ N, (B : ℤ) ^ N, -(A' : ℤ) ^ N, -(B' : ℤ) ^ N] = 1 →
    NoVanishingSubsum ![(A : ℤ) ^ N, (B : ℤ) ^ N, -(A' : ℤ) ^ N, -(B' : ℤ) ^ N] →
    4 * κ + C + 1 ≤ N → False

def EqualPowerSumsUniqueFromSteps : Prop :=
  FermatReducesToCoprime → FermatExponentBoundFromRadical → EqualPowerSumsGcdReduction → EqualPowerSumsNoVanishingSubsum →
    PrimitiveQuadrupleGcdOne → NTermAbcExcludesEqualPowerSums →
    ∀ (K : ℕ → ℕ) (κ C : ℕ), naturalInequalityFamily K → NTermAbcBound 4 κ C →
      TwoPowerSumsUniqueAbove (equalPowerSumThreshold (K 0) κ C)

def ThresholdComputable : Prop :=
  Computable fun p : ℕ × ℕ × ℕ => equalPowerSumThreshold p.1 p.2.1 p.2.2

end ArithmeticCore.ExplicitTowerInstances.ExplicitInequalities2
