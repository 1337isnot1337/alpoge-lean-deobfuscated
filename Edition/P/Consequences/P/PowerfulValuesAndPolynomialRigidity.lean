/- Reading edition
Defines reductions from discriminant estimates through root heights and Mahler measure to
restrictions on powerful values, consecutive squares and polynomial powers.
-/

module
public import P.Consequences.A.ArithmeticSizeBoundsAndGrowthEnvelopes
public import P.Consequences.P.PolynomialSquareRunReductions

@[expose] public section

noncomputable section

namespace ArithmeticResults.HomogeneousMap

open NumberField Module Polynomial StatementData ArithmeticCore.V.Vojta

def EventualConsecutiveSquares (M₀ : ℕ) : Prop :=
  ∀ M : ℕ, M₀ ≤ M → ∀ x : ℕ → ℤ,
    (∀ i : ℕ, i + 2 < M → x (i + 2) ^ 2 - 2 * x (i + 1) ^ 2 + x i ^ 2 = 2) →
      ∃ c : ℤ, ∀ i < M, x i ^ 2 = ((i : ℤ) + c) ^ 2

def MonicPowerfulValueObstruction (M : ℕ → ℕ) : Prop :=
  ∀ r : ℕ, 1 ≤ r → ∀ f : ℤ[X], f.Monic → f.natDegree = r →
    (f.map (Int.castRingHom ℚ)).Separable → ¬ ∀ i : ℕ, i < M r → IsPowerful (f.eval (i : ℤ))

def MonicPowerValueRigidity (M : ℕ → ℕ) : Prop :=
  ∀ r : ℕ, 2 ≤ r → ∀ f : ℤ[X], f.Monic → f.natDegree = r →
    (∀ i < M r, ∃ y : ℤ, f.eval (i : ℤ) = y ^ r) → ∃ c : ℤ, f = (X + C c) ^ r

def SeparableSquareValueObstruction (M : ℕ → ℕ) : Prop :=
  ∀ r : ℕ, 1 ≤ r → ∀ f : ℚ[X], f.Separable → f.natDegree = r →
    ¬ ∀ i : ℕ, i < M r → IsSquare (f.eval (i : ℚ))

def NonsquareValueObstruction (M : ℕ → ℕ) : Prop :=
  ∀ r : ℕ, ∀ f : ℚ[X], ¬ IsSquare f → f.natDegree ≤ r →
    ¬ ∀ i : ℕ, i < M r → IsSquare (f.eval (i : ℚ))

def CubicSquareProgressionObstruction (M : ℕ) : Prop :=
  ∀ g : ℚ[X], g.Separable → g.natDegree = 3 → ∀ a b : ℚ, b ≠ 0 →
    ¬ ∀ i : ℕ, i < M → IsSquare (g.eval (a + b * i))

def polynomialRigidityBound (C : ℕ → ℕ → ℕ → ℕ → ℕ) : ℕ → ℕ := growthIterate (uniformParameterBound C) 5

def AuxiliaryPolynomialDiscrBound (G : ℕ → ℕ) : Prop :=
  ∀ g d J : ℕ, d ≤ g → J ≤ g → PolynomialHeightBoundInDegree (initialSegmentPolynomial J) d 1 fun L => L / d + (G g : ℝ)

def AuxiliaryDiscrReduction : Prop := ∀ G G', Lift G G' → UniformDiscriminantPolynomialBound G → AuxiliaryPolynomialDiscrBound G'

def RestrictedValueRootHeightBound (G : ℕ → ℕ) : Prop :=
  ∀ (g J : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ g → J ≤ g →
    ∀ (p : ℤ[X]) (x : F) (D : ℤ), D ≠ 0 → p.leadingCoeff * p.discr ∣ D → aeval x p = 0 →
    (∀ i : ℕ, i < J → p.eval (i : ℤ) ≠ 0 ∧ IsPowerfulAwayFrom D (p.eval (i : ℤ))) →
      ((J : ℝ) / 2 - 2) * ht x ≤
        Real.log |(D : ℝ)| + Real.log |(NumberField.discr F : ℝ)| / finrank ℚ F + G g

def RootHeightFromAuxiliaryDiscr : Prop := ∀ G G', Lift G G' → AuxiliaryPolynomialDiscrBound G → RestrictedValueRootHeightBound G'

def RestrictedValueMahlerBound (G : ℕ → ℕ) : Prop :=
  ∀ (r : ℕ) (p : ℤ[X]) (c : ℤ), p.IsPrimitive → p.natDegree ≤ r → p.discr ≠ 0 → c ≠ 0 →
    c ∣ (r.factorial : ℤ) → (∀ i : ℕ, i < G r → p.eval (i : ℤ) ≠ 0 ∧
      IsPowerfulAwayFrom (c * p.leadingCoeff * p.discr) (p.eval (i : ℤ))) →
      (p.map (Int.castRingHom ℂ)).mahlerMeasure ≤ G r

def MahlerBoundFromRootHeights : Prop := ∀ G G', Lift G G' → RestrictedValueRootHeightBound G → RestrictedValueMahlerBound G'

def PrimitivePowerfulValueObstruction (G : ℕ → ℕ) : Prop :=
  ∀ (r : ℕ) (p : ℤ[X]) (c : ℤ), p.IsPrimitive → 1 ≤ p.natDegree → p.natDegree ≤ r →
    p.discr ≠ 0 → c ≠ 0 → c ∣ (r.factorial : ℤ) → ¬ ∀ i : ℕ, i < G r → p.eval (i : ℤ) = 0 ∨
      IsPowerfulAwayFrom (c * p.leadingCoeff * p.discr) (p.eval (i : ℤ))

def PowerfulObstructionFromMahler : Prop := ∀ G G', Lift G G' → RestrictedValueMahlerBound G → PrimitivePowerfulValueObstruction G'

def PowerfulAndSquareSequenceReduction : Prop :=
  ∀ G, PrimitivePowerfulValueObstruction G → MonicPowerfulValueObstruction G ∧ EventualConsecutiveSquares (G 2)

def MonicPowerRigidityReduction : Prop := ∀ G, PrimitivePowerfulValueObstruction G → MonicPowerValueRigidity G

def SquareValueObstructionReduction : Prop :=
  ∀ G G', Lift G G' → PrimitivePowerfulValueObstruction G → SeparableSquareValueObstruction G' ∧ CubicSquareProgressionObstruction (G' 3)

end ArithmeticResults.HomogeneousMap
