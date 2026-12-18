/- Reading edition
Defines explicit exponential counting constants built from iterated jump growth functions
and a height budget. States the finiteness and cardinality bound for non-exceptional
specialised points with bounded truncated count and discriminant.
-/

module
public import P.Vojta.E.EffectiveSpecializationHeightReductions

@[expose] public section

namespace ArithmeticCore.V.Bounded2.ExplicitInequalities2

open StatementData NumberField Height Module ArithmeticCore.V.Vojta

def baseCountBound (d b : ℕ) : ℕ := 3 ^ b * (2 * (2 ^ d * 9 ^ (b * d)) + 1) ^ (d + 1) * d

def fourfoldJump (G : ℕ → ℕ) : ℕ → ℕ := jump2 (jump2^[3] G)

def iteratedGrowth (G : ℕ → ℕ) : ℕ → ℕ := (fourfoldJump G)^[99]

def heightBudget3 (E : ℕ → ℕ) (g d Δ B : ℕ) : ℕ := d * (E g * B + E (g + d) * (1 + Δ))

def pointCountBound3 (E : ℕ → ℕ) (g d Δ B : ℕ) : ℕ := (baseCountBound d (heightBudget3 E g d Δ B) + 1) ^ (g + 1)

def pointCountBound2 (G : ℕ → ℕ) (g d Δ B : ℕ) : ℕ := pointCountBound3 (iteratedGrowth G) g d Δ B

def NonexceptionalPointCountBound (E : ℕ → ℕ) (K : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m : ℕ) (f : Fin (P.n + 1) → P.K) (𝒞 : importedCharts.PeriodRepresentation P m 0 f),
    PairBounded2 g P T → PeriodRepresentationSized g 𝒞 → (AlgebraicIndependent ℚ fun i : Fin P.n => f i.succ / f 0) →
    (∀ i, QuotOfSize2 g P.x (f i / f 0)) → ∀ (d Δ B : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
      |(discr F : ℝ)| ≤ Δ →
      {y : Fin (P.M + 1) → F | Specialises2 P.x y ∧ ¬ Exceptional2 (E g) (y ∘ T) ∧ P.truncCount2 y ≤ B}.Finite ∧
      {y : Fin (P.M + 1) → F | Specialises2 P.x y ∧ ¬ Exceptional2 (E g) (y ∘ T) ∧ P.truncCount2 y ≤ B}.ncard ≤
        K g d Δ B

end ArithmeticCore.V.Bounded2.ExplicitInequalities2
