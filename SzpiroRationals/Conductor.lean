import Mathlib.AlgebraicGeometry.EllipticCurve.Reduction
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Algebra.BigOperators.Finprod
import SzpiroRationals.Basic

/-!
# The conductor and the statements of the conductor comparison

Reading edition of project 10, `P.M72228`, lines 13–78, the conductor of the source proof of
`SzpiroConjecture` part B (its identification with the statement's conductor,
`Statements.SzpiroConjectureProvedB` 29–68, is not translated), and of the statements in
`P.M47790`, lines 16–22 and 58–65, `P.M38960`, lines 64–67, and `P.M60503`, lines 55–64. The
names of the conductor definitions are those of `SzpiroConjecture.Corollaries.ConductorCount`
in the statement file.

At a prime `p`, the source does not run Tate's algorithm. It defines the conductor exponent of a
curve `E` over `ℚ_[p]` by Ogg's formula, as the least `f` such that some integral model `W` of
`E` in the Tate form of a Kodaira symbol `κ` satisfies

    f + componentCount κ = v(Δ_W) + 1.

The conductor of a curve over `ℚ` is `∏ᶠ p, p ^ f_p`.

The comparison with the weighted radical takes three local facts as hypotheses: the Ogg formula
for every Tate-form model (`OggFormula`), the existence of a Tate form after a change of variables
with `u = 1` (`TateNormalFormExists`), and the discriminant bounds for additive types
(`AdditiveDiscValuationBound`). The source proves them by Tate's algorithm, which is not
translated here.
-/

namespace SzpiroRationals

open WeierstrassCurve

-- Project 10 · P.M72228 · lines 13–21
/-- The Kodaira symbols `Iₙ`, `II`, `III`, `IV`, `Iₙ*`, `IV*`, `III*` and `II*`. -/
inductive KodairaSymbol where
  | typeI (n : ℕ)
  | typeII
  | typeIII
  | typeIV
  | typeIStar (n : ℕ)
  | typeIVStar
  | typeIIIStar
  | typeIIStar

-- Project 10 · P.M72228 · lines 23–31
/-- The number of components of the special fibre of each Kodaira type, with `I₀` counted
as one component. -/
def KodairaSymbol.componentCount : KodairaSymbol → ℕ
  | typeI n => max n 1
  | typeII => 1
  | typeIII => 2
  | typeIV => 3
  | typeIStar n => n + 5
  | typeIVStar => 7
  | typeIIIStar => 8
  | typeIIStar => 9

variable {p : ℕ} [Fact p.Prime]

-- Project 10 · P.M72228 · lines 35–37
/-- `p ^ i₁ ∣ a₁`, `p ^ i₂ ∣ a₂`, `p ^ i₃ ∣ a₃`, `p ^ i₄ ∣ a₄` and `p ^ i₆ ∣ a₆`. -/
def HasCoefficientOrders (W : WeierstrassCurve ℤ_[p]) (i₁ i₂ i₃ i₄ i₆ : ℕ) : Prop :=
  (p : ℤ_[p]) ^ i₁ ∣ W.a₁ ∧ (p : ℤ_[p]) ^ i₂ ∣ W.a₂ ∧ (p : ℤ_[p]) ^ i₃ ∣ W.a₃ ∧
    (p : ℤ_[p]) ^ i₄ ∣ W.a₄ ∧ (p : ℤ_[p]) ^ i₆ ∣ W.a₆

-- Project 10 · P.M72228 · lines 39–40
/-- `p` divides `a₃`, `a₄`, `a₆` and `b₂`: the reduction has a cusp at the origin. -/
def HasCuspAtOrigin (W : WeierstrassCurve ℤ_[p]) : Prop :=
  (p : ℤ_[p]) ∣ W.a₃ ∧ (p : ℤ_[p]) ∣ W.a₄ ∧ (p : ℤ_[p]) ∣ W.a₆ ∧ (p : ℤ_[p]) ∣ W.b₂

-- Project 10 · P.M72228 · lines 42–44
/-- The discriminant of the cubic `T³ + a₂ T² + a₄ T + a₆`. -/
noncomputable def cubicDisc (W : WeierstrassCurve ℤ_[p]) : ℤ_[p] :=
  W.a₂ ^ 2 * W.a₄ ^ 2 - 4 * W.a₄ ^ 3 - 4 * W.a₂ ^ 3 * W.a₆ + 18 * W.a₂ * W.a₄ * W.a₆ -
    27 * W.a₆ ^ 2

-- Project 10 · P.M72228 · lines 46–47
/-- The coefficient orders of type `Iₙ*`, with `a₂` not divisible by `p ^ 2`. -/
def HasStarOrders (W : WeierstrassCurve ℤ_[p]) (n : ℕ) : Prop :=
  HasCoefficientOrders W 1 1 ((n + 4) / 2) ((n + 5) / 2) (n + 3) ∧ ¬ (p : ℤ_[p]) ^ 2 ∣ W.a₂

-- Project 10 · P.M72228 · lines 49–51
/-- The condition that stops the `Iₙ*` subprocedure at step `n`: `p ^ (n + 4) ∤ b₆` for odd
`n`, and `p ^ (n + 5) ∤ a₄² - 4 a₂ a₆` for even `n`. -/
def SatisfiesStarCondition (W : WeierstrassCurve ℤ_[p]) (n : ℕ) : Prop :=
  if Odd n then ¬ (p : ℤ_[p]) ^ (n + 4) ∣ W.b₆
  else ¬ (p : ℤ_[p]) ^ (n + 5) ∣ W.a₄ ^ 2 - 4 * W.a₂ * W.a₆

-- Project 10 · P.M72228 · lines 53–64
/-- The integral model `W` is in the Tate form of the Kodaira symbol `κ`. For `Iₙ`, `p ^ n`
exactly divides `Δ` and, if `n > 0`, `p ∤ c₄`. -/
def IsTateForm (W : WeierstrassCurve ℤ_[p]) : KodairaSymbol → Prop
  | .typeI n => (p : ℤ_[p]) ^ n ∣ W.Δ ∧ ¬ (p : ℤ_[p]) ^ (n + 1) ∣ W.Δ ∧
      (n = 0 ∨ ¬ (p : ℤ_[p]) ∣ W.c₄)
  | .typeII => HasCuspAtOrigin W ∧ ¬ (p : ℤ_[p]) ^ 2 ∣ W.a₆
  | .typeIII => HasCuspAtOrigin W ∧ (p : ℤ_[p]) ^ 2 ∣ W.a₆ ∧ ¬ (p : ℤ_[p]) ^ 3 ∣ W.b₈
  | .typeIV => HasCuspAtOrigin W ∧ (p : ℤ_[p]) ^ 2 ∣ W.a₆ ∧ (p : ℤ_[p]) ^ 3 ∣ W.b₈ ∧
      ¬ (p : ℤ_[p]) ^ 3 ∣ W.b₆
  | .typeIStar 0 => HasCoefficientOrders W 1 1 2 2 3 ∧ ¬ (p : ℤ_[p]) ^ 7 ∣ cubicDisc W
  | .typeIStar (n + 1) => HasStarOrders W (n + 1) ∧ SatisfiesStarCondition W (n + 1)
  | .typeIVStar => HasCoefficientOrders W 1 2 2 3 4 ∧ ¬ (p : ℤ_[p]) ^ 5 ∣ W.b₆
  | .typeIIIStar => HasCoefficientOrders W 1 2 3 3 5 ∧ ¬ (p : ℤ_[p]) ^ 4 ∣ W.a₄
  | .typeIIStar => HasCoefficientOrders W 1 2 3 4 5 ∧ ¬ (p : ℤ_[p]) ^ 6 ∣ W.a₆

-- Project 10 · P.M72228 · lines 66–67
/-- `W` is an integral model of `E`: a change of variables over `ℚ_[p]` takes `E` to `W`. -/
def IsModelOf (W : WeierstrassCurve ℤ_[p]) (E : WeierstrassCurve ℚ_[p]) : Prop :=
  ∃ C : VariableChange ℚ_[p], C • E = W.baseChange ℚ_[p]

-- Project 10 · P.M72228 · lines 69–71
/-- The exponents `f` given by Ogg's formula `f + componentCount κ = v(Δ_W) + 1` for some
integral model `W` of `E` in the Tate form of some `κ`. -/
def oggValues (E : WeierstrassCurve ℚ_[p]) : Set ℕ :=
  {f | ∃ (W : WeierstrassCurve ℤ_[p]) (κ : KodairaSymbol), IsModelOf W E ∧ IsTateForm W κ ∧
    f + κ.componentCount = W.Δ.valuation + 1}

-- Project 10 · P.M72228 · lines 73–73
/-- The conductor exponent at `p`: the least of the values given by Ogg's formula (`0` if
there are none). -/
noncomputable def conductorExponent (E : WeierstrassCurve ℚ_[p]) : ℕ := sInf (oggValues E)

-- Project 10 · P.M72228 · lines 75–78
/-- The conductor `∏ᶠ p, p ^ f_p` of a curve over `ℚ`. -/
noncomputable def conductor (E : WeierstrassCurve ℚ) : ℕ :=
  ∏ᶠ p : Nat.Primes,
    haveI : Fact (p : ℕ).Prime := ⟨p.2⟩
    (p : ℕ) ^ conductorExponent (E.baseChange ℚ_[p])

-- Project 10 · P.M38960 · lines 64–67
/-- Ogg's formula: the conductor exponent of `E` with `Δ ≠ 0` satisfies
`f + componentCount κ = v(Δ_W) + 1` for every integral model `W` of `E` in the Tate form of
`κ`. A hypothesis here. -/
def OggFormula : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (E : WeierstrassCurve ℚ_[p]), E.Δ ≠ 0 →
    ∀ (W : WeierstrassCurve ℤ_[p]) (κ : KodairaSymbol), IsModelOf W E → IsTateForm W κ →
      conductorExponent E + κ.componentCount = W.Δ.valuation + 1

-- Project 10 · P.M47790 · lines 58–60
/-- For a globally minimal integral `W` with `Δ ≠ 0` and each prime `p`, a change of
variables over `ℤ_[p]` with `u = 1` puts `W` in the Tate form of some Kodaira symbol.
A hypothesis here. -/
def TateNormalFormExists : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (p : ℕ) [Fact p.Prime], W.Δ ≠ 0 → IsGloballyMinimal W →
    ∃ (C : VariableChange ℤ_[p]) (κ : KodairaSymbol), C.u = 1 ∧
      IsTateForm (C • W.baseChange ℤ_[p]) κ

-- Project 10 · P.M47790 · lines 62–65
/-- For an integral model with `Δ ≠ 0` in the Tate form of a symbol `κ` other than `Iₙ`,
`p ∣ c₄` and `componentCount κ + 1 ≤ v(Δ) ≤ componentCount κ + 1 + v_p(1728)`.
A hypothesis here. -/
def AdditiveDiscValuationBound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) (κ : KodairaSymbol), W.Δ ≠ 0 →
    IsTateForm W κ → (∀ n, κ ≠ .typeI n) → (p : ℤ_[p]) ∣ W.c₄ ∧
      κ.componentCount + 1 ≤ W.Δ.valuation ∧
      W.Δ.valuation ≤ κ.componentCount + 1 + padicValNat p 1728

-- Project 10 · P.M60503 · lines 55–59
/-- For a globally minimal integral `W` with `Δ ≠ 0`, the conductor exponent `f` at `p` is `0`
if `p ∤ Δ`, is `1` if `p ∣ Δ` and `p ∤ c₄`, and lies between `2` and `2 + v_p(1728)` if `p`
divides both. -/
def MinimalModelConductorExponentBounds : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (p : ℕ) [Fact p.Prime], W.Δ ≠ 0 → IsGloballyMinimal W →
    ∀ f : ℕ, f = conductorExponent ((W.baseChange ℚ).baseChange ℚ_[p]) →
      (¬ (p : ℤ) ∣ W.Δ → f = 0) ∧ ((p : ℤ) ∣ W.Δ → ¬ (p : ℤ) ∣ W.c₄ → f = 1) ∧
        ((p : ℤ) ∣ W.Δ → (p : ℤ) ∣ W.c₄ → 2 ≤ f ∧ f ≤ 2 + padicValNat p 1728)

-- Project 10 · P.M47790 · lines 16–18
/-- For every globally minimal integral `W` with `Δ ≠ 0`, the conductor `N` satisfies `1 ≤ N`
and `curveWeightedRadical W ∣ N`. -/
def WeightedRadicalDividesConductor : Prop :=
  ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → IsGloballyMinimal W →
    1 ≤ conductor (W.baseChange ℚ) ∧ curveWeightedRadical W ∣ conductor (W.baseChange ℚ)

-- Project 10 · P.M47790 · lines 20–22
/-- For every globally minimal integral `W` with `Δ ≠ 0`, the conductor divides
`1728 * curveWeightedRadical W`. -/
def ConductorDividesWeightedRadical : Prop :=
  ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → IsGloballyMinimal W →
    conductor (W.baseChange ℚ) ∣ 1728 * curveWeightedRadical W

-- Project 10 · P.M60503 · lines 61–62
/-- The first step: the three local facts give the bounds for the conductor exponents. -/
def TateDataImpliesExponentBounds : Prop :=
  OggFormula → TateNormalFormExists → AdditiveDiscValuationBound →
    MinimalModelConductorExponentBounds

-- Project 10 · P.M60503 · lines 64–64
/-- The second step: the bounds for the conductor exponents give both divisibilities. -/
def ExponentBoundsImplyConductorComparison : Prop :=
  MinimalModelConductorExponentBounds →
    WeightedRadicalDividesConductor ∧ ConductorDividesWeightedRadical

end SzpiroRationals
