import RationalAbc.RuleSizes
import RationalAbc.PrimeWindow
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/-!
# What a finite collection of sizes must carry

For each requested z and each Witt coordinate j the witness gives a global
lift. One set of primes works for all of them. The proof records degree,
residue and probability errors separately. WitnessBounds imposes the
numerical conditions at scale (b, J, t).

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open scoped NNReal BigOperators

noncomputable section

namespace RationalAbcReading.Preliminary

-- Project 11 · P.M68977 · lines 35–37
def tailWeight {n : ℕ} (a : Fin n → ℝ≥0) (l : ℕ) : ℝ≥0 := ∑ j : Fin n, if l ≤ (j : ℕ) then a j else 0
def interlaced {n : ℕ} (a a' : Fin n → ℝ≥0) : Prop :=
  ∀ l, tailWeight a' l ≤ tailWeight a l ∧ tailWeight a l ≤ tailWeight a' l + 1 ∧ tailWeight a (l + 1) ≤ tailWeight a' l

-- Project 11 · P.M46990 · lines 34–35
def ResidueFamily (Ω V : Type) (p : ℕ) (n : ℕ) : Type 1 :=
  ∀ {σ : Type} [Fintype σ], (σ → Ω → ZMod (p ^ n)) → (σ × Fin n → ℝ≥0) → V

-- The source pairs a global arithmetic model with a degree operator.
-- These projections retain the types used in this argument. Their
-- arithmetic implementation is a separate task.
structure ArithmeticData where
  Global : Type
  Fibre : Nat.Primes → Type
  Ω : Type
  regular : Global → Prop
  stepBound : Global → ℕ → Prop
  degree : Global → ℝ
  reduce : ∀ P, Global → Fibre P
  distance : ∀ P, Fibre P → Fibre P → ℝ
  heightBound : ℝ → Prop
  height_nonneg : ∀ {c}, heightBound c → 0 ≤ c
  localMap : ∀ {Γ : Type}, (Ω → Γ) → Prop
  probability : (Ω → Prop) → ℝ
  integerSample : ℝ → ℕ → Ω → ℤ
  -- P.M46990 and P.M30832 supply the two family predicates.
  familyRules : ∀ (P : Nat.Primes) {n : ℕ}, ResidueFamily Ω (Fibre P) P n →
    ℝ → ℝ → ℝ≥0 → Prop
  exactFamily : ∀ (P : Nat.Primes) {n : ℕ}, ResidueFamily Ω (Fibre P) P n →
    ℝ → Prop
  -- Project 11 · P.M46990 · lines 69–76
  exchange : ∀ (P : Nat.Primes) {n : ℕ}, ResidueFamily Ω (Fibre P) P n → ℝ →
    ∀ {σ : Type} [Fintype σ] [DecidableEq σ], σ → σ → (σ × Fin n → ℝ≥0) → ℕ → ℝ → Prop
  -- Project 11 · P.M27798 · lines 43–45 · the simultaneous level data
  levelLifts : ∀ {n : ℕ}, ℕ → ℝ → ℝ → Finset ℝ →
    (∀ P : Nat.Primes, ResidueFamily Ω (Fibre P) P n) → Prop

namespace ArithmeticData

variable (A : ArithmeticData)

-- Project 11 · P.M27058 · line 29
def uniform {Γ : Type} [Fintype Γ] (E : A.Ω → Γ) : Prop :=
  A.localMap E ∧ ∀ c, A.probability (fun ω => E ω = c) = 1 / Fintype.card Γ

-- Project 11 · P.M63113 · lines 37–39
def coupled {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q]
    (Z : σ → A.Ω → ℤ) (E : σ → A.Ω → ZMod q) (p : ℝ) : Prop :=
  A.uniform (fun ω α => E α ω) ∧ A.probability (fun ω => ∃ α, E α ω ≠ (Z α ω : ZMod q)) ≤ p

end ArithmeticData

-- Project 11 · P.M02194 · line 38
scoped instance (P : Nat.Primes) (n : ℕ) : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero _ P.2.ne_zero⟩

-- Project 11 · P.M32193 · lines 14–57
structure SizeWitness (A : ArithmeticData) (n : ℕ) where
  c₀ : ℝ
  height_bound : A.heightBound c₀
  primes : Finset Nat.Primes
  minPrime : ℕ
  logCap : ℝ
  prime_bounds : ∀ P ∈ primes, minPrime ≤ (P : ℕ) ∧ Real.log (P : ℕ) ≤ logCap
  lam : ℝ≥0
  κ : ℝ
  κ₁ : ℝ
  κ' : ℝ
  mass_nonneg : 0 ≤ κ
  comparisonError : ℝ
  ζ : ∀ P : Nat.Primes, ResidueFamily A.Ω (A.Fibre P) (P : ℕ) n
  ζ' : ∀ P : Nat.Primes, ResidueFamily A.Ω (A.Fibre P) (P : ℕ) n
  family_rules : ∀ P ∈ primes, A.familyRules P (ζ P) κ κ₁ lam
  unit_invariant : ∀ P ∈ primes, ∀ {σ : Type} [Fintype σ] [DecidableEq σ]
    (E : σ → A.Ω → ZMod ((P : ℕ) ^ n)) a (β : σ → (ZMod ((P : ℕ) ^ n))ˣ),
    A.uniform (fun ω α => E α ω) → ζ P (fun α ω => β α * E α ω) a = ζ P E a
  isExact : ∀ P ∈ primes, A.exactFamily P (ζ' P) κ'
  comparison : ∀ P ∈ primes, ∀ {σ : Type} [Fintype σ] [DecidableEq σ]
    (E : σ → A.Ω → ZMod ((P : ℕ) ^ n)) (a : σ × Fin n → ℝ≥0),
    A.uniform (fun ω α => E α ω) → A.distance P (ζ' P E a) (ζ P E a) ≤ comparisonError * ∑ q, (a q : ℝ)
  exchangeError : ℕ → ℝ → ℝ
  exchange : ∀ P ∈ primes, ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (α γ : σ)
    (a : σ × Fin n → ℝ≥0) (k : ℕ), α ≠ γ → interlaced (fun j => a (α, j)) (fun j => a (γ, j)) →
    2 * k + 8 ≤ minPrime → A.exchange P (ζ P) κ α γ a k (exchangeError k (∑ q, (a q : ℝ)))
  sizes : Finset ℝ
  sizes_nonneg : ∀ z ∈ sizes, 0 ≤ z
  liftRadius : ℕ
  slopeLoss : ℝ
  degreeError : ℝ
  residueError : ℝ
  mismatch : ℝ
  lift : ℝ → Fin n → A.Global
  lift_spec : ∀ z ∈ sizes, ∀ j : Fin n, A.regular (lift z j) ∧ A.stepBound (lift z j) liftRadius ∧
    A.degree (lift z j) ≤ (1 + slopeLoss) * ((j : ℕ) + 1) * κ * z + degreeError ∧
    ∀ P ∈ primes, ∃ E, A.coupled ((P : ℕ) ^ n) (fun _ : Unit => A.integerSample z 0) E mismatch ∧
      A.distance P (A.reduce P (lift z j)) (ζ P E (Pi.single ((), j) 1)) ≤ residueError
  radius : ℕ
  degreeCap : ℝ
  η : ℝ
  radius_pos : 1 ≤ radius
  eta_pos : 0 < η

-- Project 11 · P.M32193 · lines 59–73
namespace SizeWitness
variable {A : ArithmeticData} {n : ℕ} (S : SizeWitness A n)

def admissible (y : A.Global) : Prop := A.regular y ∧ A.stepBound y S.radius ∧ A.degree y ≤ S.degreeCap

def exceptionBudget : ℝ := 4 * (S.degreeCap + S.c₀ * (S.radius : ℝ) ^ 2) / S.η

def radiusError : ℝ := √(8 * S.radius * S.η)

def entropyError (p : ℝ) : ℝ := 4 * S.lam * √(Real.binEntropy p + p * (n * S.logCap))

def exceptAtMost (m : ℝ) (q : Nat.Primes → Prop) : Prop :=
  ∃ B : Finset Nat.Primes, (B.card : ℝ) ≤ m ∧ ∀ P ∈ S.primes, P ∉ B → q P

end SizeWitness

-- Project 11 · P.M32193 · lines 75–97
variable {A : ArithmeticData} {n : ℕ}

structure WitnessBounds (S : SizeWitness A n) (b : ℕ) (J t : ℝ) : Prop where
  count_lower : J ^ 9 / 2 ≤ S.primes.card
  prime_range : ∀ P ∈ S.primes, J ^ 10 ≤ (P : ℕ) ∧ ((P : ℕ) : ℝ) ≤ 2 * J ^ 10
  minPrime : J ^ 10 ≤ S.minPrime
  logCap : S.logCap = 11 * t
  c₀ : S.c₀ ≤ t ^ 2
  lam : (S.lam : ℝ) = (⌈t ^ b⌉₊ : ℕ)
  mass : (S.lam : ℝ) ^ 2 / 3 ≤ S.κ ∧ S.κ ≤ S.κ' ∧ S.κ' ≤ (1 + 3 / t ^ 2) * S.κ ∧
    S.κ' ≤ 2 / 5 * (S.lam : ℝ) ^ 2
  comparisonError : 0 ≤ S.comparisonError ∧ S.comparisonError ≤ √(2 * n) * S.lam / t ^ 2
  exchangeError : ∀ (k : ℕ) (s : ℝ), k ≤ J → 0 ≤ s → s ≤ J →
    0 ≤ S.exchangeError k s ∧ S.exchangeError k s ≤ n * (S.lam : ℝ) ^ 2 / (2 * t ^ 2)
  liftRadius : (S.liftRadius : ℝ) ≤ t ^ (b + 5)
  slopeLoss : S.slopeLoss = 3 / √(t)
  degreeError : 0 ≤ S.degreeError ∧ S.degreeError ≤ (S.lam : ℝ) ^ 2 * J / t ^ 17
  residueError : S.residueError ≤ S.lam * (4 / t ^ 3 + 1 / t ^ 5)
  mismatch : 0 ≤ S.mismatch ∧ S.mismatch ≤ J⁻¹ ^ 4
  sizes : ∀ z ∈ S.sizes, t ^ 2 ≤ z ∧ z ≤ 2 * J
  radius : S.radius = ⌊J ^ (1 / 4 : ℝ)⌋₊
  degreeCap : S.degreeCap = J ^ 3
  η : S.η = J⁻¹ ^ 2


-- Project 11 · P.M12451 · lines 15–16
def CertifiedSizes (A : ArithmeticData) (n : ℕ) (J t : ℝ) (sizes : Finset ℝ) : Prop :=
  ∃ S : SizeWitness A n, WitnessBounds S (growthParameter n) J t ∧
    ScaleBounds n (growthParameter n) (growthParameter n * 530) S.c₀ J t ∧ S.sizes = sizes

end RationalAbcReading.Preliminary
