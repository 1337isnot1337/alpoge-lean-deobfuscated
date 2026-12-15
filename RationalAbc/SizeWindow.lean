import RationalAbc.SizeWitness

/-!
# The two residue families before selecting good primes

The geometric levels have left endpoints starting at tᵇ/2 and a fixed
ratio. The first family uses a logarithmic sum at the left endpoints.
The second uses the exact integral of x over the same intervals.
A comparison controls the distance between these families for uniform
residue samples. IndividualLifts still allows a different exceptional
set for each size and each coordinate.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open scoped NNReal BigOperators

noncomputable section

namespace RationalAbcReading.Preliminary

-- Project 11 · P.M68397 · lines 15–17
def levelLo (η l : ℝ) : ℝ := l * (1 - η / 4)
def levelHi (η l : ℝ) : ℝ := l * (1 + η / 2)
def logRatio (η : ℝ) : ℝ := Real.log ((1 + η / 2) / (1 - η / 4))

-- Project 11 · P.M83340 · lines 28–31
def levelRatio (η : ℝ) : ℝ := (1 + η / 2) / (1 - η / 4)
def levelCount (θ η : ℝ) : ℕ := ⌊Real.log θ⁻¹ / logRatio η⌋₊
def levelAt (θ η L : ℝ) (k : ℕ) : ℝ := θ * L * levelRatio η ^ k / (1 - η / 4)
def levels (θ η L : ℝ) : Finset ℝ := (Finset.range (levelCount θ η)).image (levelAt θ η L)

-- Project 11 · P.M27798 · lines 14–20
abbrev mesh (t : ℝ) : ℝ := t⁻¹ ^ 2
theorem mesh_bounds {t : ℝ} (h : 3 ≤ t) : 0 < mesh t ∧ mesh t < 1 / 4 := by
  refine ⟨by positivity, ?_⟩
  rw [mesh, inv_pow, inv_lt_comm₀ (by positivity) (by norm_num)]
  nlinarith
abbrev ceilingScale (b : ℕ) (t : ℝ) : ℕ := ⌈t ^ b⌉₊
theorem le_ceilingScale {b : ℕ} {t : ℝ} : t ^ b ≤ ceilingScale b t := Nat.le_ceil _

-- Project 11 · P.M27798 · lines 36–37
abbrev quadraticMass (t : ℝ) (Λ : Finset ℝ) : ℝ := ∑ l ∈ Λ, levelLo (mesh t) l ^ 2 * logRatio (mesh t)
abbrev linearMass (t : ℝ) (Λ : Finset ℝ) : ℝ := ∑ l ∈ Λ, levelLo (mesh t) l * logRatio (mesh t)

-- Project 11 · P.M11504 · lines 21–22
def exactMass (η : ℝ) (Λ : Finset ℝ) : ℝ := ∑ l ∈ Λ, (levelHi η l ^ 2 - levelLo η l ^ 2) / 2
def exactLinearMass (η : ℝ) (Λ : Finset ℝ) : ℝ := ∑ l ∈ Λ, (levelHi η l - levelLo η l)


-- Project 11 · P.M27798 · lines 39–45
structure LevelData (A : ArithmeticData) {n : ℕ} (b C : ℕ) (J t : ℝ) (Λ : Finset ℝ)
    (ζ : ∀ P : Nat.Primes, ResidueFamily A.Ω (A.Fibre P) P n) : Prop where
  t_large : 3 ≤ t
  mem : ∀ l ∈ Λ, 0 < l ∧ levelHi (mesh t) l ≤ t ^ b
  card : (Λ.card : ℝ) ≤ 2 * t ^ 2
  lifts : A.levelLifts C J t Λ ζ

-- Project 11 · P.M06879 · lines 83–88
structure ApproximatesLevels (A : ArithmeticData) (P : Nat.Primes) {n : ℕ}
    (η : ℝ) (Λ : Finset ℝ) (lam : ℝ≥0)
    (ζ' ζ : ResidueFamily A.Ω (A.Fibre P) P n) : Prop where
  rules : A.familyRules P ζ' (exactMass η Λ) (exactLinearMass η Λ) lam
  isExact : A.exactFamily P ζ' (exactMass η Λ)
  comparison : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → A.Ω → ZMod ((P : ℕ) ^ n)) (a : σ × Fin n → ℝ≥0),
    A.uniform (fun ω α => E α ω) → A.distance P (ζ' E a) (ζ E a) ≤ √(2 * n) * η * (∑ q, (a q : ℝ)) * lam

-- Project 11 · P.M36416 · lines 12–26
structure SizeWindow (A : ArithmeticData) (n : ℕ) where
  b : ℕ
  C : ℕ
  c₀ : ℝ
  J : ℝ
  t : ℝ
  hA : A.heightBound c₀
  bounds : ScaleBounds n b C c₀ J t
  ζ : ∀ P : Nat.Primes, ResidueFamily A.Ω (A.Fibre P) (P : ℕ) n
  ζ' : ∀ P : Nat.Primes, ResidueFamily A.Ω (A.Fibre P) (P : ℕ) n
  liftData : LevelData A b C J t (levels (1 / 2) (mesh t) (t ^ b)) ζ
  approximates : ∀ P : Nat.Primes, J ^ 10 ≤ (P : ℕ) → (P : ℕ) ≤ 2 * J ^ 10 →
    ApproximatesLevels A P (mesh t) (levels (1 / 2) (mesh t) (t ^ b)) (ceilingScale b t) (ζ' P) (ζ P)

def SizeWindow.Λ {A : ArithmeticData} {n : ℕ} (W : SizeWindow A n) : Finset ℝ := levels (1 / 2) (mesh W.t) (W.t ^ W.b)

-- Project 11 · P.M36416 · lines 32–35
def MassBounds (A : ArithmeticData) : Prop := ∀ {n : ℕ} (W : SizeWindow A n),
  ((ceilingScale W.b W.t : ℕ) : ℝ) ^ 2 / 3 ≤ quadraticMass W.t W.Λ ∧ quadraticMass W.t W.Λ ≤ exactMass (mesh W.t) W.Λ ∧
  exactMass (mesh W.t) W.Λ ≤ (1 + 3 / W.t ^ 2) * quadraticMass W.t W.Λ ∧
  exactMass (mesh W.t) W.Λ ≤ 2 / 5 * ((ceilingScale W.b W.t : ℕ) : ℝ) ^ 2

-- Project 11 · P.M36416 · lines 37–46
namespace SizeWindow
variable {A : ArithmeticData} {n : ℕ} (W : SizeWindow A n)
def liftRadius : ℕ := ⌊W.t ^ (W.b + 5)⌋₊
def slopeLoss : ℝ := 3 / √W.t
def degreeError : ℝ := 2 * W.t ^ 2 * (W.t ^ (W.b + W.C) + 2 * W.c₀ * W.t ^ (2 * W.b + 10))
def residueError : ℝ := 2 * W.t ^ 2 * (3 + 2 * W.t ^ (W.b - 5))
def comparisonError : ℝ := √(2 * n) * mesh W.t * (ceilingScale W.b W.t : ℝ)
def exchangeError (k : ℕ) (s : ℝ) : ℝ := mesh W.t * (n * quadraticMass W.t W.Λ) +
  2 * n * k * (2 + 2 * n + n * s) * (W.Λ.card + 1) ^ 2 * (ceilingScale W.b W.t : ℝ) ^ 2 / ⌈W.J ^ 10⌉₊
end SizeWindow

-- Project 11 · P.M36416 · lines 48–53
def IndividualLifts (A : ArithmeticData) : Prop := ∀ {n : ℕ} (W : SizeWindow A n) (j : Fin n) (z : ℝ),
  W.t ^ 2 ≤ z → z ≤ 2 * W.J → ∃ (y : A.Global) (B : Finset Nat.Primes),
    A.regular y ∧ A.stepBound y W.liftRadius ∧ A.degree y ≤ (1 + W.slopeLoss) * ((j : ℕ) + 1) * quadraticMass W.t W.Λ * z + W.degreeError ∧
    (B.card : ℝ) ≤ 2 * W.t⁻¹ ^ 3 * primeCount W.J + 2 * W.J ^ 4 ∧
    ∀ P ∈ primeWindow W.J, P ∉ B → ∃ E, A.coupled ((P : ℕ) ^ n) (fun _ : Unit => A.integerSample z 0) E (W.J⁻¹ ^ 4) ∧
      A.distance P (A.reduce P y) (W.ζ P E (Pi.single ((), j) 1)) ≤ W.residueError

-- Project 11 · P.M36416 · lines 56–61
def ExchangeBounds (A : ArithmeticData) : Prop := ∀ {n : ℕ} (W : SizeWindow A n),
  (∀ P ∈ primeWindow W.J, ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (α γ : σ) (a : σ × Fin n → ℝ≥0) (k : ℕ), α ≠ γ →
    interlaced (fun j => a (α, j)) (fun j => a (γ, j)) → 2 * k + 8 ≤ ⌈W.J ^ 10⌉₊ →
    A.exchange P (W.ζ P) (quadraticMass W.t W.Λ) α γ a k (W.exchangeError k (∑ q, (a q : ℝ)))) ∧
  ∀ (k : ℕ) (s : ℝ), (k : ℝ) ≤ W.J → 0 ≤ s → s ≤ W.J →
    0 ≤ W.exchangeError k s ∧ W.exchangeError k s ≤ n * ((ceilingScale W.b W.t : ℕ) : ℝ) ^ 2 / (2 * W.t ^ 2)

-- Project 11 · P.M36416 · lines 64–70
def FamilyLaws (A : ArithmeticData) : Prop := ∀ {n : ℕ} (W : SizeWindow A n), ∀ P ∈ primeWindow W.J,
  A.familyRules P (W.ζ P) (quadraticMass W.t W.Λ) (linearMass W.t W.Λ) (ceilingScale W.b W.t) ∧
  A.exactFamily P (W.ζ' P) (exactMass (mesh W.t) W.Λ) ∧
  (∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → A.Ω → ZMod ((P : ℕ) ^ n)) (a : σ × Fin n → ℝ≥0),
    A.uniform (fun ω α => E α ω) → A.distance P (W.ζ' P E a) (W.ζ P E a) ≤ W.comparisonError * ∑ q, (a q : ℝ)) ∧
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → A.Ω → ZMod ((P : ℕ) ^ n)) a (β : σ → (ZMod ((P : ℕ) ^ n))ˣ),
    A.uniform (fun ω α => E α ω) → W.ζ P (fun α ω => β α * E α ω) a = W.ζ P E a

-- Project 11 · P.M36416 · lines 72–74
def AssembleWitness (A : ArithmeticData) : Prop := ∀ {n : ℕ} (W : SizeWindow A n) (𝔖 : Finset ℝ),
  (∀ z ∈ 𝔖, W.t ^ 2 ≤ z ∧ z ≤ 2 * W.J) → 100 * (n : ℝ) * 𝔖.card ≤ W.t ^ 3 →
  ∃ S : SizeWitness A n, WitnessBounds S W.b W.J W.t ∧ S.sizes = 𝔖 ∧ S.c₀ = W.c₀ ∧ S.ζ = W.ζ ∧ S.ζ' = W.ζ'

end RationalAbcReading.Preliminary
