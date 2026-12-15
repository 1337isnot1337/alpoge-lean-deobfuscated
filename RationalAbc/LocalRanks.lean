import RationalAbc.WitnessSelection

/-!
# Lengths from a residue family and a uniform frame

A label has a Witt coordinate and a Boolean component. Translating
a point changes the first component of each pair of frame functions.
The weights select only the component at the coordinate's own depth.
For a chosen family, evaluate each expanded atom at the resulting
filtration step. The rank difference defining length now holds by
reduction.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open scoped NNReal Real
open RationalAbcReading.LocalEstimate RationalAbcReading.UniformTransfer
open RationalAbcReading.WeightedCount.Support

noncomputable section

namespace RationalAbcReading.Preliminary

namespace Selection

-- Project 11 · P.M38138 · lines 19–29
abbrev Label {ι : Type} (dep : ι → ℕ) := WittCoordIdx dep × Bool

def depthOf {ι : Type} {dep : ι → ℕ} (β : WittCoordIdx dep) : ℕ := β.1.2

variable {ι Ω : Type}

def shift (dep : ι → ℕ) {N : ℕ} (y : ι → ZMod N)
    (E : Label dep → Ω → ZMod N) : Label dep → Ω → ZMod N
  | (β, false) => fun ω => E (β, false) ω + y (slotOf β) * E (β, true) ω
  | (β, true) => E (β, true)

def weights (dep : ι → ℕ) {n : ℕ} (s t : WittCoordIdx dep → ℝ≥0) :
    Label dep × Fin n → ℝ≥0 := fun q =>
  if (q.2 : ℕ) = depthOf q.1.1 then (if q.1.2 then t q.1.1 else s q.1.1) else 0

-- Project 11 · P.M38138 · lines 43–46
-- Only the evaluated filtration step and its rank appear here.
structure ResidueGeometry (A : ArithmeticData) where
  Space : Nat.Primes → Type
  [lat : ∀ P, Lattice (Space P)]
  step : ∀ P, A.Fibre P → ℝ → Space P
  rank : ∀ P, Space P → ℝ

attribute [instance] ResidueGeometry.lat

variable {A : ArithmeticData} {p n : ℕ} {dep : ι → ℕ} {σ : ℝ}

def primeOf (p : ℕ) [Fact p.Prime] : Nat.Primes := ⟨p, Fact.out⟩

-- Project 11 · P.M67108 · lines 71–74
-- The prime picks the fibre in A. The witness retains exactness
-- and a uniform frame, with no dependence on representatives.
structure LocalWitness (A : ArithmeticData) {ι : Type} [Fintype ι] [DecidableEq ι]
    (p : ℕ) [Fact p.Prime] [NeZero p] (n : ℕ) (dep : ι → ℕ) (σ : ℝ) : Type 1 where
  ζ : ResidueFamily A.Ω (A.Fibre (primeOf p)) p n
  E : Label dep → A.Ω → ZMod (p ^ n)
  exactness : A.exactFamily (primeOf p) ζ (σ ^ 2)
  uniform : A.uniform (fun ω α => E α ω)

namespace ResidueGeometry

variable (G : ResidueGeometry A)

-- Project 11 · P.M38138 · lines 43–46
def localAtom [Fact p.Prime] [NeZero p]
    (ζ : ResidueFamily A.Ω (A.Fibre (primeOf p)) p n)
    (E : Label dep → A.Ω → ZMod (p ^ n)) (σ : ℝ) [Fintype ι] [DecidableEq ι]
    (x : RankConstraint dep (ι → ZMod (p ^ n))) : G.Space (primeOf p) :=
  G.step (primeOf p) (ζ (shift dep x.y E) (weights dep x.s x.t)) (x.β * σ)

def value [Fintype ι] [DecidableEq ι] [Fact p.Prime] [NeZero p]
    (W : LocalWitness A p n dep σ)
    (x : LatticeExpression (RankConstraint dep (ι → ZMod (p ^ n)))) : ℝ :=
  G.rank (primeOf p) (x.eval (G.localAtom W.ζ W.E σ))

-- Project 11 · P.M01175 · line 25
-- Project 11 · P.M67108 · lines 74–76
def model : LocalLengthModel where
  Witness := by
    intro ι fin dec p hp hp₀ n dep σ
    exact LocalWitness A p n dep σ
  length := by
    intro ι fin dec p hp hp₀ n dep σ s W V y x x'
    exact rel (G.rank (primeOf p))
      ((localTest dep s p n y x).eval (G.localAtom W.ζ W.E σ))
      ((localTest dep s p n y x').eval (G.localAtom W.ζ W.E σ))

def ranks : LocalRanks G.model where
  value := by
    intro ι fin dec p hp hp₀ n dep σ W x
    exact G.value W x
  length_eq := by intros; rfl

end ResidueGeometry

end Selection

end RationalAbcReading.Preliminary
