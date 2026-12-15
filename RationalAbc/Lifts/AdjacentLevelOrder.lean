import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Abel
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Basic.NNReal.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace RationalAbcReading.Lifts

/-! ## Independent finite sums -/

open Classical in
structure IndependentFamily (ι X : Type) where
  carrier : ι → Set X
  independent : ∀ (s : Finset ι) (i : ι), i ∉ s →
    ∀ x : ι → X, (∀ j ∈ s, x j ∈ carrier j) →
      x i ∈ carrier i → Prop
  total : Finset ι → (ι → X) → ℝ
  eval : ι → X → ℝ
  insert_total : ∀ (s : Finset ι) (i : ι) (hi : i ∉ s)
    (x : ι → X) (hs : ∀ j ∈ s, x j ∈ carrier j)
    (hx : x i ∈ carrier i),
    independent s i hi x hs hx →
    total (insert i s) x = eval i (x i) + total s x

open Classical in
/-- Split the contribution of one index from an independent finite sum. -/
theorem split_independent_sum {ι X : Type}
    (F : IndependentFamily ι X) (x : ι → X) (s : Finset ι) (i : ι)
    (hx : ∀ j ∈ s, x j ∈ F.carrier j)
    (hind : ∀ (t : Finset ι) (ht : t ⊆ s) (hi : i ∉ t)
      (hs : ∀ j ∈ t, x j ∈ F.carrier j) (hi' : x i ∈ F.carrier i),
      F.independent t i hi x hs hi')
    (hi : i ∈ s) :
    F.total s x = F.eval i (x i) + F.total (s.erase i) x := by
  have ht : s.erase i ⊆ s := Finset.erase_subset i s
  have hs : ∀ j ∈ s.erase i, x j ∈ F.carrier j :=
    fun j hj => hx j (ht hj)
  have he := F.insert_total (s.erase i) i (Finset.notMem_erase i s)
    x hs (hx i hi)
    (hind (s.erase i) ht (Finset.notMem_erase i s) hs (hx i hi))
  rw [Finset.insert_erase hi] at he
  exact he

/-! ## Comparison across adjacent levels -/

/-- A level system with labelled evaluations and coherent changes of level. -/
structure LevelSystem (p : ℕ) [NeZero p] where
  Label : Type
  Fiber : ℕ → Type
  up : {j n : ℕ} → j ≤ n → Fiber j → Fiber n
  up_comp : ∀ {i j n : ℕ} (hij : i ≤ j) (hjn : j ≤ n) (x : Fiber i),
    up hjn (up hij x) = up (hij.trans hjn) x
  box : {j : ℕ} → Fiber j → Fiber j → Fiber j
  up_box : ∀ {j n : ℕ} (h : j ≤ n) (x y : Fiber j),
    up h (box x y) = box (up h x) (up h y)
  compare : {j : ℕ} → Label → Fiber j → Fiber j → Prop
  regular : {j : ℕ} → Label → Fiber j → Prop
  up_compare : ∀ {j n : ℕ} (h : j ≤ n) (a : Label) (x y : Fiber j),
    compare a x y → compare a (up h x) (up h y)
  up_regular : ∀ {j n : ℕ} (h : j ≤ n) (a : Label) (x : Fiber j),
    regular a x → regular a (up h x)

namespace LevelSystem

variable {p : ℕ} [NeZero p] (D : LevelSystem p)

/-- The three comparisons needed at a common evaluation level. -/
def Adjacent {n : ℕ} (a : D.Label) (x y : D.Fiber n) : Prop :=
  D.compare a x y ∧
  D.regular a (D.box y x) ∧
  D.compare a (D.box y x) (D.box y x)

/-- A lift certificate keeps the seed and its witness separate. -/
structure Certificate {n : ℕ} (a : D.Label) (seed target : D.Fiber n) where
  Witness : Type
  witness : Witness
  valid : Witness → Prop
  certified : valid witness
  mono : ∀ u : Witness, valid u → D.compare a seed target
  box_valid : ∀ u : Witness, valid u → D.regular a (D.box target seed)
  box_mono : ∀ u : Witness, valid u →
    D.regular a (D.box target seed) →
    D.compare a (D.box target seed) (D.box target seed)

/-- Each transition uses the hypotheses at its own level and label. -/
structure Tower (a : D.Label) where
  G : (j : ℕ) → D.Fiber j
  good : (j : ℕ) → D.Fiber j → Prop
  good_at : ∀ j, good j (G j)
  allowed : ℕ → Prop
  step : ∀ j, allowed j → good j (G j) →
    D.Certificate a (D.up (Nat.le_succ j) (G j)) (G (j + 1))

theorem transport_adjacent {j n : ℕ} (h : j ≤ n) (a : D.Label)
    (x y : D.Fiber j) (hxy : D.Adjacent a x y) :
    D.Adjacent a (D.up h x) (D.up h y) := by
  obtain ⟨h₁, h₂, h₃⟩ := hxy
  unfold Adjacent
  rw [← D.up_box h y x]
  exact ⟨D.up_compare h a x y h₁,
    D.up_regular h a (D.box y x) h₂,
    D.up_compare h a (D.box y x) (D.box y x) h₃⟩

end LevelSystem

variable {p : ℕ} [NeZero p] {D : LevelSystem p}

/-- Establish the order and both box properties at the next level. -/
theorem adjacent_level_order_step (a : D.Label) (L : D.Tower a)
    (j : ℕ) (hj : L.allowed j) :
    D.Adjacent a (D.up (Nat.le_succ j) (L.G j)) (L.G (j + 1)) := by
  let C := L.step j hj (L.good_at j)
  have hb := C.box_valid C.witness C.certified
  exact ⟨C.mono C.witness C.certified, hb,
    C.box_mono C.witness C.certified hb⟩

/-- Transport adjacent comparisons to a common upper level. -/
theorem adjacent_level_order (a : D.Label) (L : D.Tower a)
    {n j : ℕ} (S : ℕ → D.Fiber n)
    (hS : ∀ i (hi : i ≤ n), S i = D.up hi (L.G i))
    (hj : j < n) (hs : L.allowed j) :
    D.Adjacent a (S j) (S (j + 1)) := by
  have hn : j + 1 ≤ n := Nat.succ_le_of_lt hj
  have hstep := adjacent_level_order_step a L j hs
  have hcomp :
      D.up (Nat.le_of_lt hj) (L.G j) =
        D.up hn (D.up (Nat.le_succ j) (L.G j)) :=
    (D.up_comp (Nat.le_succ j) hn (L.G j)).symm
  rw [hS j (Nat.le_of_lt hj), hS (j + 1) hn, hcomp]
  exact D.transport_adjacent hn a _ _ hstep

/-! ## Quantitative reduction estimates -/

/-- Bound the logarithmic cost of a reduction of degree `k * R`. -/
theorem reduction_log_bound {k R : ℕ} {lam H : ℝ}
    (hl : 2 ≤ lam) (hk : (k : ℝ) ≤ lam)
    (hR : (R : ℝ) ≤ lam ^ 2) (hH : 0 ≤ H) (hH' : H ≤ lam) :
    ((k * R : ℕ) : ℝ) ≤ lam ^ 3 ∧
    Real.log (2 * H * ((k * R : ℕ) : ℝ)) ≤ lam ^ 5 := by
  have hl₀ : 0 ≤ lam := by nlinarith
  have hR₀ : 0 ≤ (R : ℝ) := Nat.cast_nonneg R
  have hd : ((k * R : ℕ) : ℝ) ≤ lam ^ 3 := by
    rw [Nat.cast_mul]
    calc
      (k : ℝ) * R ≤ lam * lam ^ 2 :=
        mul_le_mul hk hR hR₀ hl₀
      _ = lam ^ 3 := by ring
  have hd₀ : 0 ≤ ((k * R : ℕ) : ℝ) := Nat.cast_nonneg _
  have htwo : 2 * H ≤ lam * lam :=
    mul_le_mul hl hH' hH hl₀
  refine ⟨hd, ?_⟩
  calc
    Real.log (2 * H * ((k * R : ℕ) : ℝ))
        ≤ 2 * H * ((k * R : ℕ) : ℝ) :=
      Real.log_le_self (mul_nonneg (mul_nonneg (by norm_num) hH) hd₀)
    _ ≤ lam * lam * lam ^ 3 :=
      mul_le_mul htwo hd hd₀ (mul_nonneg hl₀ hl₀)
    _ = lam ^ 5 := by ring

/-- Data for the two distance estimates at a reduction prime. -/
structure ReductionData (p : ℕ) [NeZero p] where
  Label : Type
  Point : Type
  Target : Type
  metric : MetricSpace Target
  seed : Label → Target
  witness : Label → Point → Target
  reduced : Label → ℤ × ℤ → Target
  intermediate : Label → ℕ → Target
  excluded : Label → ℕ → Prop
  off : Label → ℤ × ℤ → Prop
  off_of_allowed : ∀ (a : Label) (Q : ℕ),
    ¬ excluded a Q → off a ((Q : ℤ), 1)
  eval_eq : ∀ (a : Label) (Q : ℕ),
    off a ((Q : ℤ), 1) →
    reduced a ((Q : ℤ), 1) = intermediate a Q

namespace ReductionData

variable (A : ReductionData p)

attribute [local instance] ReductionData.metric

/-- The normalized scale decreases with the level. -/
structure Scale where
  radius : ℕ → ℝ
  initial : radius 0 = 1
  anti : Antitone radius

/-- Combine the reduction estimate with the labelled comparison estimate. -/
theorem reduction_distance (a : A.Label) (Q : ℕ) (x : A.Point)
    (s : Scale) (B : ℝ) (hQ : ¬ A.excluded a Q)
    (hred : ∀ q : ℤ × ℤ, A.off a q →
      dist (A.seed a) (A.reduced a q) ≤ s.radius 5)
    (hcmp : dist (A.intermediate a Q) (A.witness a x) ≤ B) :
    dist (A.seed a) (A.witness a x) ≤ B + 1 := by
  have hoff := A.off_of_allowed a Q hQ
  have h₁ := hred ((Q : ℤ), 1) hoff
  rw [A.eval_eq a Q hoff] at h₁
  have h₂ : s.radius 5 ≤ 1 := by
    calc
      s.radius 5 ≤ s.radius 0 := s.anti (Nat.zero_le 5)
      _ = 1 := s.initial
  calc
    dist (A.seed a) (A.witness a x)
        ≤ dist (A.seed a) (A.intermediate a Q) +
          dist (A.intermediate a Q) (A.witness a x) :=
      dist_triangle _ _ _
    _ ≤ 1 + B := add_le_add (h₁.trans h₂) hcmp
    _ = B + 1 := add_comm _ _

end ReductionData

export ReductionData (reduction_distance)

end RationalAbcReading.Lifts
