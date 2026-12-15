import RationalAbc.Lifts.MetricCone
import RationalAbc.Lifts.ShiftWidthAndPre
import Mathlib.Data.Nat.Prime.Basic
import RationalAbc.Lifts.ConeAlgebra
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Basic.NNReal.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A single preliminary lift step

Project 11 · P.M11478 · lines 15–152.

The geometric interface records the one-step operations and the estimates
used by the preliminary lift. The proof constructs the three-point chart,
transfers interpolation through the box operation, and proves centeredness
of the reduced target from independence.

The arithmetic estimates use the logarithm of the cardinality of
`ZMod (p ^ (j + 1))` and the corresponding product alphabet.
-/

open scoped NNReal BigOperators

noncomputable section

namespace RationalAbcReading.Lifts

open MetricCone

namespace SinglePreStep

open ShiftWidthAndPre (lowerEndpoint upperEndpoint widthInterval widthProfile)

variable {p : ℕ} [NeZero p]
variable {Ω F B : Type} [MetricSpace F] [MetricCone F] [HadamardSpace F]

/-- The alphabet at precision `k`. -/
abbrev Alphabet (p k : ℕ) [NeZero p] := ZMod (p ^ k)

/-- An observation with values in the precision alphabet. -/
abbrev Observation (p : ℕ) [NeZero p] (Ω : Type) (k : ℕ) :=
  Ω → Alphabet p k

/-- A cone-valued function of an observation. -/
abbrev Signal (p : ℕ) [NeZero p] (Ω F : Type) (k : ℕ) :=
  Observation p Ω k → F

-- Project 11 · P.M11478 · lines 38–43
/-- The affine observation with integral slope `s`. -/
def affine {k : ℕ} (A₁ A₂ : Observation p Ω k) (s : ℤ) :
    Observation p Ω k :=
  fun ω => A₁ ω + (s : Alphabet p k) * A₂ ω

/-- The joint observation of two alphabet coordinates. -/
def joint {k : ℕ} (A₁ A₂ : Observation p Ω k) :
    Ω → Alphabet p k × Alphabet p k :=
  fun ω => (A₁ ω, A₂ ω)

/-- A finite point of the projective chart. -/
def chartPoint (p : ℕ) [NeZero p] (s : ℕ) : OnePoint (ZMod p) :=
  ((s : ZMod p) : OnePoint (ZMod p))

/-- Three distinct integral slopes in the range of the chart. -/
structure ThreeSlopes where
  slope : Fin 3 → ℕ
  distinct : Function.Injective slope
  small : ∀ i, slope i < 7

namespace ThreeSlopes

/-- The three finite points associated with the integral slopes. -/
def point (d : ThreeSlopes) (p : ℕ) [NeZero p] :
    Fin 3 → OnePoint (ZMod p) :=
  fun i => chartPoint p (d.slope i)

/-- The support of the three-point interpolation. -/
def support (d : ThreeSlopes) (p : ℕ) [NeZero p] :
    Set (OnePoint (ZMod p)) :=
  Set.range (d.point p)

-- Project 11 · P.M11478 · lines 68–73
theorem slope_lt (d : ThreeSlopes) (hp : 7 ≤ p) (i : Fin 3) :
    d.slope i < p :=
  lt_of_lt_of_le (d.small i) hp

theorem point_injective (d : ThreeSlopes) (hp : 7 ≤ p) :
    Function.Injective (d.point p) := by
  intro i j hij
  have he : (d.slope i : ZMod p) = (d.slope j : ZMod p) := by
    apply OnePoint.coe_injective
    exact hij
  apply d.distinct
  have hval := congrArg ZMod.val he
  rw [ZMod.val_cast_of_lt (d.slope_lt hp i),
    ZMod.val_cast_of_lt (d.slope_lt hp j)] at hval
  exact hval

open Classical in
/-- Extend three values to the projective chart by zero. -/
def extend (d : ThreeSlopes) (p : ℕ) [NeZero p] {Y : Type} [Zero Y]
    (c : Fin 3 → Y) : OnePoint (ZMod p) → Y :=
  Function.extend (d.point p) c (fun _ => 0)

-- Project 11 · P.M11478 · lines 71–73
theorem extend_point (d : ThreeSlopes) (hp : 7 ≤ p)
    {Y : Type} [Zero Y] (c : Fin 3 → Y) (i : Fin 3) :
    d.extend p c (d.point p i) = c i := by
  classical
  exact (d.point_injective hp).extend_apply c (fun _ => 0) i

-- Project 11 · P.M11478 · lines 79–82
theorem extend_on_support (d : ThreeSlopes) (hp : 7 ≤ p)
    {Y : Type} [Zero Y] (c : Fin 3 → Y) (P : Y → Prop)
    (hc : ∀ i, P (c i)) :
    ∀ z ∈ d.support p, P (d.extend p c z) := by
  rintro z ⟨i, rfl⟩
  rw [d.extend_point hp]
  exact hc i

end ThreeSlopes

open Classical in
/-- The affine chart of two signals, including the point at infinity. -/
def signalChart {k : ℕ} (x y : Signal p Ω F k)
    (A₁ A₂ : Observation p Ω k) : OnePoint (ZMod p) → F :=
  Function.extend ((↑) : ZMod p → OnePoint (ZMod p))
    (fun a => x (affine A₁ A₂ (a.val : ℤ)) ⊞₂ y A₂)
    (fun _ => x A₂)

-- Project 11 · P.M11478 · lines 38–43
theorem signalChart_apply {k : ℕ} (x y : Signal p Ω F k)
    (A₁ A₂ : Observation p Ω k) {s : ℕ} (hs : s < p) :
    signalChart x y A₁ A₂ (chartPoint p s) =
      x (affine A₁ A₂ (s : ℤ)) ⊞₂ y A₂ := by
  classical
  unfold signalChart chartPoint
  rw [OnePoint.coe_injective.extend_apply, ZMod.val_cast_of_lt hs]

-- Project 11 · P.M11478 · lines 46–50
private theorem precision_log_bound {p j n : ℕ} (hp : 1 ≤ p)
    (hj : j < n) {t : ℝ} (hn : (n : ℝ) * Real.log p ≤ t ^ 2) :
    ((j : ℝ) + 1) * Real.log p ≤ t ^ 2 := by
  have hj' : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
  have hlog : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp)
  nlinarith [mul_le_mul_of_nonneg_right hj' hlog]

-- Project 11 · P.M11478 · lines 110–115
private theorem alphabet_log_bound {j n : ℕ} (hp : 1 ≤ p)
    (hj : j < n) {t : ℝ} (hn : (n : ℝ) * Real.log p ≤ t ^ 2)
    (ht : 0 ≤ t) :
    Real.sqrt (Real.log (Fintype.card (Alphabet p (j + 1)) : ℝ)) ≤ t := by
  have h := precision_log_bound hp hj hn
  unfold Alphabet
  rw [ZMod.card, Nat.cast_pow, Real.log_pow, Nat.cast_add, Nat.cast_one]
  exact (Real.sqrt_le_sqrt h).trans (Real.sqrt_sq ht).le

-- Project 11 · P.M11478 · lines 125–130
private theorem joint_log_bound {j n : ℕ} (hp : 1 ≤ p)
    (hj : j < n) {t : ℝ} (hn : (n : ℝ) * Real.log p ≤ t ^ 2)
    (ht : 0 ≤ t) :
    Real.sqrt (Real.log
      (Fintype.card (Alphabet p (j + 1) × Alphabet p (j + 1)) : ℝ)) ≤
      3 / 2 * t := by
  have h := precision_log_bound hp hj hn
  have hp' : 0 < (p : ℝ) := by
    exact_mod_cast hp
  refine (Real.sqrt_le_sqrt ?_).trans
    (Real.sqrt_sq (show 0 ≤ 3 / 2 * t by positivity)).le
  unfold Alphabet
  rw [Fintype.card_prod, ZMod.card, Nat.cast_mul, Nat.cast_pow,
    Real.log_mul (by positivity) (by positivity), Real.log_pow,
    Nat.cast_add, Nat.cast_one]
  nlinarith [sq_nonneg t]

/-- The probability and cone operations used in one preliminary step.

The independence rule concerns two measurable cone elements. Its
centeredness conclusion requires centeredness of both summands.
-/
structure LiftGeometry (p : ℕ) [NeZero p] (Ω F B : Type)
    [MetricSpace F] [MetricCone F] [HadamardSpace F] where
  slopes : ThreeSlopes
  admissible : ℝ → ℝ → Prop
  length_nonneg : ∀ {η l}, admissible η l → 0 ≤ l
  uniform : {α : Type} → (Ω → α) → Prop
  independent : {α β : Type} → (Ω → α) → (Ω → β) → Prop
  measurable : {α : Type} → (Ω → α) → F → Prop
  centered : F → Prop
  entropy : {α : Type} → (Ω → α) → ℝ
  entropy_uniform : ∀ {α : Type} [Fintype α] (A : Ω → α),
    uniform A → entropy A = Real.log (Fintype.card α : ℝ)
  affine_uniform : ∀ {k : ℕ} (A₁ A₂ : Observation p Ω k),
    uniform (joint A₁ A₂) → ∀ s : ℤ,
      uniform (affine A₁ A₂ s) ∧ uniform A₂ ∧
      independent (affine A₁ A₂ s) A₂
  measurable_mono : ∀ {α β : Type} {A : Ω → α} {C : Ω → β} {x : F},
    measurable A x → (∀ a b, C a = C b → A a = A b) → measurable C x
  measurable_smul : ∀ {α : Type} {A : Ω → α} {x : F},
    measurable A x → ∀ r : ℝ≥0, measurable A (r • x)
  measurable_box : ∀ {α : Type} {A : Ω → α} {x y : F},
    measurable A x → measurable A y → measurable A (x ⊞₂ y)
  centered_smul : ∀ {x : F}, centered x → ∀ r : ℝ≥0, centered (r • x)
  independent_centered_box :
    ∀ {α β : Type} {A : Ω → α} {C : Ω → β} {x y : F},
      independent A C → centered x → measurable A x → measurable C y →
      centered y → centered (x ⊞₂ y)
  box_norm_le : ∀ x y : F, dist (x ⊞₂ y) 0 ≤ dist x 0 + dist y 0
  smul_norm : ∀ (r : ℝ≥0) (x : F), dist (r • x) 0 = (r : ℝ) * dist x 0
  regular : B → Prop
  good : B → Prop
  good_regular : ∀ {g}, good g → regular g
  below : B → B → Prop
  ceiling : B
  below_refl : ∀ g, below g g
  evaluate : ∀ k : ℕ, B → Signal p Ω F k
  upper : B → B
  scale : ℝ≥0 → B → B
  normalize : ℝ≥0 → B → B
  parameters : ∀ {η l}, admissible η l → 0 < η ∧ η < 1 / 4 ∧ 2 ≤ l
  -- A profile is always relative to one operator at the current step.
  Operator : ℝ → ℝ → B → Type
  lift : ∀ {η l g}, Operator η l g → ℝ≥0 → (ℝ → ℝ≥0) → B → Prop
  lift_regular : ∀ {η l g} {O : Operator η l g} {r γ x},
    lift O r γ x → regular x
  lift_scale : ∀ {η l g} {O : Operator η l g} {r γ x},
    admissible η l → good g → lift O r γ x → ∀ a,
    lift O (a * r) (fun μ => a * γ μ) (scale a x)
  -- P.M09112, w265756. Truncation requires a bounded, supported profile.
  lift_clip : ∀ {η l g} {O : Operator η l g} {r γ x c},
    admissible η l → good g → lift O r γ x →
    c ≠ 0 → c ≤ r → (∀ μ, γ μ ≤ r) → (∀ μ ∉ widthInterval η l, γ μ = 0) →
    lift O c (fun μ => min c (γ μ)) (normalize c x)
  -- P.M41081, lines 69–71. Compare lifts for the same operator.
  lift_mono : ∀ {η l g} {O : Operator η l g} {r r' γ γ' x y},
    admissible η l → good g → lift O r γ x → lift O r' γ' y →
    r ≤ r' → (∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ ≤ γ' μ) → below x y
  signal_measurable : ∀ {k : ℕ} {g : B}, regular g →
    ∀ A : Observation p Ω k, uniform A → measurable A (evaluate k g A)
  signal_centered : ∀ {k : ℕ} {g : B}, regular g →
    ∀ A : Observation p Ω k, uniform A → centered (evaluate k g A)
  signal_norm_le : ∀ {k : ℕ} {g : B}, regular g → below g ceiling →
    ∀ A : Observation p Ω k, uniform A →
      dist (evaluate k g A) 0 ≤
        Real.sqrt (Real.log (Fintype.card (Alphabet p k) : ℝ))
  theta : ℝ → ℝ → ℝ≥0
  coefficient : ℝ → ℝ → ℝ≥0
  reduce : ℝ≥0 → F → F
  interpolate :
    Set (OnePoint (ZMod p)) → (OnePoint (ZMod p) → F) → ZMod p → F
  interpolate_congr :
    ∀ (S : Set (OnePoint (ZMod p))) (x y : OnePoint (ZMod p) → F),
      (∀ z ∈ S, x z = y z) → ∀ a, interpolate S x a = interpolate S y a
  interpolate_measurable :
    ∀ {α : Type} (A : Ω → α) (S : Set (OnePoint (ZMod p)))
      (x : OnePoint (ZMod p) → F),
      (∀ z ∈ S, measurable A (x z)) →
      ∀ a, measurable A (interpolate S x a)
  interpolate_norm_le :
    ∀ (x : Fin 3 → F) (a : ZMod p), 7 ≤ p →
      dist (interpolate (slopes.support p) (slopes.extend p x) a) 0 ≤
        dist (x 0) 0 + dist (x 1) 0 + dist (x 2) 0
  reduction_estimate :
    ∀ {α β : Type} {A : Ω → α} {Z : Ω → β} {x y : F},
      uniform A → independent A Z → measurable A x → measurable Z y →
      ∀ r : ℝ≥0, centered x → centered (reduce r x) →
        dist (reduce r (x ⊞₂ y)) (reduce r x ⊞₂ reduce r y) ^ 2 ≤
          (2 * dist x 0 + 2 * (r : ℝ) * Real.sqrt (entropy A)) *
            dist (reduce r y) 0

namespace LiftGeometry

variable (D : LiftGeometry p Ω F B)

/-- Interpolation at the finite chart point `6`. -/
def interpolateThree (x : Fin 3 → F) : F :=
  D.interpolate (D.slopes.support p) (D.slopes.extend p x) (6 : ZMod p)

/-- Interpolate the three values and apply the reduction. -/
def reducedThree (η l : ℝ) (x : Fin 3 → F) : F :=
  D.reduce (D.theta η l) (D.interpolateThree x)

-- Project 11 · P.M11478 · lines 52–53
/-- The three scaled box sums in the preliminary step. -/
def samples (g : B) (l : ℝ) {k : ℕ} (A₁ A₂ : Observation p Ω k)
    (i : Fin 3) : F :=
  l.toNNReal • D.evaluate k (D.upper g)
    (affine A₁ A₂ (D.slopes.slope i : ℤ)) ⊞₂
      l.toNNReal • D.evaluate k g A₂

/-- The projective extension of the three scaled box sums. -/
def scaledChart (g : B) (l : ℝ) {k : ℕ} (A₁ A₂ : Observation p Ω k) :
    OnePoint (ZMod p) → F :=
  signalChart
    (fun E => l.toNNReal • D.evaluate k (D.upper g) E)
    (fun E => l.toNNReal • D.evaluate k g E) A₁ A₂

-- Project 11 · P.M11478 · lines 66–70
theorem scaledChart_point (hp : 7 ≤ p) (g : B) (l : ℝ)
    {k : ℕ} (A₁ A₂ : Observation p Ω k) (i : Fin 3) :
    D.scaledChart g l A₁ A₂ (D.slopes.point p i) =
      D.samples g l A₁ A₂ i := by
  exact signalChart_apply
    (fun E => l.toNNReal • D.evaluate k (D.upper g) E)
    (fun E => l.toNNReal • D.evaluate k g E)
    A₁ A₂ (D.slopes.slope_lt hp i)

-- Project 11 · P.M11478 · lines 71–78
theorem interpolateThree_eq (hp : 7 ≤ p) (x : Fin 3 → F)
    (X : OnePoint (ZMod p) → F)
    (hX : ∀ i, X (D.slopes.point p i) = x i) :
    D.interpolateThree x =
      D.interpolate (D.slopes.support p) X (6 : ZMod p) := by
  unfold interpolateThree
  refine D.interpolate_congr _ _ _ ?_ _
  rintro z ⟨i, rfl⟩
  rw [D.slopes.extend_point hp, hX i]

-- Project 11 · P.M11478 · lines 79–87
theorem interpolateThree_box (hp : 7 ≤ p)
    (x c : Fin 3 → F) (X : OnePoint (ZMod p) → F)
    (hX : ∀ i, X (D.slopes.point p i) = x i)
    (hbox :
      D.interpolate (D.slopes.support p)
        (fun z => X z ⊞₂ D.slopes.extend p c z) (6 : ZMod p) =
      D.interpolate (D.slopes.support p) X (6 : ZMod p) ⊞₂
        D.interpolate (D.slopes.support p)
          (D.slopes.extend p c) (6 : ZMod p)) :
    D.interpolateThree (fun i => x i ⊞₂ c i) =
      D.interpolateThree x ⊞₂ D.interpolateThree c := by
  have hsum :
      ∀ i, (fun z => X z ⊞₂ D.slopes.extend p c z)
        (D.slopes.point p i) = x i ⊞₂ c i := by
    intro i
    simp only [hX i, D.slopes.extend_point hp]
  calc
    D.interpolateThree (fun i => x i ⊞₂ c i) =
        D.interpolate (D.slopes.support p)
          (fun z => X z ⊞₂ D.slopes.extend p c z) (6 : ZMod p) :=
      D.interpolateThree_eq hp
        (fun i => x i ⊞₂ c i)
        (fun z => X z ⊞₂ D.slopes.extend p c z)
        hsum
    _ = D.interpolate (D.slopes.support p) X (6 : ZMod p) ⊞₂
          D.interpolate (D.slopes.support p)
            (D.slopes.extend p c) (6 : ZMod p) := hbox
    _ = D.interpolateThree x ⊞₂ D.interpolateThree c := by
      rw [D.interpolateThree_eq hp x X hX]
      rfl

-- Project 11 · P.M11478 · lines 92–94, 108
theorem interpolateThree_measurable (hp : 7 ≤ p)
    {α : Type} (A : Ω → α) (x : Fin 3 → F)
    (hx : ∀ i, D.measurable A (x i)) :
    D.measurable A (D.interpolateThree x) := by
  exact D.interpolate_measurable A (D.slopes.support p)
    (D.slopes.extend p x)
    (D.slopes.extend_on_support hp x (D.measurable A) hx)
    (6 : ZMod p)

-- Project 11 · P.M11478 · lines 90–94
theorem samples_measurable {g : B} (hg : D.regular g)
    (hu : D.regular (D.upper g)) (l : ℝ)
    {k : ℕ} (A₁ A₂ : Observation p Ω k)
    (hE : D.uniform (joint A₁ A₂)) :
    ∀ i, D.measurable (joint A₁ A₂) (D.samples g l A₁ A₂ i) := by
  intro i
  obtain ⟨ha, hb, _⟩ :=
    D.affine_uniform A₁ A₂ hE (D.slopes.slope i : ℤ)
  have hfirst := D.signal_measurable hu _ ha
  have hsecond := D.signal_measurable hg _ hb
  unfold samples
  apply D.measurable_box
  · apply D.measurable_smul
    refine D.measurable_mono hfirst ?_
    intro a b hab
    have h₁ : A₁ a = A₁ b := congrArg Prod.fst hab
    have h₂ : A₂ a = A₂ b := congrArg Prod.snd hab
    simp only [affine, h₁, h₂]
  · apply D.measurable_smul
    exact D.measurable_mono hsecond
      (fun _ _ hab => congrArg Prod.snd hab)

-- Project 11 · P.M11478 · lines 102–107
/-- Independence of the affine observation and the second coordinate
gives centeredness of the reduced box sum. -/
theorem centered_target {g q : B} (hg : D.regular g) (hq : D.regular q)
    (η l : ℝ) {k : ℕ} (A₁ A₂ : Observation p Ω k)
    (hE : D.uniform (joint A₁ A₂)) :
    D.centered
      (D.evaluate k q (affine A₁ A₂ 6) ⊞₂
        D.coefficient η l • D.evaluate k g A₂) := by
  obtain ⟨ha, hb, hind⟩ := D.affine_uniform A₁ A₂ hE 6
  have hq₀ := D.signal_centered hq _ ha
  have hq₁ := D.signal_measurable hq _ ha
  have hg₀ := D.signal_centered hg _ hb
  have hg₁ := D.signal_measurable hg _ hb
  exact D.independent_centered_box hind hq₀ hq₁
    (D.measurable_smul hg₁ (D.coefficient η l))
    (D.centered_smul hg₀ (D.coefficient η l))

-- Project 11 · P.M11478 · lines 110–121
theorem samples_norm_le {g : B}
    (hg : D.regular g) (hu : D.regular (D.upper g))
    (hgb : D.below g D.ceiling) (hub : D.below (D.upper g) D.ceiling)
    {j n : ℕ} (hp : 1 ≤ p) (hj : j < n)
    {l t : ℝ} (hl : 0 ≤ l)
    (hn : (n : ℝ) * Real.log p ≤ t ^ 2) (ht : 0 ≤ t)
    (A₁ A₂ : Observation p Ω (j + 1))
    (hE : D.uniform (joint A₁ A₂)) :
    ∀ i, dist (D.samples g l A₁ A₂ i) 0 ≤ 2 * l * t := by
  intro i
  obtain ⟨ha, hb, _⟩ :=
    D.affine_uniform A₁ A₂ hE (D.slopes.slope i : ℤ)
  have hcard := alphabet_log_bound hp hj hn ht
  have hfirst := (D.signal_norm_le hu hub _ ha).trans hcard
  have hsecond := (D.signal_norm_le hg hgb _ hb).trans hcard
  unfold samples
  refine (D.box_norm_le _ _).trans ?_
  rw [D.smul_norm, D.smul_norm, Real.coe_toNNReal _ hl]
  nlinarith [mul_le_mul_of_nonneg_left hfirst hl,
    mul_le_mul_of_nonneg_left hsecond hl]

-- Project 11 · P.M11478 · lines 122–124
theorem interpolateThree_norm_le (hp : 7 ≤ p)
    (x : Fin 3 → F) {l t : ℝ}
    (hx : ∀ i, dist (x i) 0 ≤ 2 * l * t) :
    dist (D.interpolateThree x) 0 ≤ 6 * l * t := by
  refine (D.interpolate_norm_le x 6 hp).trans ?_
  nlinarith [hx 0, hx 1, hx 2]

end LiftGeometry

/-- The one-step geometric hypotheses for a lift sequence.

The chart reduction identity is assumed at the finite evaluation point
`6`. The normalization comparison uses a support cutoff.
-/
structure StepData (D : LiftGeometry p Ω F B)
    (η l : ℝ) (j : ℕ) (g next q : B) : Prop where
  next_below : D.below next D.ceiling
  upper_regular : D.admissible η l → D.good g → D.regular (D.upper g)
  upper_below : D.admissible η l → D.good g →
    D.below (D.upper g) D.ceiling
  output_regular : D.admissible η l → D.good g → D.regular q
  output_below : D.below q D.ceiling
  -- These are the two unscaled lifts in the step, before comparison.
  step_lifts :
    ∃ O : D.Operator η l g,
      D.lift O 1 ((widthInterval η l).indicator fun _ => 1) next ∧
      D.lift O (upperEndpoint η l).toNNReal (widthProfile η l) q
  chart_box :
    D.admissible η l → D.good g →
    ∀ (A₁ A₂ : Observation p Ω (j + 1))
      {Δ : Type} (Z : Ω → Δ),
      D.uniform (joint A₁ A₂) → D.independent (joint A₁ A₂) Z →
      ∀ c : OnePoint (ZMod p) → F,
        (∀ z ∈ D.slopes.support p, D.measurable Z (c z)) →
        ∀ a : ZMod p,
          D.interpolate (D.slopes.support p)
            (fun z => D.scaledChart g l A₁ A₂ z ⊞₂ c z) a =
          D.interpolate (D.slopes.support p) (D.scaledChart g l A₁ A₂) a ⊞₂
            D.interpolate (D.slopes.support p) c a
  chart_centered :
    D.admissible η l → D.good g →
    ∀ (A₁ A₂ : Observation p Ω (j + 1)),
      D.uniform (joint A₁ A₂) →
      D.centered
        (D.interpolate (D.slopes.support p)
          (D.scaledChart g l A₁ A₂) (6 : ZMod p))
  chart_reduction :
    D.admissible η l → D.good g →
    ∀ (A₁ A₂ : Observation p Ω (j + 1)),
      D.uniform (joint A₁ A₂) →
      D.reduce (D.theta η l)
        (D.interpolate (D.slopes.support p)
          (D.scaledChart g l A₁ A₂) (6 : ZMod p)) =
      signalChart (D.evaluate (j + 1) q)
        (fun E => D.coefficient η l • D.evaluate (j + 1) g E)
        A₁ A₂ (chartPoint p 6)

/-- A lift sequence starts at the ceiling and has one geometric step
at every precision. -/
structure LiftSequence (D : LiftGeometry p Ω F B) (η l : ℝ) where
  G : ℕ → B
  q : ℕ → B
  initial : G 0 = D.ceiling
  good : ∀ j, D.good (G j)
  step : ∀ j, StepData D η l j (G j) (G (j + 1)) (q j)

namespace LiftSequence

variable {D : LiftGeometry p Ω F B} {η l : ℝ}

-- Project 11 · P.M11478 · lines 15–20
theorem below_ceiling (L : LiftSequence D η l) (j : ℕ) :
    D.below (L.G j) D.ceiling := by
  cases j with
  | zero =>
    rw [L.initial]
    exact D.below_refl _
  | succ k =>
    exact (L.step k).next_below

-- Project 11 · P.M68397 · lines 15–21
theorem width_zero_outside {η l μ : ℝ} (hμ : μ ∉ widthInterval η l) :
    widthProfile η l μ = 0 := by
  apply nonpos_iff_eq_zero.mp
  apply le_of_not_gt
  intro hpos
  obtain ⟨hr, hl⟩ := lt_min_iff.mp (Real.toNNReal_pos.mp hpos)
  change μ ∉ Set.Ioo (lowerEndpoint η l) (upperEndpoint η l) at hμ
  exact hμ ⟨by linarith, by linarith⟩

-- Project 11 · P.M52542 · lines 18–23
private theorem width_le_upper {η l : ℝ} (hη : η < 1 / 4) (hl : 0 ≤ l) (μ : ℝ) :
    widthProfile η l μ ≤ (upperEndpoint η l).toNNReal := by
  by_cases hμ : μ ∈ widthInterval η l
  · have hlo : 0 ≤ lowerEndpoint η l :=
      mul_nonneg hl (by linarith)
    have hpos := hlo.trans hμ.1.le
    exact Real.toNNReal_le_toNNReal ((min_le_left _ _).trans (sub_le_self _ hpos))
  · rw [width_zero_outside hμ]
    exact zero_le

-- Project 11 · P.M11478 · lines 29–34
/-- Clipping the scaled tent at height `l` puts it below the scaled indicator
of its open support, including at both endpoints. -/
theorem clipped_width_le_indicator (η l : ℝ) (ρ : ℝ≥0) (μ : ℝ) :
    min l.toNNReal (ρ * widthProfile η l μ) ≤
      l.toNNReal * (widthInterval η l).indicator (fun _ => (1 : ℝ≥0)) μ := by
  classical
  by_cases hμ : μ ∈ widthInterval η l
  · rw [Set.indicator_of_mem hμ, mul_one]
    exact min_le_left _ _
  · rw [width_zero_outside hμ, Set.indicator_of_notMem hμ, mul_zero, mul_zero]
    exact min_le_right _ _

-- Project 11 · P.M11478 · lines 22–34
theorem normalized_output (h : D.admissible η l)
    (L : LiftSequence D η l) (j : ℕ) {ρ : ℝ≥0} (hρ : 1 ≤ ρ) :
    D.regular (D.normalize l.toNNReal (D.scale ρ (L.q j))) ∧
    D.below (D.normalize l.toNNReal (D.scale ρ (L.q j)))
      (D.scale l.toNNReal (L.G (j + 1))) := by
  classical
  obtain ⟨O, hnext, hq⟩ := (L.step j).step_lifts
  have hg := L.good j
  obtain ⟨hη, hη', hl⟩ := D.parameters h
  have hlpos : 0 < l := by linarith
  have hupper : l ≤ upperEndpoint η l := by
    unfold upperEndpoint
    nlinarith
  have hc : l.toNNReal ≤ ρ * (upperEndpoint η l).toNNReal :=
    (Real.toNNReal_le_toNNReal hupper).trans (le_mul_of_one_le_left' hρ)
  -- First scale q and clip its tent. Then compare it with the scaled next lift.
  have hnorm := D.lift_clip h hg (D.lift_scale h hg hq ρ)
    (Real.toNNReal_pos.mpr hlpos).ne' hc
    (fun μ => mul_le_mul_right (width_le_upper hη' hlpos.le μ) ρ)
    (fun μ hμ => by rw [width_zero_outside hμ, mul_zero])
  have ht := D.lift_scale h hg hnext l.toNNReal
  rw [mul_one] at ht
  exact ⟨D.lift_regular hnorm, D.lift_mono h hg hnorm ht le_rfl
    (fun μ _ => clipped_width_le_indicator η l ρ μ)⟩

-- Project 11 · P.M11478 · lines 55–60
/-- The squared-distance estimate for a preliminary lift step. -/
def SplitEstimate (L : LiftSequence D η l) (j : ℕ) (t : ℝ) : Prop :=
  ∀ {Δ : Type} (A₁ A₂ : Observation p Ω (j + 1))
    (Z : Ω → Δ) (c : Fin 3 → F),
    D.uniform (joint A₁ A₂) →
    D.independent (joint A₁ A₂) Z →
    (∀ i, D.measurable Z (c i)) →
    dist
      (D.reducedThree η l
        (fun i => D.samples (L.G j) l A₁ A₂ i ⊞₂ c i))
      ((D.evaluate (j + 1) (L.q j) (affine A₁ A₂ 6) ⊞₂
        D.coefficient η l • D.evaluate (j + 1) (L.G j) A₂) ⊞₂
          D.reducedThree η l c) ^ 2 ≤
      20 * l * t * dist (D.reducedThree η l c) 0

-- Project 11 · P.M11478 · lines 55–136
theorem split (h : D.admissible η l) (L : LiftSequence D η l)
    {j n : ℕ} (hp : 7 ≤ p) (hj : j < n) {t : ℝ}
    (hn : (n : ℝ) * Real.log p ≤ t ^ 2) (ht : 0 ≤ t)
    (hθ : (D.theta η l : ℝ) ≤ 2 * l) :
    L.SplitEstimate j t := by
  classical
  intro Δ A₁ A₂ Z c hE hi hc
  have hs := L.step j
  have hg := L.good j
  have hl := D.length_nonneg h
  have hp₁ : 1 ≤ p := le_trans (by decide : 1 ≤ 7) hp
  have hp₆ : 6 < p := lt_of_lt_of_le (by decide : 6 < 7) hp
  have hg₀ := D.good_regular hg
  have hu := hs.upper_regular h hg
  have hq := hs.output_regular h hg

  -- Project 11 · P.M11478 · lines 66–87
  let x := D.samples (L.G j) l A₁ A₂
  let X := D.scaledChart (L.G j) l A₁ A₂
  let c' := D.slopes.extend p c
  have hX : ∀ i, X (D.slopes.point p i) = x i :=
    D.scaledChart_point hp (L.G j) l A₁ A₂
  have hx₁ :
      D.interpolateThree x =
        D.interpolate (D.slopes.support p) X (6 : ZMod p) :=
    D.interpolateThree_eq hp x X hX
  have hc' : ∀ z ∈ D.slopes.support p, D.measurable Z (c' z) :=
    D.slopes.extend_on_support hp c (D.measurable Z) hc
  have hbox := hs.chart_box h hg A₁ A₂ Z hE hi c' hc' (6 : ZMod p)
  have hsum :
      D.interpolateThree (fun i => x i ⊞₂ c i) =
        D.interpolateThree x ⊞₂ D.interpolateThree c :=
    D.interpolateThree_box hp x c X hX hbox

  -- Project 11 · P.M11478 · lines 88–101
  let u := D.interpolateThree x
  let z := D.interpolateThree c
  have hxmeas : D.measurable (joint A₁ A₂) u :=
    D.interpolateThree_measurable hp (joint A₁ A₂) x
      (D.samples_measurable hg₀ hu l A₁ A₂ hE)
  have hcmeas : D.measurable Z z :=
    D.interpolateThree_measurable hp Z c hc
  have hreduction :
      D.reduce (D.theta η l) u =
        D.evaluate (j + 1) (L.q j) (affine A₁ A₂ 6) ⊞₂
          D.coefficient η l • D.evaluate (j + 1) (L.G j) A₂ := by
    change D.reduce (D.theta η l) (D.interpolateThree x) = _
    rw [hx₁]
    refine (hs.chart_reduction h hg A₁ A₂ hE).trans ?_
    have he := signalChart_apply
      (D.evaluate (j + 1) (L.q j))
      (fun E => D.coefficient η l • D.evaluate (j + 1) (L.G j) E)
      A₁ A₂ hp₆
    simpa only [Nat.cast_ofNat] using he

  -- Project 11 · P.M11478 · lines 102–109
  have hcenter : D.centered u := by
    change D.centered (D.interpolateThree x)
    rw [hx₁]
    exact hs.chart_centered h hg A₁ A₂ hE
  have htarget : D.centered (D.reduce (D.theta η l) u) := by
    rw [hreduction]
    exact D.centered_target hg₀ hq η l A₁ A₂ hE
  have key := D.reduction_estimate hE hi hxmeas hcmeas
    (D.theta η l) hcenter htarget
  rw [hreduction] at key

  -- Project 11 · P.M11478 · lines 110–124
  have hxnorm : ∀ i, dist (x i) 0 ≤ 2 * l * t :=
    D.samples_norm_le hg₀ hu (L.below_ceiling j)
      (hs.upper_below h hg) hp₁ hj hl hn ht A₁ A₂ hE
  have hunorm : dist u 0 ≤ 6 * l * t :=
    D.interpolateThree_norm_le hp x hxnorm

  -- Project 11 · P.M11478 · lines 125–132
  have hH : Real.sqrt (D.entropy (joint A₁ A₂)) ≤ 3 / 2 * t := by
    rw [D.entropy_uniform _ hE]
    exact joint_log_bound hp₁ hj hn ht
  have hθH :
      (D.theta η l : ℝ) * Real.sqrt (D.entropy (joint A₁ A₂)) ≤
        2 * l * (3 / 2 * t) :=
    mul_le_mul hθ hH (Real.sqrt_nonneg _) (by positivity)

  -- Project 11 · P.M11478 · lines 133–136
  change dist
    (D.reduce (D.theta η l)
      (D.interpolateThree (fun i => x i ⊞₂ c i)))
    ((D.evaluate (j + 1) (L.q j) (affine A₁ A₂ 6) ⊞₂
      D.coefficient η l • D.evaluate (j + 1) (L.G j) A₂) ⊞₂
        D.reduce (D.theta η l) z) ^ 2 ≤
    20 * l * t * dist (D.reduce (D.theta η l) z) 0
  rw [hsum]
  refine key.trans (mul_le_mul_of_nonneg_right ?_ dist_nonneg)
  nlinarith [mul_nonneg hl ht]

end LiftSequence

/-- The numerical bounds required at the selected precision. -/
structure PrecisionBounds (D : LiftGeometry p Ω F B)
    (n : ℕ) (η : ℝ) (l : ℝ≥0) (t : ℝ) : Prop where
  prime_lower : 7 ≤ p
  logarithmic : (n : ℝ) * Real.log p ≤ t ^ 2
  radius_nonneg : 0 ≤ t
  theta_le : (D.theta η (l : ℝ) : ℝ) ≤ 2 * (l : ℝ)

-- Project 11 · P.M11478 · lines 139–150
/-- The preliminary-step conclusion combines regularity, the three
ceiling bounds, the split estimate, and normalization of the output. -/
def PreliminaryStep {D : LiftGeometry p Ω F B} {η : ℝ} {l : ℝ≥0}
    (L : LiftSequence D η (l : ℝ)) (j : ℕ) (ρ : ℝ≥0) (t : ℝ) : Prop :=
  ((D.regular (D.upper (L.G j)) ∧
      D.regular (L.G j) ∧ D.regular (L.q j)) ∧
    (D.below (D.upper (L.G j)) D.ceiling ∧
      D.below (L.G j) D.ceiling ∧ D.below (L.q j) D.ceiling) ∧
    L.SplitEstimate j t) ∧
  D.regular (D.normalize l (D.scale ρ (L.q j))) ∧
  D.below (D.normalize l (D.scale ρ (L.q j)))
    (D.scale l (L.G (j + 1)))

end SinglePreStep

open SinglePreStep

-- Project 11 · P.M11478 · lines 139–152
/-- Every admissible lift sequence gives a preliminary step at each
precision below the logarithmic budget. -/
theorem single_pre_step {p : ℕ} [Fact p.Prime] [NeZero p]
    {Ω F B : Type} [MetricSpace F] [MetricCone F] [HadamardSpace F]
    {D : LiftGeometry p Ω F B} {n j : ℕ} {l ρ : ℝ≥0} {t η : ℝ}
    (L : LiftSequence D η (l : ℝ))
    (hN : PrecisionBounds D n η l t)
    (h : D.admissible η (l : ℝ)) (hj : j < n) (hρ : 1 ≤ ρ) :
    PreliminaryStep L j ρ t := by
  have hl : (l : ℝ).toNNReal = l := Real.toNNReal_coe
  have hs := L.step j
  have hg := L.good j
  obtain ⟨hnorm, hbelow⟩ := L.normalized_output h j hρ
  rw [hl] at hnorm hbelow
  refine ⟨⟨⟨hs.upper_regular h hg, D.good_regular hg,
      hs.output_regular h hg⟩,
    ⟨hs.upper_below h hg, L.below_ceiling j, hs.output_below⟩,
    ?_⟩, hnorm, hbelow⟩
  exact L.split h hN.prime_lower hj hN.logarithmic
    hN.radius_nonneg hN.theta_le

end RationalAbcReading.Lifts
