import RationalAbc.Lifts.MetricCone
import Mathlib.Tactic.Abel
import Mathlib.Data.Nat.Prime.Basic
import RationalAbc.Lifts.ConeAlgebra
import Mathlib.Basic.NNReal.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Width shifts and the preliminary lift estimate

Project 11 · P.M29131 · lines 13–140.

The width shift gives a pointwise comparison of lift profiles.
The projection construction then gives a dominating lift.
The preliminary estimate uses three interpolation samples and the
projection threshold associated with the same width and scale.
-/

open Set
open scoped NNReal BigOperators

noncomputable section

namespace RationalAbcReading.Lifts

open MetricCone

namespace ShiftWidthAndPre

-- Project 11 · P.M29131 · lines 13–26

/-- The lower endpoint of the width interval. -/
def lowerEndpoint (η l : ℝ) : ℝ :=
  l * (1 - η / 4)

/-- The upper endpoint of the width interval. -/
def upperEndpoint (η l : ℝ) : ℝ :=
  l * (1 + η / 2)

/-- The open interval associated with a width and a scale. -/
def widthInterval (η l : ℝ) : Set ℝ :=
  Ioo (lowerEndpoint η l) (upperEndpoint η l)

/-- The nonnegative upper scale of a lift. -/
def upperScale (η : ℝ) (l : ℝ≥0) : ℝ≥0 :=
  (upperEndpoint η l).toNNReal

/-- The profile has slope two on the left and slope minus one on the right. -/
def widthProfile (η l μ : ℝ) : ℝ≥0 :=
  (min (upperEndpoint η l - μ) (2 * μ - 2 * lowerEndpoint η l)).toNNReal

/-- The constant profile on the width interval, extended by zero. -/
def intervalProfile (η : ℝ) (l : ℝ≥0) : ℝ → ℝ≥0 :=
  (widthInterval η l).indicator (fun _ => l)

/-- The shifted interval lies inside the original width interval. -/
theorem widthInterval_subset_of_shift {η η' l ρ : ℝ}
    (hl : 0 ≤ l) (hρ : 1 ≤ ρ) (hη : η = η' + 2 / ρ) :
    widthInterval η' l ⊆ widthInterval η l := by
  intro μ hμ
  obtain ⟨h₁, h₂⟩ := hμ
  have hρ₀ : 0 < ρ := by linarith
  have hd : 0 ≤ l / ρ := div_nonneg hl hρ₀.le
  have hu :
      upperEndpoint η l = upperEndpoint η' l + l / ρ := by
    unfold upperEndpoint
    rw [hη]; ring
  have hd' :
      lowerEndpoint η l = lowerEndpoint η' l - l / ρ / 2 := by
    unfold lowerEndpoint
    rw [hη]; ring
  change lowerEndpoint η l < μ ∧ μ < upperEndpoint η l
  rw [hd', hu]
  constructor <;> linarith

/-- The shifted interval has a uniform margin in the width profile. -/
theorem scale_le_mul_widthProfile_of_shift {η η' l ρ μ : ℝ}
    (hl : 0 ≤ l) (hρ : 1 ≤ ρ) (hη : η = η' + 2 / ρ)
    (hμ : μ ∈ widthInterval η' l) :
    l ≤ ρ * (widthProfile η l μ : ℝ) := by
  obtain ⟨h₁, h₂⟩ := hμ
  have hρ₀ : 0 < ρ := by linarith
  have key :
      l / ρ ≤ min (upperEndpoint η l - μ)
        (2 * μ - 2 * lowerEndpoint η l) := by
    change lowerEndpoint η' l < μ at h₁
    change μ < upperEndpoint η' l at h₂
    unfold lowerEndpoint at h₁
    unfold upperEndpoint at h₂
    unfold lowerEndpoint upperEndpoint
    rw [hη]
    have e₁ :
        l * (1 + (η' + 2 / ρ) / 2) =
          l * (1 + η' / 2) + l / ρ := by
      ring
    have e₂ :
        l * (1 - (η' + 2 / ρ) / 4) =
          l * (1 - η' / 4) - l / ρ / 2 := by
      ring
    rw [e₁, e₂]
    exact le_min (by linarith) (by linarith)
  unfold widthProfile
  rw [Real.coe_toNNReal _ ((div_nonneg hl hρ₀.le).trans key)]
  calc
    l = ρ * (l / ρ) := by
      rw [mul_comm]
      exact (div_eq_iff hρ₀.ne').mp (rfl : l / ρ = l / ρ)
    _ ≤ _ := mul_le_mul_of_nonneg_left key hρ₀.le

-- Project 11 · P.M29131 · lines 47–71

/-- The shifted constant profile is dominated at every real argument. -/
theorem intervalProfile_le_of_width_shift {η η' : ℝ} {l ρ : ℝ≥0}
    (hρ : 1 ≤ ρ) (he : η = η' + 2 / (ρ : ℝ)) (μ : ℝ) :
    intervalProfile η' l μ ≤ ρ * widthProfile η l μ := by
  have hρ' : (1 : ℝ) ≤ ρ := by exact_mod_cast hρ
  unfold intervalProfile
  by_cases hμ : μ ∈ widthInterval η' (l : ℝ)
  · rw [Set.indicator_of_mem hμ]
    rw [← NNReal.coe_le_coe, NNReal.coe_mul]
    exact scale_le_mul_widthProfile_of_shift l.2 hρ' he hμ
  · rw [Set.indicator_of_notMem hμ]
    rw [← NNReal.coe_le_coe, NNReal.coe_zero]
    exact (ρ * widthProfile η l μ).2

/-- The upper scale dominates the original scale after dilation. -/
theorem scale_le_mul_upperScale {η : ℝ} {l ρ : ℝ≥0}
    (hη : 0 ≤ η) (hρ : 1 ≤ ρ) :
    l ≤ ρ * upperScale η l := by
  have hl : 0 ≤ (l : ℝ) := l.2
  have ha : (l : ℝ) ≤ upperEndpoint η l := by
    unfold upperEndpoint
    nlinarith
  have hu : 0 ≤ upperEndpoint η l := hl.trans ha
  have hρ' : (1 : ℝ) ≤ ρ := by exact_mod_cast hρ
  rw [← NNReal.coe_le_coe, NNReal.coe_mul]
  unfold upperScale
  rw [Real.coe_toNNReal _ hu]
  nlinarith

-- Project 11 · P.M29131 · lines 28–37

/-- The logarithmic size bound at a lower level follows from the top level. -/
theorem level_log_le_sq {p m n : ℕ} [Fact p.Prime] [NeZero p]
    {t : ℝ} (hm : m ≤ n) (hn : (n : ℝ) * Real.log p ≤ t ^ 2) :
    (m : ℝ) * Real.log p ≤ t ^ 2 := by
  have hp : (1 : ℝ) ≤ p := by
    exact_mod_cast (Fact.out : p.Prime).one_lt.le
  exact (mul_le_mul_of_nonneg_right
    (by exact_mod_cast hm : (m : ℝ) ≤ n)
    (Real.log_nonneg hp)).trans hn

/-- The square root of the logarithmic cardinality is at most `t`. -/
theorem sqrt_log_card_le {p m n : ℕ} [Fact p.Prime] [NeZero p]
    {t : ℝ} (hm : m ≤ n) (ht : 0 ≤ t)
    (hn : (n : ℝ) * Real.log p ≤ t ^ 2) :
    √(Real.log (Fintype.card (ZMod (p ^ m)) : ℝ)) ≤ t := by
  rw [ZMod.card, Nat.cast_pow, Real.log_pow]
  exact (Real.sqrt_le_sqrt
    (level_log_le_sq (p := p) hm hn)).trans_eq (Real.sqrt_sq ht)

/-- The product of two level modules has the required height bound. -/
theorem sqrt_log_card_prod_le {p m n : ℕ} [Fact p.Prime] [NeZero p]
    {t : ℝ} (hm : m ≤ n) (ht : 0 ≤ t)
    (hn : (n : ℝ) * Real.log p ≤ t ^ 2) :
    √(Real.log
      (Fintype.card (ZMod (p ^ m) × ZMod (p ^ m)) : ℝ)) ≤
        3 / 2 * t := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hlevel := level_log_le_sq (p := p) hm hn
  rw [Fintype.card_prod, ZMod.card, Nat.cast_mul, Nat.cast_pow,
    Real.log_mul (by positivity) (by positivity), Real.log_pow]
  refine (Real.sqrt_le_sqrt ?_).trans_eq
    (Real.sqrt_sq (by positivity : 0 ≤ 3 / 2 * t))
  nlinarith [sq_nonneg t]

section LiftGeometry

variable {p : ℕ} [Fact p.Prime] [NeZero p]
variable {E X : Type*} [MetricSpace X] [MetricCone X] [HadamardSpace X]

/-- A pair of independent admissible arguments at a fixed level. -/
structure Frame (valid : ℕ → E → Prop) (independent : E → E → Prop)
    (m : ℕ) (a b : E) : Prop where
  left : valid m a
  right : valid m b
  disjoint : independent a b

/-- The operations of the lift and projection construction.

The threshold is a fixed function of the width and scale. The same
parameters determine the upper scale and the width profile.
-/
structure Geometry (p : ℕ) [NeZero p] (E X : Type*)
    [MetricSpace X] [MetricCone X] [HadamardSpace X] where
  valid : ℕ → E → Prop
  independent : E → E → Prop
  span : E → Set E
  height : Set E → ℝ
  combine : E → E → OnePoint (ZMod p) → E
  move : E × E → E × E → Prop
  normalize : E × E → E × E
  support : X → Set E
  regular : X → Prop
  up : ℕ → (E → X) → E → X
  lift : ℕ → (E → X) → ℝ≥0 → (ℝ → ℝ≥0) → (E → X) → Prop
  below : X → X → Prop
  threshold : ℝ → ℝ≥0 → ℝ≥0
  project : ℝ≥0 → X → X
  nodes : Fin 3 → ℤ
  interpolate : (Fin 3 → X) → ℤ → X
  loss : X → X → X → ℝ
  admissibleWidth : ℝ → Prop
  admissiblePrime : Prop

namespace Geometry

variable (M : Geometry p E X)

/-- The finite projective point associated with an integer. -/
def point (p : ℕ) (z : ℤ) : OnePoint (ZMod p) :=
  ((z : ZMod p) : OnePoint (ZMod p))

/-- The three projective interpolation nodes. -/
def node (i : Fin 3) : OnePoint (ZMod p) :=
  point p (M.nodes i)

/-- The span of both arguments. -/
def pairSpan (a b : E) : Set E :=
  M.span a ∪ M.span b

/-- The pair obtained by evaluating an integer label. -/
def argument (a b : E) (z : ℤ) : E :=
  M.combine a b (point p z)

/-- Pointwise dilation of a cone-valued family. -/
def dilate (s : ℝ≥0) (F : E → X) : E → X :=
  fun e => s • F e

/-- A family is regular and supported on each admissible argument. -/
def RegularFamily (m : ℕ) (F : E → X) : Prop :=
  ∀ e, M.valid m e → M.regular (F e) ∧ M.support (F e) ⊆ M.span e

/-- The cardinality bound at scale `s`. -/
def Bounded (m : ℕ) (s : ℝ≥0) (F : E → X) : Prop :=
  ∀ e, M.valid m e →
    dist (F e) 0 ≤
      (s : ℝ) * √(Real.log (Fintype.card (ZMod (p ^ m)) : ℝ))

/-- A good family has unit scale. -/
def Good (m : ℕ) (F : E → X) : Prop :=
  M.RegularFamily m F ∧ M.Bounded m 1 F

/-- Domination is tested on all admissible arguments. -/
def Dominated (m : ℕ) (F G : E → X) : Prop :=
  ∀ e, M.valid m e → M.below (F e) (G e)

/-- A shift preserves the box value of the two families. -/
def ShiftEquivariant (F B : E → X) : Prop :=
  ∀ u u' : E × E, Relation.ReflTransGen M.move u u' →
    F u.1 ⊞₂ B u.2 = F u'.1 ⊞₂ B u'.2

/-- The projective label uses the normalized representative of a pair. -/
def label (F B : E → X) (a b : E) (z : OnePoint (ZMod p)) : X :=
  let u := M.normalize (M.combine a b z, b)
  F u.1 ⊞₂ B u.2

/-- Restrict a projective function to the three interpolation nodes. -/
def samples (f : OnePoint (ZMod p) → X) : Fin 3 → X :=
  fun i => f (M.node i)

/-- Interpolation of projective data depends only on its three samples. -/
def evaluate (f : OnePoint (ZMod p) → X) (z : ℤ) : X :=
  M.interpolate (M.samples f) z

/-- Extend the three perturbations by zero away from the nodes. -/
def extendSamples (c : Fin 3 → X) : OnePoint (ZMod p) → X :=
  Function.extend M.node c (fun _ => 0)

/-- The box values on the three integer labels. -/
def boxSamples (F B : E → X) (a b : E) : Fin 3 → X :=
  fun i => F (M.argument a b (M.nodes i)) ⊞₂ B b

/-- A sample family is supported on `S`. -/
def Supported (S : Set E) (c : Fin 3 → X) : Prop :=
  ∀ i, M.support (c i) ⊆ S

/-- The preliminary estimate for a lift and a projected family. -/
def Pre (m : ℕ) (η : ℝ) (l : ℝ≥0) (t : ℝ)
    (F B q : E → X) : Prop :=
  (M.RegularFamily m F ∧ M.RegularFamily m B ∧ M.RegularFamily m q) ∧
  (M.Bounded m 1 F ∧ M.Bounded m 1 B ∧
    M.Bounded m (upperScale η l) q) ∧
  ∀ (a b : E) (Z : Set E) (c : Fin 3 → X),
    Frame M.valid M.independent m a b →
    Disjoint (M.pairSpan a b) Z →
    M.Supported Z c →
    M.loss
      (M.interpolate
        (fun i =>
          M.boxSamples (dilate l F) (dilate l B) a b i ⊞₂ c i) 6)
      (q (M.argument a b 6) ⊞₂ upperScale η l • B b)
      (M.interpolate c 6) ≤
        9 * (l : ℝ) * t * dist (M.interpolate c 6) 0

end Geometry

open Geometry

/-- General laws of the lift geometry.

The interpolation laws apply at every integer and to arbitrary
independent supports. The projection law uses the threshold function
of the geometry throughout.
-/
structure Laws (M : Geometry p E X) : Prop where
  prime_nodes :
    M.admissiblePrime → Function.Injective M.node
  width_nonneg :
    ∀ {η : ℝ}, M.admissibleWidth η → 0 ≤ η
  normalize_reachable :
    ∀ u, Relation.ReflTransGen M.move u (M.normalize u)
  combine_valid :
    ∀ {m : ℕ} {a b : E},
      Frame M.valid M.independent m a b →
      ∀ z : ℤ, M.valid m (M.argument a b z)
  combine_independent :
    ∀ {m : ℕ} {a b : E},
      Frame M.valid M.independent m a b →
      ∀ z : ℤ, M.independent (M.argument a b z) b
  combine_span :
    ∀ (a b : E) (z : ℤ),
      M.span (M.argument a b z) ⊆ M.pairSpan a b
  height_pair :
    ∀ {m : ℕ} {a b : E},
      Frame M.valid M.independent m a b →
      M.height (M.pairSpan a b) =
        Real.log (Fintype.card (ZMod (p ^ m) × ZMod (p ^ m)) : ℝ)
  up_good :
    ∀ {m n : ℕ} {B : E → X},
      M.Good m B → m ≤ n → M.Good n (M.up n B)
  lift_regular :
    ∀ {m : ℕ} {B F : E → X} {s : ℝ≥0} {f : ℝ → ℝ≥0},
      M.Good m B → M.lift m B s f F → M.RegularFamily m F
  lift_bounded :
    ∀ {m : ℕ} {B F : E → X} {s : ℝ≥0} {f : ℝ → ℝ≥0},
      M.Good m B → M.lift m B s f F → M.Bounded m s F
  lift_smul :
    ∀ {m : ℕ} {B F : E → X} {s : ℝ≥0} {f : ℝ → ℝ≥0},
      M.Good m B → M.lift m B s f F → ∀ r : ℝ≥0,
      M.lift m B (r * s) (fun μ => r * f μ) (dilate r F)
  lift_mono :
    ∀ {m : ℕ} {B F G : E → X} {s r : ℝ≥0} {f g : ℝ → ℝ≥0},
      M.Good m B → M.lift m B s f F → M.lift m B r g G →
      s ≤ r → (∀ μ, f μ ≤ g μ) → M.Dominated m F G
  lift_move :
    ∀ {m : ℕ} {B F : E → X} {s : ℝ≥0} {f : ℝ → ℝ≥0},
      M.Good m B → M.lift m B s f F →
      ∀ u u' : E × E, M.move u u' →
        F u.1 ⊞₂ s • B u.2 = F u'.1 ⊞₂ s • B u'.2
  regular_smul :
    ∀ {x : X}, M.regular x → ∀ s : ℝ≥0, M.regular (s • x)
  support_smul :
    ∀ (s : ℝ≥0) (x : X), M.support (s • x) ⊆ M.support x
  regular_box :
    ∀ {a b : E} {x y : X},
      M.independent a b →
      M.regular x → M.support x ⊆ M.span a →
      M.regular y → M.support y ⊆ M.span b →
      M.regular (x ⊞₂ y)
  support_box :
    ∀ x y : X, M.support (x ⊞₂ y) ⊆ M.support x ∪ M.support y
  dist_box_le :
    ∀ x y : X, dist (x ⊞₂ y) 0 ≤ dist x 0 + dist y 0
  dist_smul :
    ∀ (s : ℝ≥0) (x : X), dist (s • x) 0 = (s : ℝ) * dist x 0
  interpolate_regular :
    ∀ {c : Fin 3 → X}, (∀ i, M.regular (c i)) →
      ∀ z : ℤ, M.regular (M.interpolate c z)
  interpolate_support :
    ∀ (c : Fin 3 → X) (z : ℤ),
      M.support (M.interpolate c z) ⊆ ⋃ i, M.support (c i)
  interpolate_box :
    ∀ {S Z : Set E} {f g : Fin 3 → X},
      Disjoint S Z → M.Supported S f → M.Supported Z g →
      ∀ z : ℤ,
        M.interpolate (fun i => f i ⊞₂ g i) z =
          M.interpolate f z ⊞₂ M.interpolate g z
  interpolate_dist_le :
    M.admissiblePrime →
      ∀ (c : Fin 3 → X) (z : ℤ),
        dist (M.interpolate c z) 0 ≤ ∑ i, dist (c i) 0
  project_lift :
    ∀ {m : ℕ} {B F : E → X} {η : ℝ} {l : ℝ≥0} {S : Set ℝ},
      M.admissiblePrime → M.Good m B → M.admissibleWidth η →
      IsOpen S →
      M.lift m B l (S.indicator (fun _ => l)) F →
      ∃ q : E → X,
        M.lift m B (upperScale η l) (widthProfile η l) q ∧
        ∀ a b : E, Frame M.valid M.independent m a b →
          M.project (M.threshold η l)
            (M.evaluate (M.label F (dilate l B) a b) 6) =
          M.label q (dilate (upperScale η l) B) a b
            ((6 : ZMod p) : OnePoint (ZMod p))
  projection_estimate :
    ∀ {m : ℕ} {a b : E} {Z : Set E} {U C : X}
      (η : ℝ) (l : ℝ≥0),
      Frame M.valid M.independent m a b →
      Disjoint (M.pairSpan a b) Z →
      M.support U ⊆ M.pairSpan a b → M.support C ⊆ Z →
      M.regular U → M.regular (M.project (M.threshold η l) U) →
      M.loss (U ⊞₂ C) (M.project (M.threshold η l) U) C ≤
        (dist U 0 +
          (M.threshold η l : ℝ) * √(M.height (M.pairSpan a b))) *
          dist C 0

/-- The numerical hypotheses used by the preliminary estimate. -/
structure NumericalBounds (M : Geometry p E X)
    (n : ℕ) (η : ℝ) (l : ℝ≥0) (t : ℝ) : Prop where
  prime : M.admissiblePrime
  log_bound : (n : ℝ) * Real.log p ≤ t ^ 2
  nonneg : 0 ≤ t
  threshold_le : M.threshold η l ≤ 2 * l

/-- Consecutive members of the lift family have the indicated unit lift. -/
structure LiftFamily (M : Geometry p E X) (η' : ℝ) (l : ℝ≥0) where
  family : ℕ → E → X
  good : ∀ j, M.Good j (family j)
  step : ∀ j,
    M.lift (j + 1) (M.up (j + 1) (family j)) 1
      ((widthInterval η' l).indicator (fun _ => (1 : ℝ≥0)))
      (family (j + 1))

variable {M : Geometry p E X}

-- Project 11 · P.M29131 · lines 30–37, 119–125

/-- A unit-bounded family satisfies the common top-level bound. -/
theorem dist_le_of_bounded {m n : ℕ} {F : E → X} {e : E} {t : ℝ}
    (hF : M.Bounded m 1 F) (he : M.valid m e)
    (hm : m ≤ n) (ht : 0 ≤ t)
    (hn : (n : ℝ) * Real.log p ≤ t ^ 2) :
    dist (F e) 0 ≤ t := by
  have h := hF e he
  simp only [NNReal.coe_one, one_mul] at h
  exact h.trans (sqrt_log_card_le (p := p) hm ht hn)

-- Project 11 · P.M29131 · lines 47–57

/-- Scaling a unit interval lift gives the constant interval profile. -/
theorem dilate_interval_lift (laws : Laws M)
    {m : ℕ} {B F : E → X} {η' : ℝ} {l : ℝ≥0}
    (hB : M.Good m B)
    (hF : M.lift m B 1
      ((widthInterval η' l).indicator (fun _ => (1 : ℝ≥0))) F) :
    M.lift m B l (intervalProfile η' l) (dilate l F) := by
  have h := laws.lift_smul hB hF l
  rw [mul_one] at h
  have he :
      (fun μ =>
        l * (widthInterval η' l).indicator (fun _ => (1 : ℝ≥0)) μ) =
        intervalProfile η' l := by
    funext μ
    unfold intervalProfile
    by_cases hμ : μ ∈ widthInterval η' (l : ℝ)
    · simp [Set.indicator_of_mem hμ, dite_eq_left, ite_eq_left]
    · simp [Set.indicator_of_notMem hμ, dite_eq_left, ite_eq_left]
  rw [he] at h
  exact h

-- Project 11 · P.M29131 · lines 58–71

/-- Profile monotonicity gives domination by the dilated projected lift. -/
theorem projection_domination (laws : Laws M)
    {m : ℕ} {B F q : E → X} {η η' : ℝ} {l ρ : ℝ≥0}
    (hB : M.Good m B) (hη : M.admissibleWidth η)
    (hρ : 1 ≤ ρ) (he : η = η' + 2 / (ρ : ℝ))
    (hF : M.lift m B l (intervalProfile η' l) F)
    (hq : M.lift m B (upperScale η l) (widthProfile η l) q) :
    M.Dominated m F (dilate ρ q) := by
  refine laws.lift_mono hB hF (laws.lift_smul hB hq ρ) ?_ ?_
  · exact scale_le_mul_upperScale (laws.width_nonneg hη) hρ
  · intro μ
    exact intervalProfile_le_of_width_shift hρ he μ

-- Project 11 · P.M29131 · lines 72–84

/-- Regularity and support are preserved under radial dilation. -/
theorem regularFamily_dilate (laws : Laws M)
    {m : ℕ} {F : E → X} (hF : M.RegularFamily m F) (s : ℝ≥0) :
    M.RegularFamily m (dilate s F) := by
  intro e he
  obtain ⟨hr, hs⟩ := hF e he
  exact ⟨laws.regular_smul hr s, (laws.support_smul s (F e)).trans hs⟩

/-- Invariance under elementary moves extends to every finite shift. -/
theorem shiftEquivariant_of_lift (laws : Laws M)
    {m : ℕ} {B F : E → X} {s : ℝ≥0} {f : ℝ → ℝ≥0}
    (hB : M.Good m B) (hF : M.lift m B s f F) :
    M.ShiftEquivariant F (dilate s B) := by
  intro u u' h
  induction h with
  | refl => rfl
  | tail _ hmove ih =>
    exact ih.trans (laws.lift_move hB hF _ _ hmove)

/-- Shift invariance removes the normalized representative from a label. -/
theorem label_eq_box (laws : Laws M) {F B : E → X}
    (hshift : M.ShiftEquivariant F B) (a b : E) (z : ℤ) :
    M.label F B a b (point p z) =
      F (M.argument a b z) ⊞₂ B b := by
  exact (hshift (M.argument a b z, b)
    (M.normalize (M.argument a b z, b))
    (laws.normalize_reachable _)).symm

/-- The three projective labels agree with the corresponding box samples. -/
theorem samples_label_eq (laws : Laws M) {F B : E → X}
    (hshift : M.ShiftEquivariant F B) (a b : E) :
    M.samples (M.label F B a b) = M.boxSamples F B a b := by
  funext i
  exact label_eq_box laws hshift a b (M.nodes i)

-- Project 11 · P.M29131 · lines 85–95

/-- The integer label six is the finite point six. -/
theorem point_six :
    point p 6 = ((6 : ZMod p) : OnePoint (ZMod p)) := by
  simp [point]

/-- Extension by zero recovers each perturbation at its own node. -/
theorem extendSamples_apply (laws : Laws M) (hp : M.admissiblePrime)
    (c : Fin 3 → X) (i : Fin 3) :
    M.extendSamples c (M.node i) = c i := by
  exact (laws.prime_nodes hp).extend_apply c (fun _ => 0) i

/-- Restriction is a left inverse of extension by zero. -/
theorem samples_extendSamples (laws : Laws M) (hp : M.admissiblePrime)
    (c : Fin 3 → X) :
    M.samples (M.extendSamples c) = c := by
  funext i
  exact extendSamples_apply laws hp c i

/-- The extended perturbation has the required support on the node range. -/
theorem extendSamples_support_on_range (laws : Laws M)
    (hp : M.admissiblePrime) {Z : Set E} {c : Fin 3 → X}
    (hc : M.Supported Z c) :
    ∀ z ∈ Set.range M.node, M.support (M.extendSamples c z) ⊆ Z := by
  rintro _ ⟨i, rfl⟩
  rw [extendSamples_apply laws hp]
  exact hc i

/-- Interpolation separates two projective families with disjoint supports. -/
theorem evaluate_box_of_disjoint (laws : Laws M)
    {S Z : Set E} {f g : OnePoint (ZMod p) → X}
    (hi : Disjoint S Z)
    (hf : M.Supported S (M.samples f))
    (hg : ∀ z ∈ Set.range M.node, M.support (g z) ⊆ Z)
    (z : ℤ) :
    M.evaluate (fun u => f u ⊞₂ g u) z =
      M.evaluate f z ⊞₂ M.evaluate g z := by
  have hg' : M.Supported Z (M.samples g) := by
    intro i
    exact hg (M.node i) ⟨i, rfl⟩
  exact laws.interpolate_box hi hf hg' z

-- Project 11 · P.M29131 · lines 104–114

/-- An admissible pair remains admissible after a finite label change. -/
theorem argument_frame (laws : Laws M)
    {m : ℕ} {a b : E} (hA : Frame M.valid M.independent m a b)
    (z : ℤ) :
    Frame M.valid M.independent m (M.argument a b z) b := by
  exact ⟨laws.combine_valid hA z, hA.right, laws.combine_independent hA z⟩

/-- Regular families give regular box values on independent arguments. -/
theorem regular_argument_box (laws : Laws M)
    {m : ℕ} {F B : E → X} {a b : E}
    (hF : M.RegularFamily m F) (hB : M.RegularFamily m B)
    (hA : Frame M.valid M.independent m a b) (z : ℤ) :
    M.regular (F (M.argument a b z) ⊞₂ B b) := by
  have hpair := argument_frame laws hA z
  obtain ⟨hr, hs⟩ := hF _ hpair.left
  obtain ⟨hr', hs'⟩ := hB _ hpair.right
  exact laws.regular_box hpair.disjoint hr hs hr' hs'

/-- Both box terms are supported on the span of the original pair. -/
theorem boxSamples_supported (laws : Laws M)
    {m : ℕ} {F B : E → X} {a b : E}
    (hF : M.RegularFamily m F) (hB : M.RegularFamily m B)
    (hA : Frame M.valid M.independent m a b) :
    M.Supported (M.pairSpan a b) (M.boxSamples F B a b) := by
  intro i
  have hleft :
      M.support (F (M.argument a b (M.nodes i))) ⊆ M.pairSpan a b :=
    (hF _ (laws.combine_valid hA _)).2.trans
      (laws.combine_span a b (M.nodes i))
  have hright : M.support (B b) ⊆ M.pairSpan a b :=
    (hB _ hA.right).2.trans (by
      intro e he
      exact Or.inr he)
  exact (laws.support_box _ _).trans (Set.union_subset hleft hright)

/-- Interpolation preserves a common support bound. -/
theorem support_interpolate (laws : Laws M)
    {S : Set E} {c : Fin 3 → X} (hc : M.Supported S c) (z : ℤ) :
    M.support (M.interpolate c z) ⊆ S := by
  refine (laws.interpolate_support c z).trans ?_
  exact Set.iUnion_subset hc

/-- The interpolated box is regular at every integer label. -/
theorem regular_interpolate_box (laws : Laws M)
    {m : ℕ} {F B : E → X} {a b : E}
    (hF : M.RegularFamily m F) (hB : M.RegularFamily m B)
    (hA : Frame M.valid M.independent m a b) (z : ℤ) :
    M.regular (M.interpolate (M.boxSamples F B a b) z) := by
  refine laws.interpolate_regular ?_ z
  intro i
  exact regular_argument_box laws hF hB hA (M.nodes i)

-- Project 11 · P.M29131 · lines 82–97

/-- Extend the perturbation to all slopes, then apply the disjoint-support
interpolation rule to the two sample families. -/
theorem interpolate_boxSamples_add (laws : Laws M)
    (hp : M.admissiblePrime)
    {m : ℕ} {F B : E → X} {a b : E} {Z : Set E} {c : Fin 3 → X}
    (hshift : M.ShiftEquivariant F B)
    (hF : M.RegularFamily m F) (hB : M.RegularFamily m B)
    (hA : Frame M.valid M.independent m a b)
    (hi : Disjoint (M.pairSpan a b) Z) (hc : M.Supported Z c)
    (z : ℤ) :
    M.interpolate (fun i => M.boxSamples F B a b i ⊞₂ c i) z =
      M.interpolate (M.boxSamples F B a b) z ⊞₂ M.interpolate c z := by
  have hlabel := samples_label_eq laws hshift a b
  have hext := samples_extendSamples laws hp c
  have hs : M.Supported (M.pairSpan a b)
      (M.samples (M.label F B a b)) := by
    rw [hlabel]
    exact boxSamples_supported laws hF hB hA
  have h := evaluate_box_of_disjoint laws hi hs
    (extendSamples_support_on_range laws hp hc) z
  have hsum :
      M.samples (fun u => M.label F B a b u ⊞₂ M.extendSamples c u) =
        (fun i => M.boxSamples F B a b i ⊞₂ c i) := by
    funext i
    exact congrArg₂ (fun x y : X => x ⊞₂ y)
      (congrFun hlabel i) (congrFun hext i)
  unfold Geometry.evaluate at h
  rw [hsum, hlabel, hext] at h
  exact h

-- Project 11 · P.M29131 · lines 98–110

/-- The projection identity at six uses the threshold of the chosen profile. -/
theorem project_interpolate_boxSamples (laws : Laws M)
    {F B q : E → X} {η : ℝ} {l : ℝ≥0} {a b : E}
    (hshift : M.ShiftEquivariant F (dilate l B))
    (hqshift : M.ShiftEquivariant q (dilate (upperScale η l) B))
    (hproject :
      M.project (M.threshold η l)
        (M.evaluate (M.label F (dilate l B) a b) 6) =
      M.label q (dilate (upperScale η l) B) a b
        ((6 : ZMod p) : OnePoint (ZMod p))) :
    M.project (M.threshold η l)
      (M.interpolate (M.boxSamples F (dilate l B) a b) 6) =
        q (M.argument a b 6) ⊞₂ upperScale η l • B b := by
  unfold Geometry.evaluate at hproject
  rw [samples_label_eq laws hshift a b, ← point_six (p := p),
    label_eq_box laws hqshift a b 6] at hproject
  exact hproject

-- Project 11 · P.M29131 · lines 119–125

/-- Each of the three scaled box samples has norm at most `2 * l * t`. -/
theorem dist_boxSamples_le (laws : Laws M)
    {m n : ℕ} {F B : E → X} {a b : E} {l : ℝ≥0} {t : ℝ}
    (hF : M.Bounded m 1 F) (hB : M.Bounded m 1 B)
    (hA : Frame M.valid M.independent m a b)
    (hm : m ≤ n) (ht : 0 ≤ t)
    (hn : (n : ℝ) * Real.log p ≤ t ^ 2) (i : Fin 3) :
    dist (M.boxSamples (dilate l F) (dilate l B) a b i) 0 ≤
      2 * (l : ℝ) * t := by
  have ha := dist_le_of_bounded hF
    (laws.combine_valid hA (M.nodes i)) hm ht hn
  have hb := dist_le_of_bounded hB hA.right hm ht hn
  change dist ((l • F (M.argument a b (M.nodes i))) ⊞₂ (l • B b)) 0 ≤ _
  refine (laws.dist_box_le _ _).trans ?_
  rw [laws.dist_smul, laws.dist_smul]
  calc (l : ℝ) * dist (F (M.argument a b (M.nodes i))) 0 + (l : ℝ) * dist (B b) 0
      ≤ (l : ℝ) * t + (l : ℝ) * t :=
        add_le_add (mul_le_mul_of_nonneg_left ha l.2) (mul_le_mul_of_nonneg_left hb l.2)
    _ = 2 * (l : ℝ) * t := by ring

-- Project 11 · P.M29131 · lines 126–130

/-- Summing the three sample bounds gives the interpolation bound. -/
theorem dist_interpolate_boxSamples_le (laws : Laws M)
    (hp : M.admissiblePrime)
    {m n : ℕ} {F B : E → X} {a b : E} {l : ℝ≥0} {t : ℝ}
    (hF : M.Bounded m 1 F) (hB : M.Bounded m 1 B)
    (hA : Frame M.valid M.independent m a b)
    (hm : m ≤ n) (ht : 0 ≤ t)
    (hn : (n : ℝ) * Real.log p ≤ t ^ 2) :
    dist (M.interpolate (M.boxSamples (dilate l F) (dilate l B) a b) 6) 0 ≤
      6 * (l : ℝ) * t := by
  refine (laws.interpolate_dist_le hp _ 6).trans ?_
  calc
    (∑ i : Fin 3,
        dist (M.boxSamples (dilate l F) (dilate l B) a b i) 0) ≤
        ∑ _i : Fin 3, 2 * (l : ℝ) * t := by
      exact Finset.sum_le_sum fun i _ =>
        dist_boxSamples_le laws hF hB hA hm ht hn i
    _ = 6 * (l : ℝ) * t := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      push_cast
      ring

-- Project 11 · P.M29131 · lines 131–140

/-- The height contribution costs at most `3 * l * t`. -/
theorem threshold_mul_sqrt_height_le (laws : Laws M)
    {m n : ℕ} {η : ℝ} {l : ℝ≥0} {t : ℝ} {a b : E}
    (hN : NumericalBounds M n η l t)
    (hA : Frame M.valid M.independent m a b) (hm : m ≤ n) :
    (M.threshold η l : ℝ) * √(M.height (M.pairSpan a b)) ≤
      3 * (l : ℝ) * t := by
  have hH : √(M.height (M.pairSpan a b)) ≤ 3 / 2 * t := by
    rw [laws.height_pair hA]
    exact sqrt_log_card_prod_le (p := p) hm hN.nonneg hN.log_bound
  have hθ : (M.threshold η l : ℝ) ≤ 2 * (l : ℝ) := by
    exact_mod_cast hN.threshold_le
  have hmul := mul_le_mul hθ hH (Real.sqrt_nonneg _)
    (by positivity : 0 ≤ 2 * (l : ℝ))
  nlinarith

-- Project 11 · P.M29131 · lines 75–140

/-- The projection estimate for one admissible pair and one perturbation. -/
theorem pre_estimate_of_projection (laws : Laws M)
    {m n : ℕ} {η η' : ℝ} {l : ℝ≥0} {t : ℝ}
    {F B q : E → X} {a b : E} {Z : Set E} {c : Fin 3 → X}
    (hN : NumericalBounds M n η l t) (hm : m ≤ n)
    (hF : M.Good m F) (hB : M.Good m B)
    (hx : M.lift m B l (intervalProfile η' l) (dilate l F))
    (hq : M.lift m B (upperScale η l) (widthProfile η l) q)
    (hA : Frame M.valid M.independent m a b)
    (hi : Disjoint (M.pairSpan a b) Z) (hc : M.Supported Z c)
    (hproject :
      M.project (M.threshold η l)
        (M.evaluate (M.label (dilate l F) (dilate l B) a b) 6) =
      M.label q (dilate (upperScale η l) B) a b
        ((6 : ZMod p) : OnePoint (ZMod p))) :
    M.loss
      (M.interpolate
        (fun i =>
          M.boxSamples (dilate l F) (dilate l B) a b i ⊞₂ c i) 6)
      (q (M.argument a b 6) ⊞₂ upperScale η l • B b)
      (M.interpolate c 6) ≤
        9 * (l : ℝ) * t * dist (M.interpolate c 6) 0 := by
  have hshift := shiftEquivariant_of_lift laws hB hx
  have hqshift := shiftEquivariant_of_lift laws hB hq
  have hxreg := laws.lift_regular hB hx
  have hqreg := laws.lift_regular hB hq
  have hlreg := regularFamily_dilate laws hB.1 l
  have hyreg := regularFamily_dilate laws hB.1 (upperScale η l)
  have hadd := interpolate_boxSamples_add laws hN.prime
    hshift hxreg hlreg hA hi hc 6
  have hproj := project_interpolate_boxSamples laws hshift hqshift hproject
  set U := M.interpolate
    (M.boxSamples (dilate l F) (dilate l B) a b) 6 with hU
  have hUreg : M.regular U := by
    rw [hU]
    exact regular_interpolate_box laws hxreg hlreg hA 6
  have hPreg : M.regular (M.project (M.threshold η l) U) := by
    rw [hproj]
    exact regular_argument_box laws hqreg hyreg hA 6
  have hUsupport : M.support U ⊆ M.pairSpan a b := by
    rw [hU]
    exact support_interpolate laws
      (boxSamples_supported laws hxreg hlreg hA) 6
  have hCsupport : M.support (M.interpolate c 6) ⊆ Z :=
    support_interpolate laws hc 6
  have hbox := laws.projection_estimate η l hA hi
    hUsupport hCsupport hUreg hPreg
  have hdist : dist U 0 ≤ 6 * (l : ℝ) * t := by
    rw [hU]
    exact dist_interpolate_boxSamples_le laws hN.prime
      hF.2 hB.2 hA hm hN.nonneg hN.log_bound
  have hheight := threshold_mul_sqrt_height_le laws hN hA hm
  rw [hadd, ← hproj]
  refine hbox.trans (mul_le_mul_of_nonneg_right ?_ dist_nonneg)
  nlinarith

-- Project 11 · P.M29131 · lines 42–140

/-- A width shift produces a preliminary lift and pointwise domination.

The projection, its regularity estimate, and its numerical bound all
use `M.threshold η l`. The projected lift has scale `upperScale η l`
and profile `widthProfile η l`.
-/
theorem exists_pre_of_width_shift (laws : Laws M)
    {n j : ℕ} {η η' : ℝ} {l ρ : ℝ≥0} {t : ℝ}
    (L : LiftFamily M η' l)
    (hN : NumericalBounds M n η l t)
    (hη : M.admissibleWidth η)
    (hρ : 1 ≤ ρ) (he : η = η' + 2 / (ρ : ℝ))
    (hj : j + 1 ≤ n) :
    ∃ q : E → X,
      M.Pre (j + 1) η l t
        (L.family (j + 1)) (M.up (j + 1) (L.family j)) q ∧
      M.Dominated (j + 1)
        (dilate l (L.family (j + 1))) (dilate ρ q) := by
  have hF := L.good (j + 1)
  have hB := laws.up_good (L.good j) j.le_succ
  have hx := dilate_interval_lift laws hB (L.step j)
  have hopen : IsOpen (widthInterval η' (l : ℝ)) := isOpen_Ioo
  obtain ⟨q, hq, hproject⟩ :=
    laws.project_lift hN.prime hB hη hopen hx
  have hmono := projection_domination laws hB hη hρ he hx hq
  refine ⟨q, ?_, hmono⟩
  refine ⟨⟨hF.1, hB.1, laws.lift_regular hB hq⟩,
    ⟨hF.2, hB.2, laws.lift_bounded hB hq⟩, ?_⟩
  intro a b Z c hA hi hc
  exact pre_estimate_of_projection laws hN hj hF hB hx hq
    hA hi hc (hproject a b hA)

end LiftGeometry

end ShiftWidthAndPre

end RationalAbcReading.Lifts
