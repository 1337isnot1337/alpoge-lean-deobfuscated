import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-!
# Numerical error bounds for the lift family

Reading edition of Alpöge–Anonymous–Claude, MIT Project 11.

* `P.M75567`, lines 7–236. Numerical error estimates and their assembly.
* `P.M97899`, lines 10–43. Lower scale and weighted sum margin.
* `P.M97899`, lines 45–105. Numerical part of the normalization argument.

This file constructs the logarithmic width directly from lower sums for the
integral of the reciprocal function, giving elementary proofs of both
endpoint estimates without invoking the real logarithm API. The main
estimate states its numerical hypotheses explicitly, and the normalization
theorem isolates the real inequalities from the geometric construction.
-/

noncomputable section

namespace RationalAbcReading.Lifts.NumericalErrorFull

/-! ## Arithmetic scales -/

/-- Lower endpoint of the arithmetic interval. -/
def lowerWidth (η l : ℝ) : ℝ :=
  l * (1 - η / 4)

/-- Upper endpoint of the arithmetic interval. -/
def upperWidth (η l : ℝ) : ℝ :=
  l * (1 + η / 2)

/-- The arithmetic penalty in the sum defect. -/
def intervalPenalty (η l : ℝ) : ℝ :=
  lowerWidth η l * (upperWidth η l - lowerWidth η l)

/-- Number of half-weight samples.

MIT Project 11, `P.M54950`, line 21. -/
def numericalSampleCount (t : ℝ) : ℕ :=
  ⌈t ^ 7⌉₊

/-- Decay factor for one lift step.

MIT Project 11, `P.M54950`, line 27. -/
def numericalStepDecay (t : ℝ) : ℝ :=
  t⁻¹ ^ 5 / Real.sqrt t

/-! ## Logarithmic width from reciprocal lower sums

For a positive interval `[a,b]`, a partition contributes the sum of
`(y - x) / y` over its consecutive subintervals `[x,y]`.

The reciprocal function decreases on this interval. Its right endpoint
sums therefore give lower sums. Their supremum is the logarithmic
increment from `a` to `b`.
-/

/-- A finite right endpoint sum for the reciprocal function. -/
inductive ReciprocalLowerSum : ℝ → ℝ → ℝ → Prop where
  | segment {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
      ReciprocalLowerSum a b ((b - a) / b)
  | join {a b c left right : ℝ}
      (first : ReciprocalLowerSum a b left)
      (second : ReciprocalLowerSum b c right) :
      ReciprocalLowerSum a c (left + right)

namespace ReciprocalLowerSum

/-- Every partition has positive and ordered endpoints. -/
theorem endpoints {a b total : ℝ}
    (partition : ReciprocalLowerSum a b total) :
    0 < a ∧ a ≤ b := by
  induction partition with
  | segment ha hab =>
      exact ⟨ha, hab⟩
  | join _ _ first second =>
      exact ⟨first.1, first.2.trans second.2⟩

/-- The left endpoint rectangle bounds every lower sum from above. -/
theorem le_left_rectangle {a b total : ℝ}
    (partition : ReciprocalLowerSum a b total) :
    total ≤ (b - a) / a := by
  induction partition with
  | segment ha hab =>
      exact div_le_div_of_nonneg_left (sub_nonneg.mpr hab) ha hab
  | @join a b c left right first second firstBound secondBound =>
      have ha := first.endpoints.1
      have hab := first.endpoints.2
      have hbc := second.endpoints.2
      have comparison : (c - b) / b ≤ (c - b) / a :=
        div_le_div_of_nonneg_left (sub_nonneg.mpr hbc) ha hab
      calc
        left + right ≤ (b - a) / a + (c - b) / a :=
          add_le_add firstBound (secondBound.trans comparison)
        _ = (c - a) / a := by ring

end ReciprocalLowerSum

/-- Logarithmic increment on a positive ordered interval. -/
def logarithmicIncrement (a b : ℝ) : ℝ :=
  sSup {total : ℝ | ReciprocalLowerSum a b total}

/-- The right endpoint rectangle is a lower bound for the integral. -/
theorem right_rectangle_le_logarithmicIncrement {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) :
    (b - a) / b ≤ logarithmicIncrement a b := by
  unfold logarithmicIncrement
  have bounded :
      BddAbove {total : ℝ | ReciprocalLowerSum a b total} := by
    refine ⟨(b - a) / a, ?_⟩
    intro total partition
    exact ReciprocalLowerSum.le_left_rectangle partition
  exact le_csSup bounded (ReciprocalLowerSum.segment ha hab)

/-- The left endpoint rectangle is an upper bound for the integral. -/
theorem logarithmicIncrement_le_left_rectangle {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) :
    logarithmicIncrement a b ≤ (b - a) / a := by
  unfold logarithmicIncrement
  have nonempty :
      {total : ℝ | ReciprocalLowerSum a b total}.Nonempty :=
    ⟨(b - a) / b, ReciprocalLowerSum.segment ha hab⟩
  refine csSup_le nonempty ?_
  intro total partition
  exact ReciprocalLowerSum.le_left_rectangle partition

/-- Logarithmic width of the arithmetic interval after removing its scale. -/
def logarithmicWidth (η : ℝ) : ℝ :=
  logarithmicIncrement (1 - η / 4) (1 + η / 2)

/-- Reference norm for the indexed lift step. -/
def referenceNorm (η l : ℝ) (j : ℕ) : ℝ :=
  lowerWidth η l * Real.sqrt ((2 * (j : ℝ) + 1) * logarithmicWidth η)

/-- The approximation error at the lower arithmetic scale. -/
def approximationError (η l ε : ℝ) : ℝ :=
  lowerWidth η l * ε + 6

/-- The four contributions to the numerical sum defect.

MIT Project 11, `P.M75567`, lines 81–85 and 224–232. -/
def numericalDefect (t η l ε : ℝ) (j : ℕ) : ℝ :=
  intervalPenalty η l / (referenceNorm η l j - 1) +
    4 * approximationError η l ε +
    (numericalSampleCount t : ℝ) * approximationError η l ε ^ 2 /
      referenceNorm η l j +
    9 * ((numericalSampleCount t : ℝ) + 2)

/-! ## Small inverse-scale estimates -/

-- MIT Project 11 · P.M75567 · lines 7–14
/-- The fortieth-power scale hypothesis gives a large lower bound
at the thirtieth power. -/
private theorem large_scale_at_power_thirty {u L : ℝ}
    (hu0 : 0 < u) (hu : u ≤ 1 / 1000)
    (hL : 1 ≤ 2 * L * u ^ 40) :
    10 ^ 9 ≤ L * u ^ 30 := by
  by_contra failure
  have smaller : L * u ^ 30 < 10 ^ 9 := not_le.mp failure
  have small : u ^ 10 ≤ (1 / 1000) ^ 10 :=
    pow_le_pow_left₀ hu0.le hu 10
  have split : L * u ^ 40 = L * u ^ 30 * u ^ 10 := by ring
  have positive : 0 < u ^ 10 := by positivity
  have product :=
    mul_le_mul_of_nonneg_right smaller.le positive.le
  linarith

-- MIT Project 11 · P.M75567 · lines 16–24
/-- The error from multiplying the two correction factors
is at most one inverse-scale unit. -/
private theorem correction_polynomial_le_scale {u : ℝ}
    (hu0 : 0 < u) (hu : u ≤ 1 / 1000) :
    u ^ 4 + 4 * u ^ 7 + 4 * u ^ 11 ≤ u := by
  have hu1 : u ≤ 1 := hu.trans (by norm_num)
  have cube : u ^ 3 ≤ (1 / 1000) ^ 3 :=
    pow_le_pow_left₀ hu0.le hu 3
  have sixth : u ^ 6 ≤ u ^ 3 :=
    pow_le_pow_of_le_one hu0.le hu1 (by norm_num)
  have tenth : u ^ 10 ≤ u ^ 3 :=
    pow_le_pow_of_le_one hu0.le hu1 (by norm_num)
  have sum : u ^ 3 + 4 * u ^ 6 + 4 * u ^ 10 ≤ 1 := by
    linarith
  have split :
      u ^ 4 + 4 * u ^ 7 + 4 * u ^ 11 =
        u * (u ^ 3 + 4 * u ^ 6 + 4 * u ^ 10) := by
    ring
  rw [split]
  linarith [mul_le_mul_of_nonneg_left sum hu0.le]

/-! ## The four error contributions -/

-- MIT Project 11 · P.M75567 · lines 26–35
/-- Control the arithmetic penalty after division by `ν - 1`. -/
private theorem scaled_penalty_bound {u M D X ν : ℝ}
    (hu0 : 0 < u) (hu : u ≤ 1 / 1000)
    (hM : 0 ≤ M) (hD0 : 0 ≤ D)
    (hD : D ≤ (1 + u ^ 4) * M)
    (hden : 0 < ν - 1)
    (ratio : X - (ν - 1) ≤ 4 * u ^ 7 * (ν - 1)) :
    X * (D / (ν - 1)) ≤ (1 + u) * M := by
  have quotient : X / (ν - 1) ≤ 1 + 4 * u ^ 7 := by
    rw [div_le_iff₀ hden]
    linarith
  have correction :=
    mul_le_mul_of_nonneg_left (correction_polynomial_le_scale hu0 hu) hM
  calc
    X * (D / (ν - 1)) = D * (X / (ν - 1)) := by ring
    _ ≤ D * (1 + 4 * u ^ 7) :=
      mul_le_mul_of_nonneg_left quotient hD0
    _ ≤ (1 + u ^ 4) * M * (1 + 4 * u ^ 7) :=
      mul_le_mul_of_nonneg_right hD (by positivity)
    _ = M + M * (u ^ 4 + 4 * u ^ 7 + 4 * u ^ 11) := by ring
    _ ≤ (1 + u) * M := by linarith

-- MIT Project 11 · P.M75567 · lines 37–47
/-- Control the linear approximation error from the full-weight slots. -/
private theorem full_weight_error_bound {u L M X e : ℝ}
    (hu0 : 0 < u) (hu : u ≤ 1 / 1000)
    (hL : 0 ≤ L) (hX : X ≤ 3 * L * u)
    (he0 : 0 ≤ e) (he : e ≤ 3 * L * u ^ 10)
    (hM : L ^ 2 * u ^ 4 / 2 ≤ M) :
    X * (4 * e) ≤ u / 2 * M := by
  have sixth : u ^ 6 ≤ (1 / 1000) ^ 6 :=
    pow_le_pow_left₀ hu0.le hu 6
  have baseNonnegative : 0 ≤ L ^ 2 * u ^ 5 := by positivity
  have smallProduct :=
    mul_le_mul_of_nonneg_left sixth baseNonnegative
  have scaleBound :=
    mul_le_mul_of_nonneg_left hM (by positivity : 0 ≤ u / 2)
  calc
    X * (4 * e) ≤ 3 * L * u * (4 * (3 * L * u ^ 10)) :=
      mul_le_mul hX (by linarith) (by positivity) (by positivity)
    _ = 36 * (L ^ 2 * u ^ 5 * u ^ 6) := by ring
    _ ≤ u / 2 * (L ^ 2 * u ^ 4 / 2) := by linarith
    _ ≤ u / 2 * M := scaleBound

-- MIT Project 11 · P.M75567 · lines 49–66
/-- Control the quadratic approximation error from the half-weight slots. -/
private theorem half_weight_error_bound {u L M X ν K e : ℝ}
    (hu0 : 0 < u) (hu : u ≤ 1 / 1000)
    (hν : 0 < ν) (hX : X ≤ 2 * ν)
    (hK0 : 0 ≤ K) (hK : K * u ^ 14 ≤ 2)
    (he0 : 0 ≤ e) (he : e ≤ 3 * L * u ^ 10)
    (hM : L ^ 2 * u ^ 4 / 2 ≤ M) :
    X * (K * e ^ 2 / ν) ≤ u / 4 * M := by
  have quotient : X / ν ≤ 2 := by
    rw [div_le_iff₀ hν]
    linarith
  have squaredError : e ^ 2 ≤ (3 * L * u ^ 10) ^ 2 :=
    pow_le_pow_left₀ he0 he 2
  have sampleError : K * e ^ 2 ≤ 18 * L ^ 2 * u ^ 6 := by
    calc
      K * e ^ 2 ≤ K * (3 * L * u ^ 10) ^ 2 :=
        mul_le_mul_of_nonneg_left squaredError hK0
      _ = 9 * L ^ 2 * u ^ 6 * (K * u ^ 14) := by ring
      _ ≤ 9 * L ^ 2 * u ^ 6 * 2 :=
        mul_le_mul_of_nonneg_left hK (by positivity)
      _ = 18 * L ^ 2 * u ^ 6 := by ring
  have scaleBound :=
    mul_le_mul_of_nonneg_left hM (by positivity : 0 ≤ u / 4)
  have baseNonnegative : 0 ≤ L ^ 2 * u ^ 5 := by positivity
  have smallProduct :=
    mul_le_mul_of_nonneg_left hu baseNonnegative
  calc
    X * (K * e ^ 2 / ν) = X / ν * (K * e ^ 2) := by ring
    _ ≤ 2 * (18 * L ^ 2 * u ^ 6) :=
      mul_le_mul quotient sampleError (by positivity) (by norm_num)
    _ = 36 * (L ^ 2 * u ^ 5 * u) := by ring
    _ ≤ u / 4 * (L ^ 2 * u ^ 4 / 2) := by linarith
    _ ≤ u / 4 * M := scaleBound

-- MIT Project 11 · P.M75567 · lines 68–79
/-- Control the perturbation allowance of nine units per slot. -/
private theorem slot_perturbation_bound {u L M X K : ℝ}
    (hu0 : 0 < u) (hu : u ≤ 1 / 1000)
    (hL : 0 ≤ L) (hX : X ≤ 3 * L * u)
    (hK0 : 0 ≤ K) (hK : K * u ^ 14 ≤ 2)
    (hscale : 864 ≤ L * u ^ 18)
    (hM : L ^ 2 * u ^ 4 / 2 ≤ M) :
    X * (9 * (K + 2)) ≤ u / 4 * M := by
  have positive : 0 < u ^ 14 := by positivity
  refine le_of_mul_le_mul_right ?_ positive
  have powerBound : u ^ 14 ≤ 1 :=
    pow_le_one₀ hu0.le (hu.trans (by norm_num))
  have scaleBound :=
    mul_le_mul_of_nonneg_left hM
      (by positivity : 0 ≤ u / 4 * u ^ 14)
  have largeProduct : 864 * (L * u) ≤ L * u ^ 18 * (L * u) :=
    mul_le_mul_of_nonneg_right hscale (by positivity)
  calc
    X * (9 * (K + 2)) * u ^ 14 =
        9 * X * (K * u ^ 14 + 2 * u ^ 14) := by ring
    _ ≤ 9 * (3 * L * u) * 4 :=
      mul_le_mul (by linarith) (by linarith)
        (by positivity) (by positivity)
    _ ≤ u / 4 * u ^ 14 * (L ^ 2 * u ^ 4 / 2) := by linarith
    _ ≤ u / 4 * M * u ^ 14 := by linarith

/-! ## Assembly at the inverse square-root scale -/

-- MIT Project 11 · P.M75567 · lines 81–129
/-- Combine the penalty, the two approximation errors, and the
perturbation allowance.

The scale hypotheses also give the lower bound on the reference norm
and the relative error bound. -/
theorem inverse_scale_error_bound {u L width ν e K D : ℝ}
    (hu0 : 0 < u) (hu : u ≤ 1 / 1000)
    (hL : 1 ≤ 2 * L * u ^ 40)
    (hwidth : u ^ 4 / 2 ≤ width)
    (hD0 : 0 ≤ D)
    (hD : D ≤ (1 + u ^ 4) * (L ^ 2 * width))
    (hνLower : L * u ^ 2 / 2 ≤ ν)
    (hνUpper : ν ≤ 2 * L * u)
    (he0 : 0 ≤ e) (he : e ≤ 2 * L * u ^ 10 + 6)
    (hK0 : 0 ≤ K) (hK : K * u ^ 14 ≤ 2) :
    10 ≤ ν ∧ e ≤ ν / 5 ∧
      (ν + e + 14) *
        (D / (ν - 1) + 4 * e + K * e ^ 2 / ν + 9 * (K + 2)) ≤
          (1 + 3 * u) * (L ^ 2 * width) := by
  have hu1 : u ≤ 1 := hu.trans (by norm_num)
  have largeScale := large_scale_at_power_thirty hu0 hu hL
  have hL0 : 0 ≤ L := by
    by_contra failure
    have negative : L * u ^ 30 < 0 :=
      mul_neg_of_neg_of_pos (not_le.mp failure) (by positivity)
    linarith
  have lower (k : ℕ) (hk : k ≤ 30) : 10 ^ 9 ≤ L * u ^ k :=
    largeScale.trans
      (mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one hu0.le hu1 hk) hL0)
  have shift (k m : ℕ) :
      L * u ^ (k + m) ≤ L * u ^ k * (1 / 1000) ^ m := by
    rw [pow_add, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hu0.le hu m) (by positivity)
  have lowerFirst := lower 1 (by norm_num)
  have lowerSecond := lower 2 (by norm_num)
  have lowerNinth := lower 9 (by norm_num)
  have lowerTenth := lower 10 (by norm_num)
  have lowerEighteenth := lower 18 (by norm_num)
  have shiftSecond := shift 2 8
  have shiftNinth := shift 9 1
  have shiftFirst := shift 1 9
  norm_num at lowerFirst shiftSecond shiftNinth shiftFirst
  have errorBound : e ≤ 3 * L * u ^ 10 := by linarith
  have errorWithAllowance : e + 14 ≤ ν := by linarith
  have normLower : 10 ≤ ν := by linarith
  refine ⟨normLower, by linarith, ?_⟩
  have massLower : L ^ 2 * u ^ 4 / 2 ≤ L ^ 2 * width := by
    have scaledWidth := mul_le_mul_of_nonneg_left hwidth (sq_nonneg L)
    linarith
  have massNonnegative : 0 ≤ L ^ 2 * width :=
    le_trans (by positivity) massLower
  have scaledMassNonnegative : 0 ≤ u * (L ^ 2 * width) :=
    mul_nonneg hu0.le massNonnegative
  have factorBound : ν + e + 14 ≤ 3 * L * u := by linarith
  have ratio : ν + e + 14 - (ν - 1) ≤ 4 * u ^ 7 * (ν - 1) := by
    have scaledNorm :=
      mul_le_mul_of_nonneg_left hνLower
        (by positivity : (0 : ℝ) ≤ 4 * u ^ 7)
    have seventh : u ^ 7 ≤ 1 := pow_le_one₀ hu0.le hu1
    have factorization :
        4 * u ^ 7 * (L * u ^ 2 / 2) = 2 * (L * u ^ 9) := by
      ring
    linarith
  have penaltyTerm :=
    scaled_penalty_bound hu0 hu massNonnegative hD0 hD
      (by linarith : 0 < ν - 1) ratio
  have fullTerm :=
    full_weight_error_bound hu0 hu hL0 factorBound he0 errorBound massLower
  have halfTerm :=
    half_weight_error_bound (ν := ν) (X := ν + e + 14)
      hu0 hu (by linarith) (by linarith)
      hK0 hK he0 errorBound massLower
  have perturbationTerm :=
    slot_perturbation_bound (X := ν + e + 14)
      hu0 hu hL0 factorBound hK0 hK (by linarith) massLower
  have split :
      (ν + e + 14) *
          (D / (ν - 1) + 4 * e + K * e ^ 2 / ν + 9 * (K + 2)) =
        (ν + e + 14) * (D / (ν - 1)) +
        (ν + e + 14) * (4 * e) +
        (ν + e + 14) * (K * e ^ 2 / ν) +
        (ν + e + 14) * (9 * (K + 2)) := by
    ring
  rw [split]
  linarith only [penaltyTerm, fullTerm, halfTerm, perturbationTerm,
    scaledMassNonnegative]

/-! ## Logarithmic and arithmetic width estimates -/

-- MIT Project 11 · P.M75567 · lines 131–144
/-- The logarithmic width lies between its two endpoint estimates.

The lower rectangle gives the source's inequality
`1 - x⁻¹ ≤ log x`. The upper rectangle gives `log x ≤ x - 1`.
Here `x = (1 + η / 2) / (1 - η / 4)`. -/
theorem logarithmicWidth_bounds {η : ℝ}
    (h0 : 0 < η) (h1 : η < 1 / 4) :
    3 * η / 4 ≤ logarithmicWidth η * (1 + η / 2) ∧
      logarithmicWidth η ≤ η := by
  have upperPositive : 0 < 1 + η / 2 := by linarith
  have lowerPositive : 0 < 1 - η / 4 := by linarith
  have ordered : 1 - η / 4 ≤ 1 + η / 2 := by linarith
  have difference : (1 + η / 2) - (1 - η / 4) = 3 * η / 4 := by
    ring
  constructor
  · have rectangle :=
      right_rectangle_le_logarithmicIncrement lowerPositive ordered
    rw [difference, div_le_iff₀ upperPositive] at rectangle
    exact rectangle
  · have rectangle :=
      logarithmicIncrement_le_left_rectangle lowerPositive ordered
    rw [difference] at rectangle
    have endpoint : 3 * η / 4 / (1 - η / 4) ≤ η := by
      rw [div_le_iff₀ lowerPositive]
      nlinarith
    exact rectangle.trans endpoint

-- MIT Project 11 · P.M75567 · lines 146–159
/-- The arithmetic interval penalty is bounded by the squared lower
scale times the logarithmic width and the correction factor `1 + η`. -/
theorem intervalPenalty_le_logarithmicWidth {η l : ℝ}
    (h0 : 0 < η) (h1 : η < 1 / 4) (hl : 0 ≤ l) :
    intervalPenalty η l ≤
      (1 + η) * (lowerWidth η l ^ 2 * logarithmicWidth η) := by
  have lowerPositive : 0 < 1 - η / 4 := by linarith
  have logarithmicLower := (logarithmicWidth_bounds h0 h1).1
  refine le_of_mul_le_mul_right ?_ lowerPositive
  have lowerNonnegative : 0 ≤ lowerWidth η l := by
    unfold lowerWidth
    positivity
  have scaledLower :=
    mul_le_mul_of_nonneg_left logarithmicLower (sq_nonneg (lowerWidth η l))
  have logarithmNonnegative : 0 ≤ logarithmicWidth η := by
    by_contra failure
    have negative : logarithmicWidth η < 0 := not_le.mp failure
    have productNegative :=
      mul_neg_of_neg_of_pos negative (by linarith : 0 < 1 + η / 2)
    linarith
  have correctionNonnegative : 0 ≤ η / 4 - η ^ 2 / 4 := by
    nlinarith
  have correction :
      0 ≤ lowerWidth η l ^ 2 * logarithmicWidth η *
        (η / 4 - η ^ 2 / 4) := by
    positivity
  calc
    intervalPenalty η l * (1 - η / 4) =
        lowerWidth η l ^ 2 * (3 * η / 4) := by
      unfold intervalPenalty lowerWidth upperWidth
      ring
    _ ≤ lowerWidth η l ^ 2 *
          (logarithmicWidth η * (1 + η / 2)) := scaledLower
    _ ≤ (1 + η) * (lowerWidth η l ^ 2 * logarithmicWidth η) *
          (1 - η / 4) := by
      linarith only [correction]

/-! ## Numerical error bound at the original scale -/

-- MIT Project 11 · P.M75567 · lines 161–236
/-- Numerical estimate for a lift step.

The explicit hypotheses give the scale, interval width, arithmetic
length, index range, and approximation tolerance used in the source.

The conclusion controls the reference norm, its relative approximation
error, and the complete numerical defect. -/
theorem numerical_error_bound
    {n j : ℕ} {t η l ε : ℝ}
    (ht : 10 ^ 6 ≤ t)
    (hη : η = t⁻¹ ^ 2)
    (hη0 : 0 < η)
    (hη1 : η < 1 / 4)
    (hl : 0 ≤ l)
    (hpower : t ^ 20 ≤ l)
    (horder : (n : ℝ) ≤ t)
    (hj : j < n)
    (hε0 : 0 ≤ ε)
    (hε : ε ≤ 2 * t⁻¹ ^ 5) :
    10 ≤ referenceNorm η l j ∧
      approximationError η l ε ≤ referenceNorm η l j / 5 ∧
      (referenceNorm η l j + approximationError η l ε + 14) *
          numericalDefect t η l ε j ≤
        (1 + 3 / Real.sqrt t) * lowerWidth η l ^ 2 *
          logarithmicWidth η := by
  -- MIT Project 11 · P.M75567 · lines 163–172
  have ht0 : 0 < t := by linarith
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = Real.sqrt t := ⟨_, rfl⟩
  have squareRoot : s ^ 2 = t := by
    rw [hs]
    exact Real.sq_sqrt ht0.le
  have rootLower : 1000 ≤ s := by
    rw [hs, Real.le_sqrt (by norm_num) ht0.le]
    linarith
  have hs0 : 0 < s := by linarith
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = s⁻¹ := ⟨_, rfl⟩
  have hu0 : 0 < u := by
    rw [hu]
    positivity
  have inverseIdentity : u * s = 1 := by
    rw [hu]
    exact inv_mul_cancel₀ hs0.ne'
  have huSmall : u ≤ 1 / 1000 := by
    linarith [mul_le_mul_of_nonneg_left rootLower hu0.le]
  have widthIdentity : η = u ^ 4 := by
    rw [hη, ← squareRoot, hu, ← inv_pow]
    ring

  -- MIT Project 11 · P.M75567 · lines 173–181
  have lowerNonnegative : 0 ≤ lowerWidth η l := by
    unfold lowerWidth
    nlinarith
  have halfLength : l / 2 ≤ lowerWidth η l := by
    unfold lowerWidth
    nlinarith
  have scaleIdentity : t ^ 20 * u ^ 40 = 1 := by
    calc
      t ^ 20 * u ^ 40 = (u * s) ^ 40 := by
        rw [← squareRoot]
        ring
      _ = 1 := by rw [inverseIdentity, one_pow]
  have scaleLower : 1 ≤ 2 * lowerWidth η l * u ^ 40 := by
    have lengthBound :=
      mul_le_mul_of_nonneg_right hpower
        (by positivity : (0 : ℝ) ≤ u ^ 40)
    have lowerBound :=
      mul_le_mul_of_nonneg_right halfLength
        (by positivity : (0 : ℝ) ≤ u ^ 40)
    linarith

  -- MIT Project 11 · P.M75567 · lines 182–191
  obtain ⟨logarithmicLower, logarithmicUpper⟩ :=
    logarithmicWidth_bounds hη0 hη1
  have widthLower : u ^ 4 / 2 ≤ logarithmicWidth η := by
    rw [← widthIdentity]
    have productBound :=
      mul_le_mul_of_nonneg_right logarithmicUpper
        (by positivity : 0 ≤ η / 2)
    nlinarith
  have penaltyBound :=
    intervalPenalty_le_logarithmicWidth hη0 hη1 hl
  have correctionIdentity : 1 + η = 1 + u ^ 4 := by
    rw [widthIdentity]
  rw [correctionIdentity] at penaltyBound
  have penaltyNonnegative : 0 ≤ intervalPenalty η l := by
    have factorization :
        intervalPenalty η l = lowerWidth η l * (l * (3 * η / 4)) := by
      unfold intervalPenalty lowerWidth upperWidth
      ring
    rw [factorization]
    positivity
  have widthNonnegative : 0 ≤ logarithmicWidth η :=
    le_trans (by positivity) widthLower

  -- MIT Project 11 · P.M75567 · lines 192–199
  have indexBound : (j : ℝ) + 1 ≤ t := by
    have successor : j + 1 ≤ n := hj
    have castSuccessor : ((j + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast successor
    rw [Nat.cast_add, Nat.cast_one] at castSuccessor
    exact castSuccessor.trans horder
  have rootFactorLower :
      u ^ 2 / 2 ≤
        Real.sqrt ((2 * (j : ℝ) + 1) * logarithmicWidth η) := by
    rw [Real.le_sqrt (by positivity) (by positivity)]
    have comparison :
        logarithmicWidth η ≤
          (2 * (j : ℝ) + 1) * logarithmicWidth η :=
      le_mul_of_one_le_left widthNonnegative
        (by linarith [Nat.cast_nonneg (α := ℝ) j])
    nlinarith [show 0 ≤ u ^ 4 by positivity]

  -- MIT Project 11 · P.M75567 · lines 200–212
  have rootFactorUpper :
      Real.sqrt ((2 * (j : ℝ) + 1) * logarithmicWidth η) ≤ 2 * u := by
    rw [Real.sqrt_le_left (by positivity)]
    have productBound :
        (2 * (j : ℝ) + 1) * logarithmicWidth η ≤ (2 * t) * η :=
      mul_le_mul (by linarith) logarithmicUpper
        widthNonnegative (by positivity)
    have scaleProduct : 2 * t * η = 2 * u ^ 2 := by
      have identity : s ^ 2 * u ^ 4 = u ^ 2 * (u * s) ^ 2 := by ring
      rw [widthIdentity, ← squareRoot, mul_assoc, identity, inverseIdentity]
      ring
    nlinarith
  have normLower :
      lowerWidth η l * u ^ 2 / 2 ≤ referenceNorm η l j := by
    unfold referenceNorm
    linarith [mul_le_mul_of_nonneg_left rootFactorLower lowerNonnegative]
  have normUpper :
      referenceNorm η l j ≤ 2 * lowerWidth η l * u := by
    unfold referenceNorm
    linarith [mul_le_mul_of_nonneg_left rootFactorUpper lowerNonnegative]

  -- MIT Project 11 · P.M75567 · lines 213–219
  have toleranceBound : ε ≤ 2 * u ^ 10 := by
    have inversePower : t⁻¹ ^ 5 = u ^ 10 := by
      rw [← squareRoot, hu, ← inv_pow]
      ring
    rw [← inversePower]
    exact hε
  have errorBound :
      approximationError η l ε ≤ 2 * lowerWidth η l * u ^ 10 + 6 := by
    unfold approximationError
    linarith [mul_le_mul_of_nonneg_left toleranceBound lowerNonnegative]
  have sampleBound :
      (numericalSampleCount t : ℝ) * u ^ 14 ≤ 2 := by
    have ceilingBound : (numericalSampleCount t : ℝ) < t ^ 7 + 1 := by
      unfold numericalSampleCount
      exact Nat.ceil_lt_add_one (by positivity)
    have powerIdentity : t ^ 7 * u ^ 14 = 1 := by
      calc
        t ^ 7 * u ^ 14 = (u * s) ^ 14 := by
          rw [← squareRoot]
          ring
        _ = 1 := by rw [inverseIdentity, one_pow]
    have fourteenth : u ^ 14 ≤ 1 :=
      pow_le_one₀ hu0.le (huSmall.trans (by norm_num))
    have scaledCeiling :=
      mul_le_mul_of_nonneg_right ceilingBound.le
        (by positivity : (0 : ℝ) ≤ u ^ 14)
    linarith

  -- MIT Project 11 · P.M75567 · lines 220–234
  have errorNonnegative : 0 ≤ approximationError η l ε := by
    unfold approximationError
    positivity
  have estimate :=
    inverse_scale_error_bound hu0 huSmall scaleLower widthLower
      penaltyNonnegative penaltyBound normLower normUpper
      errorNonnegative errorBound (by positivity) sampleBound
  refine ⟨estimate.1, estimate.2.1, ?_⟩
  have correction : 3 / Real.sqrt t = 3 * u := by
    rw [← hs, hu]
    ring
  have denominatorPositive : 0 < referenceNorm η l j - 1 := by
    linarith [estimate.1]
  have normPositive : 0 < referenceNorm η l j := by
    linarith [estimate.1]
  have defectNonnegative : 0 ≤ numericalDefect t η l ε j := by
    unfold numericalDefect
    have penaltyQuotient :=
      div_nonneg penaltyNonnegative denominatorPositive.le
    have quadraticQuotient :
        0 ≤ (numericalSampleCount t : ℝ) *
          approximationError η l ε ^ 2 / referenceNorm η l j :=
      div_nonneg (by positivity) normPositive.le
    have countNonnegative : 0 ≤ (numericalSampleCount t : ℝ) := by
      positivity
    linarith
  rw [correction,
    mul_assoc (1 + 3 * u) (lowerWidth η l ^ 2) (logarithmicWidth η)]
  exact le_trans
    (mul_le_mul_of_nonneg_right
      (le_refl (referenceNorm η l j + approximationError η l ε + 14))
      defectNonnegative)
    estimate.2.2

/-! ## Weighted sum margin -/

-- MIT Project 11 · P.M97899 · lines 10–15
/-- At inverse-square width, the lower endpoint retains at least
half the original arithmetic length. -/
theorem half_le_lowerWidth {t l : ℝ}
    (ht : 1 ≤ t) (hl : 0 ≤ l) :
    l / 2 ≤ lowerWidth (t⁻¹ ^ 2) l := by
  have ht0 : 0 < t := by linarith
  have widthBound : t⁻¹ ^ 2 ≤ 1 :=
    pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ ht)
  unfold lowerWidth
  nlinarith [mul_le_mul_of_nonneg_left widthBound hl]

-- MIT Project 11 · P.M97899 · lines 17–41
/-- The normalization allowance and the eighth-power error consume
at most half of one decay step. -/
theorem weighted_sum_step_margin {t l : ℝ}
    (ht : 10 ^ 6 ≤ t) (hl : t ^ 20 ≤ l) :
    14 / lowerWidth (t⁻¹ ^ 2) l + 3 * t⁻¹ ^ 8 ≤
      numericalStepDecay t / 2 := by
  have ht0 : 0 < t := by linarith
  have ht1 : 1 ≤ t := by linarith
  have lengthNonnegative : 0 ≤ l := (pow_nonneg ht0.le 20).trans hl
  have lowerBound : t ^ 20 / 2 ≤ lowerWidth (t⁻¹ ^ 2) l :=
    (div_le_div_of_nonneg_right hl (by norm_num)).trans
      (half_le_lowerWidth ht1 lengthNonnegative)
  have lowerPositive : 0 < lowerWidth (t⁻¹ ^ 2) l := by
    linarith [pow_pos ht0 20]
  have inversePositive : 0 < t⁻¹ := inv_pos.mpr ht0
  have inverseSmall : t⁻¹ ≤ (10 : ℝ)⁻¹ ^ 6 := by
    rw [inv_pow]
    exact inv_anti₀ (by positivity) ht

  -- MIT Project 11 · P.M97899 · lines 25–28
  have allowance :
      14 / lowerWidth (t⁻¹ ^ 2) l ≤ 28 * t⁻¹ ^ 20 := by
    rw [div_le_iff₀ lowerPositive, inv_pow]
    calc
      (14 : ℝ) = 28 * (t ^ 20)⁻¹ * (t ^ 20 / 2) := by
        rw [← mul_div_assoc, mul_assoc, inv_mul_cancel₀ (pow_pos ht0 20).ne']
        ring
      _ ≤ 28 * (t ^ 20)⁻¹ * lowerWidth (t⁻¹ ^ 2) l :=
        mul_le_mul_of_nonneg_left lowerBound (by positivity)

  -- MIT Project 11 · P.M97899 · lines 29–32
  have sixthBound : t⁻¹ ^ 6 ≤ numericalStepDecay t := by
    have rootPositive : 0 < Real.sqrt t := Real.sqrt_pos.2 ht0
    have rootBound : Real.sqrt t ≤ t := by
      rw [Real.sqrt_le_left ht0.le]
      nlinarith
    have inverseBound : t⁻¹ ≤ (Real.sqrt t)⁻¹ :=
      inv_anti₀ rootPositive rootBound
    unfold numericalStepDecay
    rw [pow_succ, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left inverseBound (by positivity)

  -- MIT Project 11 · P.M97899 · lines 33–40
  have twentiethBound : t⁻¹ ^ 20 ≤ t⁻¹ ^ 8 :=
    pow_le_pow_of_le_one inversePositive.le
      (inverseSmall.trans (by norm_num)) (by norm_num)
  have quadraticBound : 62 * t⁻¹ ^ 2 ≤ 1 := by
    have squareBound : t⁻¹ ^ 2 ≤ ((10 : ℝ)⁻¹ ^ 6) ^ 2 :=
      pow_le_pow_left₀ inversePositive.le inverseSmall 2
    linarith [show (62 : ℝ) * ((10 : ℝ)⁻¹ ^ 6) ^ 2 ≤ 1 by norm_num]
  have eighthBound : 31 * t⁻¹ ^ 8 ≤ t⁻¹ ^ 6 / 2 := by
    have split : t⁻¹ ^ 8 = t⁻¹ ^ 6 * t⁻¹ ^ 2 := by ring
    rw [split]
    have scaledQuadratic :=
      mul_le_mul_of_nonneg_left quadraticBound (pow_pos inversePositive 6).le
    linarith
  linarith

/-! ## Numerical normalization of the weighted sum -/

-- MIT Project 11 · P.M97899 · lines 49–63
/-- The total weight and lower arithmetic scale have product at least
one. Their reciprocal is therefore a positive contraction factor. -/
theorem normalization_factor_bounds {t l totalWeight : ℝ}
    (ht : 10 ^ 6 ≤ t) (hl : t ^ 20 ≤ l)
    (hWeight : 2 ≤ totalWeight) :
    0 < lowerWidth (t⁻¹ ^ 2) l ∧
    1 ≤ totalWeight * lowerWidth (t⁻¹ ^ 2) l ∧
    0 < (totalWeight * lowerWidth (t⁻¹ ^ 2) l)⁻¹ ∧
    (totalWeight * lowerWidth (t⁻¹ ^ 2) l)⁻¹ ≤ 1 := by
  have ht1 : 1 ≤ t := by linarith
  have lengthLower : 1 ≤ l := (one_le_pow₀ ht1).trans hl
  have halfLength :=
    half_le_lowerWidth ht1 (by linarith : 0 ≤ l)
  have lowerPositive : 0 < lowerWidth (t⁻¹ ^ 2) l := by
    linarith
  have productLower : 1 ≤ totalWeight * lowerWidth (t⁻¹ ^ 2) l := by
    have product :=
      mul_le_mul_of_nonneg_right hWeight lowerPositive.le
    linarith
  have productPositive : 0 < totalWeight * lowerWidth (t⁻¹ ^ 2) l := by
    linarith
  exact ⟨lowerPositive, productLower, inv_pos.mpr productPositive,
    inv_le_one_of_one_le₀ productLower⟩

-- MIT Project 11 · P.M97899 · lines 64–68
/-- Normalization cannot increase a nonnegative bound. It cancels
the corresponding positive scale exactly. -/
theorem normalization_contraction {t l totalWeight bound : ℝ}
    (ht : 10 ^ 6 ≤ t) (hl : t ^ 20 ≤ l)
    (hWeight : 2 ≤ totalWeight) (hbound : 0 ≤ bound) :
    (totalWeight * lowerWidth (t⁻¹ ^ 2) l)⁻¹ * bound ≤ bound ∧
    (totalWeight * lowerWidth (t⁻¹ ^ 2) l)⁻¹ *
      (totalWeight * lowerWidth (t⁻¹ ^ 2) l * bound) = bound := by
  obtain ⟨_, productLower, _, inverseUpper⟩ :=
    normalization_factor_bounds ht hl hWeight
  constructor
  · exact mul_le_of_le_one_left hbound inverseUpper
  · have nonzero : totalWeight * lowerWidth (t⁻¹ ^ 2) l ≠ 0 := by
      linarith
    rw [← mul_assoc, inv_mul_cancel₀ nonzero, one_mul]

-- MIT Project 11 · P.M97899 · lines 69–87
/-- Scale the comparison distance by the total radial weight. -/
theorem scaled_comparison_distance
    {t l totalWeight comparisonDistance : ℝ}
    (hWeight : 2 ≤ totalWeight)
    (comparison :
      comparisonDistance ≤
        3 * lowerWidth (t⁻¹ ^ 2) l *
          (numericalStepDecay t + t⁻¹ ^ 8)) :
    totalWeight * comparisonDistance ≤
      totalWeight *
        (3 * lowerWidth (t⁻¹ ^ 2) l *
          (numericalStepDecay t + t⁻¹ ^ 8)) := by
  exact mul_le_mul_of_nonneg_left comparison (by linarith)

-- MIT Project 11 · P.M97899 · lines 88–103
/-- Combine the weighted approximation and comparison errors.

The triangle inequality supplies `triangle`. The first error has the
fourteen-unit allowance. The second error has the factor three and
the eighth-power remainder. The margin estimate absorbs both terms
into the coefficient `7 / 2`. -/
theorem normalized_weighted_sum_error
    {t l totalWeight ε₁ ε₂ firstDistance secondDistance totalDistance : ℝ}
    (ht : 10 ^ 6 ≤ t)
    (hl : t ^ 20 ≤ l)
    (hWeight : 2 ≤ totalWeight)
    (firstBound :
      firstDistance ≤ totalWeight *
        (lowerWidth (t⁻¹ ^ 2) l * (ε₁ + ε₂) + 14))
    (secondBound :
      secondDistance ≤ totalWeight *
        (3 * lowerWidth (t⁻¹ ^ 2) l *
          (numericalStepDecay t + t⁻¹ ^ 8)))
    (triangle : totalDistance ≤ firstDistance + secondDistance) :
    (totalWeight * lowerWidth (t⁻¹ ^ 2) l)⁻¹ * totalDistance ≤
      ε₁ + ε₂ + 7 / 2 * numericalStepDecay t := by
  obtain ⟨lowerPositive, productLower, _, _⟩ :=
    normalization_factor_bounds ht hl hWeight
  have productPositive :
      0 < totalWeight * lowerWidth (t⁻¹ ^ 2) l := by
    linarith
  have margin := weighted_sum_step_margin ht hl
  rw [inv_mul_le_iff₀ productPositive]
  have allowanceIdentity :
      14 = lowerWidth (t⁻¹ ^ 2) l *
        (14 / lowerWidth (t⁻¹ ^ 2) l) := by
    rw [mul_comm]
    exact (div_eq_iff lowerPositive.ne').mp rfl
  have scaledMargin :
      totalWeight * lowerWidth (t⁻¹ ^ 2) l *
          (14 / lowerWidth (t⁻¹ ^ 2) l + 3 * t⁻¹ ^ 8) ≤
        totalWeight * lowerWidth (t⁻¹ ^ 2) l *
          (numericalStepDecay t / 2) :=
    mul_le_mul_of_nonneg_left margin productPositive.le
  have combined :
      firstDistance +
          totalWeight *
            (3 * lowerWidth (t⁻¹ ^ 2) l *
              (numericalStepDecay t + t⁻¹ ^ 8)) ≤
        totalWeight * lowerWidth (t⁻¹ ^ 2) l *
          (ε₁ + ε₂ + 7 / 2 * numericalStepDecay t) := by
    have expandedFirst :
        firstDistance ≤ totalWeight *
          (lowerWidth (t⁻¹ ^ 2) l * (ε₁ + ε₂) +
            lowerWidth (t⁻¹ ^ 2) l *
              (14 / lowerWidth (t⁻¹ ^ 2) l)) := by
      rw [← allowanceIdentity]
      exact firstBound
    linarith only [expandedFirst, scaledMargin]
  exact triangle.trans
    ((add_le_add (le_refl firstDistance) secondBound).trans combined)

-- MIT Project 11 · P.M97899 · lines 45–105
/-- Numerical conclusion of the weighted sum normalization step.

The total weight has two full slots and one half slot per sample.
The distance hypotheses are the numerical outputs of the geometric
comparison and approximation arguments. -/
theorem weighted_sum_normalization
    {t l ε₁ ε₂ firstDistance comparisonDistance totalDistance : ℝ}
    (ht : 10 ^ 6 ≤ t)
    (hl : t ^ 20 ≤ l)
    (firstBound :
      firstDistance ≤ (2 + (numericalSampleCount t : ℝ) / 2) *
        (lowerWidth (t⁻¹ ^ 2) l * (ε₁ + ε₂) + 14))
    (comparisonBound :
      comparisonDistance ≤
        3 * lowerWidth (t⁻¹ ^ 2) l *
          (numericalStepDecay t + t⁻¹ ^ 8))
    (triangle :
      totalDistance ≤ firstDistance +
        (2 + (numericalSampleCount t : ℝ) / 2) * comparisonDistance) :
    ((2 + (numericalSampleCount t : ℝ) / 2) *
        lowerWidth (t⁻¹ ^ 2) l)⁻¹ * totalDistance ≤
      ε₁ + ε₂ + 7 / 2 * numericalStepDecay t := by
  have weightLower : (2 : ℝ) ≤ 2 + (numericalSampleCount t : ℝ) / 2 := by
    have countNonnegative : 0 ≤ (numericalSampleCount t : ℝ) := by
      positivity
    linarith
  have scaledComparison :=
    scaled_comparison_distance weightLower comparisonBound
  exact normalized_weighted_sum_error
    ht hl weightLower firstBound scaledComparison triangle

end RationalAbcReading.Lifts.NumericalErrorFull
