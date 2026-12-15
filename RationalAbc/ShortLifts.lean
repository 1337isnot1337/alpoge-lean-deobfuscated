import RationalAbc.SampleTransport

/-!
# Lifts for the short interval

Reading edition of Alpöge–Anonymous–Claude, project 11, P.M90697.
The induction works in a triangle of indices k ≤ j ≤ n. Only its
diagonal is needed for the integer sample. A distinct argument then
passes from that one sample to every map satisfying the box test.
-/

noncomputable section
namespace RationalAbcReading.Preliminary.Levels
open ResidueSampling

variable {A : ArithmeticData} {G : Geometry A} {K : Cutoffs G} {n j : ℕ} {J t l : ℝ} {T : Target A n J}

/-- P.M45816:16,24. Natural subtraction in the exponent matters. -/
def boxLimit (n : ℕ) (J : ℝ) (j : ℕ) : ℕ :=
  denominator n J ^ (50 + 2 * (n - j)) + 2

/-- P.M78262:43–51,101–112 at a fixed choice of the lower and upper
systems, with accuracy exponent 6. The intermediate predicate is a
parameter. The archived model uses an equivariant family between the
two systems and a lift at the larger radius allowed at stage k. -/
structure Triangle (K : Cutoffs G) (T : Target A n J) (t l : ℝ) where
  stage : ℕ → ℕ → Prop
  zero : ∀ j ≤ n, stage 0 j
  step : ∀ k j, k ≤ j → j < n → stage k (j + 1) → stage k j → stage (k + 1) (j + 1)
  extract : ∀ j ≤ n, stage j j → ∀ V : A.Ω → ℤ, (fromArithmetic A).ResidueChoices n J V →
    (∀ ω, |(V ω : ℝ)| ≤ boxLimit n J j) → AtSample K T t j (t⁻¹ ^ 6) (t⁻¹ ^ 6) (l ^ 256) V

-- P.M90697:16–34. Supply the compatible low and high systems through
-- the three fields above. Both uses of the induction hypothesis matter.
theorem Triangle.bounded_sample (B : Triangle K T t l) (hj : j ≤ n) (V : A.Ω → ℤ)
    (choices : (fromArithmetic A).ResidueChoices n J V)
    (bound : ∀ ω, |(V ω : ℝ)| ≤ boxLimit n J j) :
    AtSample K T t j (t⁻¹ ^ 6) (t⁻¹ ^ 6) (l ^ 256) V := by
  have all : ∀ k i, k ≤ i → i ≤ n → B.stage k i := fun k => by
    induction k with
    | zero => exact fun i _ hi => B.zero i hi
    | succ k ih =>
      rintro (_ | i) hk hi
      · omega
      · exact B.step k i (by omega) hi (ih _ (by omega) hi) (ih _ (by omega) (by omega))
  exact B.extract j hj (all j j le_rfl hj) V choices bound

-- P.M90697:46–52. Even at j = n the exponent is 50, above the
-- 30 in the endpoint of the short range.
theorem exp_le_boxLimit (hJ : 1 ≤ J) {z : ℝ} (hz : z ≤ 30 * threshold n J) :
    Real.exp z ≤ boxLimit n J j := by
  have one : 1 ≤ (denominator n J : ℝ) :=
    (one_le_pow₀ hJ (n := (n + 4) * 10 + 20)).trans (Nat.le_ceil _)
  calc Real.exp z ≤ Real.exp ((30 : ℕ) * threshold n J) := Real.exp_le_exp.2 (by exact_mod_cast hz)
    _ = (denominator n J : ℝ) ^ 30 := by rw [Real.exp_nat_mul, threshold, Real.exp_log (by linarith)]
    _ ≤ (denominator n J : ℝ) ^ (50 + 2 * (n - j)) := pow_le_pow_right₀ one (by omega)
    _ ≤ _ := by unfold boxLimit; exact_mod_cast Nat.le_add_right _ 2

-- P.M90697:38–56. First lift the centered sample. Its hard bound does
-- not hold for an arbitrary map with the same approximate law.
theorem Triangle.short_sizes (B : Triangle K T t l) {X : fromArithmetic A = Coordinates.experiment}
    (adm : Admissible n J t l) (laws : ∀ j ≤ n, TransportLaws X K T t l j) :
    ShortSizes K T t l := by
  intro j hj z hz hz' samples
  obtain ⟨ht, _, hl, hJ, _⟩ := adm.basic
  have h₁ : 1 ≤ t := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have h₄ : 4 ≤ J := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have test := Coordinates.canonical_box_test X (J := J) (z := z) (by linarith)
    (by linarith [adm.threshold_bounds.1])
  have size : ∀ ω, |(A.integerSample z 0 ω : ℝ)| ≤ Real.exp z := by
    change ∀ ω, |((fromArithmetic A).integerSample z 0 ω : ℝ)| ≤ Real.exp z
    rw [X]
    exact Coordinates.centered_bound z 0
  have diag := B.bounded_sample hj _ (samples _ test)
    (fun ω => (size ω).trans (exp_le_boxLimit (by linarith) hz'))
  have lower : t ^ 6 ≤ l :=
    (pow_le_pow_right₀ h₁ (show 6 ≤ growthParameter n - 1 by have := adm.exponent; omega)).trans adm.lower
  have cost : l⁻¹ ≤ t⁻¹ ^ 6 := by
    rw [inv_pow]
    exact inv_anti₀ (by positivity) lower
  exact diag.transfer (laws j hj) h₄ test samples
    (by linarith [show 0 ≤ t⁻¹ ^ 6 by positivity]) (by linarith)

theorem all_sizes_of_triangle (X : fromArithmetic A = Coordinates.experiment)
    (adm : Admissible n J t l) (origin : Origin K T) (B : Triangle K T t l)
    (laws : ∀ j ≤ n, TransportLaws X K T t l j) (split : SplitLaw K T t l)
    (growth : 5 * (2 * Real.log J + 4) ^ n ≤ √t) : AllSizes K T t l :=
  all_sizes X adm origin (B.short_sizes adm laws) split growth

end RationalAbcReading.Preliminary.Levels
