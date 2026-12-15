/- Reading edition
P.M92761 · Which properties of a profile does one threshold step keep?

T f = `doubleLowerThreshold γ e f` is the step defined in P.M56185. The real numbers γ and e are
arbitrary here, and the source lines are given in brackets.

· Order (12–27). If γ ≤ γ′ and f ≤ g, then T f with gain γ is at most T g with gain γ′, for the same
  loss e. Sums, averages and positive parts all preserve ≤.
· Sign (29–34). T f ≥ 0, since T f is the mean of two positive parts.
· Gain (36–42). Only max(γ, 0) enters T, so replacing γ by max(γ, 0) changes nothing.
· Scaling (44–67). For τ > 0, multiplying γ, e and f by τ multiplies T f by τ, because
  max(τx, 0) = τ max(x, 0).
· Differences (69–120). Put G = max(γ, 0). If 0 ≤ f(i) − f(i + 1) ≤ G for every i, then T f
  satisfies the same two inequalities.

For the last point write X for `upperThreshold2 γ e f`. The lower threshold at j is X(j + 1)
(88–90), so T f(j) = (X(j) + X(j + 1))/2 (91–93), and in T f(i) − T f(i + 1) only
(X(i) − X(i + 2))/2 is left. Before the average and the cut, the sums behind X(i) and X(i + 2)
differ by at least 0 and at most 4G, that is four differences of neighbours (94–109). At i = 0 the
boundary value f(0) + G provides one of them. The average halves this to 2G. The map
x ↦ max(x − e, 0) is nondecreasing and does not increase distances (72–84), so
0 ≤ X(i) − X(i + 2) ≤ 2G (111–116), and the second average leaves G.

P.M39936 carries the order, sign, scaling and difference rules from one step to all iterates.
-/

module
public import P.ZeroEstimates.T.ThresholdIterationDefinitions
public import Mathlib

@[expose] public section

noncomputable section
namespace ZeroEstimates.RectangleRepresentation

open ZeroEstimates.ThresholdIteration

theorem doubleLowerThreshold_mono {γ γ' e : ℝ} {om upperProfile : ℕ → ℝ} (hγ : γ ≤ γ') (hom : om ≤ upperProfile) :
    doubleLowerThreshold γ e om ≤ doubleLowerThreshold γ' e upperProfile := by
  intro i
  have hp : shiftedProfile2 γ om i ≤ shiftedProfile2 γ' upperProfile i := by
    unfold shiftedProfile2
    split_ifs
    · exact add_le_add (hom 0) (max_le_max hγ le_rfl)
    · exact hom _
  have hx : upperThreshold2 γ e om i ≤ upperThreshold2 γ' e upperProfile i := by
    unfold upperThreshold2
    exact max_le_max (by linarith [hom i]) le_rfl
  have hy : lowerThreshold2 e om i ≤ lowerThreshold2 e upperProfile i := by
    unfold lowerThreshold2
    exact max_le_max (by linarith [hom i, hom (i + 1)]) le_rfl
  show (upperThreshold2 γ e om i + lowerThreshold2 e om i) / 2 ≤ (upperThreshold2 γ' e upperProfile i + lowerThreshold2 e upperProfile i) / 2
  linarith

theorem doubleLowerThreshold_nonneg (γ e : ℝ) (om : ℕ → ℝ) : 0 ≤ doubleLowerThreshold γ e om := by
  intro i
  have h1 : 0 ≤ upperThreshold2 γ e om i := by unfold upperThreshold2; exact le_max_right _ _
  have h2 : 0 ≤ lowerThreshold2 e om i := by unfold lowerThreshold2; exact le_max_right _ _
  show 0 ≤ (upperThreshold2 γ e om i + lowerThreshold2 e om i) / 2
  linarith

theorem threshold_max_gain_zero (γ e : ℝ) (om : ℕ → ℝ) : doubleLowerThreshold (max γ 0) e om = doubleLowerThreshold γ e om := by
  have h : ∀ i, shiftedProfile2 (max γ 0) om i = shiftedProfile2 γ om i := by
    intro i
    unfold shiftedProfile2
    rw [max_eq_left (le_max_right γ 0)]
  funext i
  simp only [doubleLowerThreshold, upperThreshold2, h]

theorem doubleLowerThreshold_smul {τ : ℝ} (hτ : 0 < τ) (γ e : ℝ) (om : ℕ → ℝ) :
    doubleLowerThreshold (τ * γ) (τ * e) (τ • om) = τ • doubleLowerThreshold γ e om := by
  funext i
  have hm : ∀ x : ℝ, max (τ * x) 0 = τ * max x 0 := fun x => by
    rw [mul_max_of_nonneg _ _ hτ.le, mul_zero]
  have hp : shiftedProfile2 (τ * γ) (τ • om) i = τ * shiftedProfile2 γ om i := by
    unfold shiftedProfile2
    split_ifs
    · simp only [Pi.smul_apply, smul_eq_mul, hm, mul_add]
    · simp only [Pi.smul_apply, smul_eq_mul]
  have hx : upperThreshold2 (τ * γ) (τ * e) (τ • om) i = τ * upperThreshold2 γ e om i := by
    unfold upperThreshold2
    rw [hp, ← hm]
    congr 1
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  have hy : lowerThreshold2 (τ * e) (τ • om) i = τ * lowerThreshold2 e om i := by
    unfold lowerThreshold2
    rw [← hm]
    congr 1
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  simp only [doubleLowerThreshold, Pi.smul_apply, smul_eq_mul, hx, hy]
  ring

theorem threshold_preserves_difference_bounds {γ e : ℝ} {om : ℕ → ℝ} (h : ∀ i, 0 ≤ om i - om (i + 1) ∧ om i - om (i + 1) ≤ max γ 0)
    (i : ℕ) : 0 ≤ doubleLowerThreshold γ e om i - doubleLowerThreshold γ e om (i + 1) ∧
      doubleLowerThreshold γ e om i - doubleLowerThreshold γ e om (i + 1) ≤ max γ 0 := by
  have key : ∀ x y : ℝ, x ≤ y →
      0 ≤ max (y - e) 0 - max (x - e) 0 ∧ max (y - e) 0 - max (x - e) 0 ≤ y - x := by
    intro x y hxy
    constructor
    · have : max (x - e) 0 ≤ max (y - e) 0 := max_le_max (by linarith) le_rfl
      linarith
    · have h3 : max (y - e) 0 ≤ max (x - e) 0 + (y - x) := by
        apply max_le
        · have := le_max_left (x - e) 0
          linarith
        · have := le_max_right (x - e) 0
          linarith
      linarith
  have hShiftSuccEq : ∀ j, shiftedProfile2 γ om (j + 1) = om j := by
    intro j
    simp [shiftedProfile2]
  have hY : ∀ j, lowerThreshold2 e om j = upperThreshold2 γ e om (j + 1) := by
    intro j
    simp only [lowerThreshold2, upperThreshold2, hShiftSuccEq]
  have hThresholdMidpoint : ∀ j, doubleLowerThreshold γ e om j = (upperThreshold2 γ e om j + upperThreshold2 γ e om (j + 1)) / 2 := by
    intro j
    simp only [doubleLowerThreshold, hY]
  have hs : 0 ≤ (shiftedProfile2 γ om i + om i) - (shiftedProfile2 γ om (i + 2) + om (i + 2)) ∧
      (shiftedProfile2 γ om i + om i) - (shiftedProfile2 γ om (i + 2) + om (i + 2)) ≤ 4 * max γ 0 := by
    have p2 : shiftedProfile2 γ om (i + 2) = om (i + 1) := hShiftSuccEq (i + 1)
    have a : 0 ≤ om i - om (i + 1) ∧ om i - om (i + 1) ≤ max γ 0 := h i
    have b : 0 ≤ om (i + 1) - om (i + 2) ∧ om (i + 1) - om (i + 2) ≤ max γ 0 := h (i + 1)
    rw [p2]
    cases i with
    | zero =>
      have p0 : shiftedProfile2 γ om 0 = om 0 + max γ 0 := by simp [shiftedProfile2]
      rw [p0]
      constructor <;> linarith [a.1, a.2, b.1, b.2]
    | succ k =>
      have p1 : shiftedProfile2 γ om (k + 1) = om k := hShiftSuccEq k
      have c : 0 ≤ om k - om (k + 1) ∧ om k - om (k + 1) ≤ max γ 0 := h k
      rw [p1]
      constructor <;> linarith [a.1, a.2, b.1, b.2, c.1, c.2]
  obtain ⟨hs1, hSRight⟩ := hs
  have hTwoStepDiffBounds : 0 ≤ upperThreshold2 γ e om i - upperThreshold2 γ e om (i + 2) ∧
      upperThreshold2 γ e om i - upperThreshold2 γ e om (i + 2) ≤
        ((shiftedProfile2 γ om i + om i) - (shiftedProfile2 γ om (i + 2) + om (i + 2))) / 2 := by
    have := key ((shiftedProfile2 γ om (i + 2) + om (i + 2)) / 2) ((shiftedProfile2 γ om i + om i) / 2) (by linarith)
    simp only [upperThreshold2]
    constructor <;> linarith [this.1, this.2]
  have t1 := hThresholdMidpoint i
  have t2 : doubleLowerThreshold γ e om (i + 1) = (upperThreshold2 γ e om (i + 1) + upperThreshold2 γ e om (i + 2)) / 2 := hThresholdMidpoint (i + 1)
  rw [t1, t2]
  constructor <;> linarith [hTwoStepDiffBounds.1, hTwoStepDiffBounds.2]

end ZeroEstimates.RectangleRepresentation
