import RationalAbc.Lifts.MetricCone
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Basic.NNReal.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sample selection for the lift family

Reading edition of Alpöge–Anonymous–Claude, MIT Project 11, `P.M50694`,
lines 12–166.

Each slot selects one coordinate from a separate block. Replacing one
selection changes the evaluation by at most the sum of the two slot norms.
Averaging over all selections gives a selection with the required
mean-square approximation bound.

`SlotModel` records the geometric and algebraic properties of the external
slot construction. The coordinate injection, deletion argument, pairing
estimate, finite averaging argument and final normalization are proved here.
-/

open scoped NNReal BigOperators
open Finset

noncomputable section

namespace RationalAbcReading.Lifts

open MetricCone

variable {k m : ℕ}

-- Project 11 · P.M50694 · line 51
/-- Select one positive coordinate from each of the `k` blocks of size `m`. -/
def sampleCoord (σ : Fin k → Fin m) (a : Fin k) : ℕ :=
  (finProdFinEquiv (a, σ a) : ℕ) + 1

-- Project 11 · P.M50694 · lines 53–54
/-- Different slots select different coordinates. -/
theorem sampleCoord_injective (σ : Fin k → Fin m) :
    Function.Injective (sampleCoord σ) := by
  intro a b h
  have he :
      finProdFinEquiv (a, σ a) = finProdFinEquiv (b, σ b) :=
    Fin.ext (Nat.succ.inj h)
  exact (Prod.mk.inj (finProdFinEquiv.injective he)).1

-- Project 11 · P.M50694 · lines 56–57
/-- Every selected coordinate belongs to the inclusive interval `[1, k * m]`. -/
theorem sampleCoord_bounds (σ : Fin k → Fin m) (a : Fin k) :
    1 ≤ sampleCoord σ a ∧ sampleCoord σ a ≤ k * m :=
  ⟨Nat.le_add_left 1 _, (finProdFinEquiv (a, σ a)).2⟩

-- Project 11 · P.M50694 · lines 59–61
/-- Updating a slot selects the specified coordinate in its block. -/
theorem sampleCoord_update_self (σ : Fin k → Fin m) (b : Fin k) (i : Fin m) :
    sampleCoord (Function.update σ b i) b =
      (finProdFinEquiv (b, i) : ℕ) + 1 := by
  simp [sampleCoord]

-- Project 11 · P.M50694 · lines 63–65
/-- Updating one slot leaves every other selected coordinate unchanged. -/
theorem sampleCoord_update_ne (σ : Fin k → Fin m) {a b : Fin k}
    (h : a ≠ b) (i : Fin m) :
    sampleCoord (Function.update σ b i) a = sampleCoord σ a := by
  simp [sampleCoord, Function.update_of_ne h]

section SlotGeometry

variable {K X : Type*} [Field K] [MetricSpace X] [MetricCone X]
variable {integral : X → ℕ → Prop}

/-- Slot data with determinant-one matrices, distinct first-row directions,
cone points and integral radii. -/
structure SampleSlots (K X : Type*) [Field K]
    (integral : X → ℕ → Prop) (k : ℕ) where
  g : Fin k → Matrix (Fin 2) (Fin 2) K
  det : ∀ a, (g a).det = 1
  separated : ∀ a b, a ≠ b →
    g a 0 0 * g b 0 1 ≠ g b 0 0 * g a 0 1
  z : Fin k → X
  R : Fin k → ℕ
  valid : ∀ a, integral (z a) (R a)

/-- External slot construction used in Project 11, lines 12–48 and 69–91.

The fixed-matrix estimate controls simultaneous changes of cone points.
The deletion law identifies an evaluation with its restriction when the
omitted point is zero. The last three fields express the energy balance
and the local evaluation estimate. -/
structure SlotModel (K X : Type*) [Field K] [MetricSpace X] [MetricCone X]
    (integral : X → ℕ → Prop) where
  integral_zero : integral 0 0
  eval : {n : ℕ} → SampleSlots K X integral n → K × K → X
  energy : {n : ℕ} → SampleSlots K X integral n → ℝ
  energy_eq : ∀ {n : ℕ} (D : SampleSlots K X integral n)
    (p : K × K), p ≠ 0 → energy D = coneNorm (eval D p) ^ 2
  fixed_matrices : ∀ [Infinite K] {n : ℕ} (D E : SampleSlots K X integral n),
    D.g = E.g → ∀ p : K × K, p ≠ 0 →
      dist (eval D p) (eval E p) ≤ ∑ a, dist (D.z a) (E.z a)
  delete_zero : ∀ [Infinite K] {n : ℕ} (D : SampleSlots K X integral n)
    (E : SampleSlots K X integral (n + 1)) (b : Fin (n + 1)),
    (∀ a, E.g (b.succAbove a) = D.g a) →
    (∀ a, E.z (b.succAbove a) = D.z a) →
    E.z b = 0 → ∀ p : K × K, p ≠ 0 → eval E p = eval D p
  contribution : {n : ℕ} → SampleSlots K X integral n → Fin n → ℝ
  degree : {n : ℕ} → SampleSlots K X integral n → ℝ
  degree_nonneg : ∀ {n : ℕ} (D : SampleSlots K X integral n), 0 ≤ degree D
  energy_balance : ∀ {n : ℕ} (D : SampleSlots K X integral n),
    energy D + degree D = ∑ a, contribution D a
  contribution_le : ∀ {n : ℕ} (D : SampleSlots K X integral n) (a : Fin n),
    contribution D a ≤
      coneInner (D.z a) (eval D (-(D.g a 0 1), D.g a 0 0))

-- Project 11 · P.M50694 · lines 12–48
/-- Replacing one slot costs at most the sum of its old and new norms.

Set the point and radius of that slot to zero in both families. The two
resulting evaluations agree with the same family of one fewer slot. -/
theorem dist_replace_slot_le [Infinite K]
    (model : SlotModel K X integral)
    (D D' : SampleSlots K X integral k) (b : Fin k)
    (hg : ∀ a ≠ b, D.g a = D'.g a)
    (hz : ∀ a ≠ b, D.z a = D'.z a)
    {p : K × K} (hp : p ≠ 0) :
    dist (model.eval D p) (model.eval D' p) ≤
      coneNorm (D.z b) + coneNorm (D'.z b) := by
  classical
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := by
    exact ⟨k - 1, by have h := b.isLt; omega⟩
  let drop : SampleSlots K X integral (j + 1) →
      SampleSlots K X integral (j + 1) := fun E =>
    { E with
      z := Function.update E.z b 0
      R := Function.update E.R b 0
      valid := fun a => by
        by_cases h : a = b
        · subst a
          simpa using model.integral_zero
        · simpa [Function.update_of_ne h] using E.valid a }
  let reduced : SampleSlots K X integral j :=
    { g := D.g ∘ b.succAbove
      det := fun a => D.det _
      separated := fun a c h =>
        D.separated _ _ (b.succAbove_right_injective.ne h)
      z := D.z ∘ b.succAbove
      R := D.R ∘ b.succAbove
      valid := fun a => D.valid _ }
  have drop_bound : ∀ E : SampleSlots K X integral (j + 1),
      dist (model.eval E p) (model.eval (drop E) p) ≤ coneNorm (E.z b) := by
    intro E
    refine (model.fixed_matrices E (drop E) rfl p hp).trans_eq ?_
    rw [Finset.sum_eq_single b
      (fun a _ ha => by simp [drop, Function.update_of_ne ha])
      (by simp)]
    simp [drop, coneNorm]
  have drop_eq : ∀ E : SampleSlots K X integral (j + 1),
      (∀ a ≠ b, E.g a = D.g a) →
      (∀ a ≠ b, E.z a = D.z a) →
      model.eval (drop E) p = model.eval reduced p := by
    intro E hE hZ
    refine model.delete_zero reduced (drop E) b ?_ ?_ ?_ p hp
    · intro a
      simpa [drop, reduced] using hE _ (b.succAbove_ne a)
    · intro a
      simpa [drop, reduced, Function.update_of_ne (b.succAbove_ne a)]
        using hZ _ (b.succAbove_ne a)
    · simp [drop]
  have left_eq := drop_eq D (fun _ _ => rfl) (fun _ _ => rfl)
  have right_eq := drop_eq D' (fun a ha => (hg a ha).symm)
    (fun a ha => (hz a ha).symm)
  have left_bound := drop_bound D
  have right_bound := drop_bound D'
  rw [left_eq] at left_bound
  rw [right_eq] at right_bound
  exact (dist_triangle_right (model.eval D p) (model.eval D' p)
    (model.eval reduced p)).trans (add_le_add left_bound right_bound)

-- Project 11 · P.M50694 · lines 69–76
/-- The determinant-one translation matrix associated with a coordinate. -/
def sampleMatrix (K : Type*) [Field K] (x : ℕ) :
    Matrix (Fin 2) (Fin 2) K :=
  !![1, -(x : K); 0, 1]

-- Project 11 · P.M50694 · lines 69–76
/-- Construct the family associated with an injective coordinate map.
All slots have the same integral radius. -/
def sampleSlots [CharZero K] (z : ℕ → X) {R : ℕ}
    (hz : ∀ s, integral (z s) R)
    (x : Fin k → ℕ) (hx : Function.Injective x) :
    SampleSlots K X integral k where
  g a := sampleMatrix K (x a)
  det a := by simp [sampleMatrix, Matrix.det_fin_two]
  separated a b h := by
    simp [sampleMatrix, (hx.ne h).symm]
  z a := z (x a)
  R _ := R
  valid a := hz _

-- Project 11 · P.M50694 · lines 78–91
/-- Bound the energy by the sum of pairings at the selected coordinates. -/
theorem sample_energy_le [CharZero K]
    (model : SlotModel K X integral)
    (z : ℕ → X) {R : ℕ} (hz : ∀ s, integral (z s) R)
    (x : Fin k → ℕ) (hx : Function.Injective x) :
    model.energy (sampleSlots (K := K) z hz x hx) ≤
      ∑ a, coneInner (z (x a))
        (model.eval (sampleSlots (K := K) z hz x hx) ((x a : K), 1)) := by
  let D := sampleSlots (K := K) z hz x hx
  have local_bound : ∀ a, model.contribution D a ≤
      coneInner (z (x a)) (model.eval D ((x a : K), 1)) := by
    intro a
    have h := model.contribution_le D a
    have e : (-(D.g a 0 1), D.g a 0 0) = ((x a : K), 1) := by
      simp [D, sampleSlots, sampleMatrix]
    rw [e] at h
    exact h
  have total := Finset.sum_le_sum
    (fun a (_ : a ∈ Finset.univ) => local_bound a)
  rw [← model.energy_balance D] at total
  exact (le_add_of_nonneg_right (model.degree_nonneg D)).trans total

end SlotGeometry

section PairingEstimates

variable {X : Type*} [MetricSpace X] [MetricCone X] [HadamardSpace X]

private theorem sample_pairing_comm (x y : X) :
    coneInner x y = coneInner y x := by
  unfold coneInner
  rw [dist_comm x y]
  ring

private theorem sample_pairing_self (x : X) :
    coneInner x x = coneNorm x ^ 2 := by
  unfold coneInner
  rw [dist_self]
  ring

private theorem sample_pairing_smul_right (x y : X) (t : ℝ≥0) :
    coneInner x (t • y) = (t : ℝ) * coneInner x y := by
  rw [sample_pairing_comm x (t • y), coneInner_smul_left,
    sample_pairing_comm y x]

private theorem sample_norm_smul (t : ℝ≥0) (x : X) :
    coneNorm (t • x) = (t : ℝ) * coneNorm x := by
  have hs : coneNorm (t • x) ^ 2 = ((t : ℝ) * coneNorm x) ^ 2 := by
    calc
      _ = coneInner (t • x) (t • x) := (sample_pairing_self _).symm
      _ = ((t : ℝ) * coneNorm x) ^ 2 := by
        rw [coneInner_smul_left, sample_pairing_smul_right,
          sample_pairing_self]
        ring
  have h₁ : 0 ≤ coneNorm (t • x) := dist_nonneg
  have h₂ : 0 ≤ (t : ℝ) * coneNorm x :=
    mul_nonneg t.property dist_nonneg
  have hfactor :
      (coneNorm (t • x) - (t : ℝ) * coneNorm x) *
        (coneNorm (t • x) + (t : ℝ) * coneNorm x) = 0 := by
    nlinarith only [hs]
  rcases mul_eq_zero.mp hfactor with h | h
  · exact sub_eq_zero.mp h
  · linarith

-- Project 11 · P.M50694 · lines 115–124
/-- The polar pairing is Lipschitz in its second argument.

Apply the metric triangle inequality to a large radial multiple of the
first argument. The terms independent of the radial parameter disappear
from the resulting linear bound. -/
private theorem sample_pairing_sub_le (x y z : X) :
    coneInner x y - coneInner x z ≤ coneNorm x * dist y z := by
  let excess := coneInner x y - coneInner x z - coneNorm x * dist y z
  let C := coneNorm y ^ 2 - coneNorm z ^ 2 +
    dist y z * (coneNorm z + coneNorm y)
  have scaled : ∀ t : ℝ≥0, (t : ℝ) * (2 * excess) ≤ C := by
    intro t
    have hdiff :
        dist (t • x) z - dist (t • x) y ≤ dist y z := by
      linarith [dist_triangle (t • x) y z]
    have hsum :
        dist (t • x) z + dist (t • x) y ≤
          2 * ((t : ℝ) * coneNorm x) + coneNorm z + coneNorm y := by
      have hz := dist_triangle_right (t • x) z 0
      have hy := dist_triangle_right (t • x) y 0
      change dist (t • x) z ≤ coneNorm (t • x) + coneNorm z at hz
      change dist (t • x) y ≤ coneNorm (t • x) + coneNorm y at hy
      rw [sample_norm_smul] at hz hy
      linarith
    have product := mul_le_mul_of_nonneg_right hdiff
      (add_nonneg (dist_nonneg (x := t • x) (y := z))
        (dist_nonneg (x := t • x) (y := y)))
    have upper := mul_le_mul_of_nonneg_left hsum
      (dist_nonneg (x := y) (y := z))
    have squares :
        dist (t • x) z ^ 2 - dist (t • x) y ^ 2 ≤
          dist y z * (2 * ((t : ℝ) * coneNorm x) + coneNorm z + coneNorm y) := by
      nlinarith only [product, upper]
    rw [dist_sq_eq (t • x) z, dist_sq_eq (t • x) y,
      coneInner_smul_left, coneInner_smul_left] at squares
    dsimp [excess, C]
    nlinarith only [squares]
  have hC : 0 ≤ C := by simpa using scaled 0
  by_contra h
  have hexcess : 0 < excess := sub_pos.mpr (not_le.mp h)
  have hpositive : 0 < 2 * excess := by linarith
  have hlarge : (C + 1) / (2 * excess) * (2 * excess) ≤ C :=
    scaled ⟨(C + 1) / (2 * excess),
      div_nonneg (by linarith) hpositive.le⟩
  have hcancel :
      (C + 1) / (2 * excess) * (2 * excess) = C + 1 := by
    exact (div_eq_iff hpositive.ne').mp rfl |>.symm
  rw [hcancel] at hlarge
  linarith

end PairingEstimates

section FiniteAveraging

-- Project 11 · P.M50694 · lines 132–134
/-- Resampling one coordinate preserves the uniform average.

Exchange that coordinate with an independent uniform index. The exchange
is an involution on the product of the two finite spaces. -/
private theorem expect_update_sample [NeZero m]
    (f : (Fin k → Fin m) → ℝ) (b : Fin k) :
    (𝔼 σ : Fin k → Fin m, 𝔼 i : Fin m, f (Function.update σ b i)) =
      𝔼 σ : Fin k → Fin m, f σ := by
  classical
  let exchange : ((Fin k → Fin m) × Fin m) → ((Fin k → Fin m) × Fin m) :=
    fun p => (Function.update p.1 b p.2, p.1 b)
  have involutive : Function.Involutive exchange := by
    rintro ⟨σ, i⟩
    apply Prod.ext
    · funext a
      by_cases h : a = b
      · subst a
        simp [exchange]
      · simp [exchange, Function.update_of_ne h]
    · simp [exchange]
  let equivalence : ((Fin k → Fin m) × Fin m) ≃ ((Fin k → Fin m) × Fin m) :=
    { toFun := exchange
      invFun := exchange
      left_inv := involutive
      right_inv := involutive }
  have h := Fintype.expect_equiv equivalence
    (fun p => f (Function.update p.1 b p.2))
    (fun p => f p.1) (fun _ => rfl)
  simpa only [← univ_product_univ, expect_product, Fintype.expect_const] using h

-- Project 11 · P.M50694 · lines 93–98
/-- Convert the energy and pairing estimate into the normalized
mean-square distance estimate. The error coefficient is exactly `4`. -/
theorem sample_normalization_le {k G E r : ℝ} (hk : 0 < k)
    (h : G - k * E ≤ k * (2 * r ^ 2)) :
    r ^ 2 + k⁻¹ ^ 2 * G - 2 * k⁻¹ * E ≤
      r ^ 2 - k⁻¹ ^ 2 * G + 4 * r ^ 2 * k⁻¹ := by
  have hscaled := mul_le_mul_of_nonneg_left h (sq_nonneg k⁻¹)
  have e₁ : k⁻¹ ^ 2 * (G - k * E) =
      k⁻¹ ^ 2 * G - k⁻¹ * E := by
    field_simp
  have e₂ : k⁻¹ ^ 2 * (k * (2 * r ^ 2)) =
      2 * r ^ 2 * k⁻¹ := by
    field_simp
  linarith

-- Project 11 · P.M50694 · lines 125–150
/-- Average the change from replacing each slot separately.

The resampling identity cancels the difference between the original
and resampled selected sums. The remaining cost is at most `2 * r ^ 2`
per slot. A finite pigeonhole argument selects one configuration. -/
private theorem exists_sample_configuration (hk : 0 < k) (hm : 0 < m)
    (G : (Fin k → Fin m) → ℝ)
    (f : Fin k → (Fin k → Fin m) → ℝ)
    (q : (Fin k → Fin m) → Fin k → Fin m → ℝ)
    (score : (Fin k → Fin m) → ℕ → ℝ)
    (r : ℝ)
    (degree_bound : ∀ σ, G σ ≤ ∑ b, f b σ)
    (move : ∀ σ b i, f b (Function.update σ b i) - q σ b i ≤ 2 * r ^ 2)
    (score_eq : ∀ σ b i,
      q σ b i = score σ (sampleCoord (Function.update σ b i) b)) :
    ∃ σ, G σ - (k : ℝ) *
        (𝔼 s : Fin (k * m), score σ ((s : ℕ) + 1)) ≤
      (k : ℝ) * (2 * r ^ 2) := by
  classical
  letI : NeZero k := ⟨hk.ne'⟩
  letI : NeZero m := ⟨hm.ne'⟩
  have average : ∀ σ, (k : ℝ) *
      (𝔼 s : Fin (k * m), score σ ((s : ℕ) + 1)) =
      ∑ b, 𝔼 i, q σ b i := by
    intro σ
    rw [← Fintype.expect_equiv finProdFinEquiv
      (fun p : Fin k × Fin m =>
        score σ ((finProdFinEquiv p : ℕ) + 1))
      (fun s : Fin (k * m) => score σ ((s : ℕ) + 1))
      (fun _ => rfl), ← univ_product_univ, expect_product]
    have h := Fintype.card_mul_expect (fun b : Fin k => 𝔼 i, q σ b i)
    rw [Fintype.card_fin] at h
    rw [← h]
    simp only [score_eq, sampleCoord_update_self]
  have swap :
      (𝔼 σ, ∑ b, 𝔼 i, f b (Function.update σ b i)) =
        𝔼 σ, ∑ b, f b σ := by
    rw [expect_sum_comm, expect_sum_comm]
    exact Finset.sum_congr rfl fun b _ => expect_update_sample (f b) b
  have bound : ∀ σ,
      (∑ b, 𝔼 i, f b (Function.update σ b i)) -
        (∑ b, 𝔼 i, q σ b i) ≤ (k : ℝ) * (2 * r ^ 2) := by
    intro σ
    rw [← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ _b : Fin k, 2 * r ^ 2 := by
        apply Finset.sum_le_sum
        intro b _
        rw [← expect_sub_distrib]
        exact expect_le univ_nonempty fun i _ => move σ b i
      _ = (k : ℝ) * (2 * r ^ 2) := by simp
  have mean :
      (𝔼 σ, (G σ - (k : ℝ) *
        (𝔼 s : Fin (k * m), score σ ((s : ℕ) + 1)))) ≤
        (k : ℝ) * (2 * r ^ 2) := by
    have comparison :
        (𝔼 σ, (G σ - (k : ℝ) *
          (𝔼 s : Fin (k * m), score σ ((s : ℕ) + 1)))) ≤
        𝔼 σ, (((∑ b, f b σ) -
          (∑ b, 𝔼 i, f b (Function.update σ b i))) +
          ((∑ b, 𝔼 i, f b (Function.update σ b i)) -
          (∑ b, 𝔼 i, q σ b i))) := by
      apply expect_le_expect
      intro σ _
      rw [average]
      linarith [degree_bound σ]
    have cancellation :
        (𝔼 σ, ((∑ b, f b σ) -
          (∑ b, 𝔼 i, f b (Function.update σ b i)))) = 0 := by
      rw [expect_sub_distrib, swap, sub_self]
    rw [expect_add_distrib, cancellation, zero_add] at comparison
    exact comparison.trans (expect_le univ_nonempty fun σ _ => bound σ)
  obtain ⟨σ, _, hσ⟩ := exists_le_of_expect_le univ_nonempty mean
  exact ⟨σ, hσ⟩

end FiniteAveraging

section SampleSelection

variable {K X : Type*} [Field K] [CharZero K]
variable [MetricSpace X] [MetricCone X] [HadamardSpace X]
variable {integral : X → ℕ → Prop}

/-- A coordinate paired with `1` is a nonzero evaluation point. -/
private theorem sample_point_ne_zero (x : K) : (x, (1 : K)) ≠ 0 := by
  intro h
  have h₁ : (1 : K) = 0 := congrArg Prod.snd h
  exact one_ne_zero h₁

-- Project 11 · P.M50694 · lines 102–166
/-- Choose one coordinate from each block and construct its slot family.

The selected coordinates are distinct and lie between `1` and `k * m`.
Each slot has the prescribed translation matrix, cone point and radius.

The mean squared distance from the normalized evaluation is at most
`r ^ 2` minus its squared norm at `(0, 1)`, plus `4 * r ^ 2 / k`. -/
theorem choose_samples (model : SlotModel K X integral)
    {k m R : ℕ} (z : ℕ → X) (r : ℝ)
    (hk : 0 < k) (hm : 0 < m)
    (hz : ∀ s, integral (z s) R)
    (hr : ∀ s, coneNorm (z s) = r) :
    ∃ (x : Fin k → ℕ) (D : SampleSlots K X integral k),
      (∀ a, 1 ≤ x a ∧ x a ≤ k * m) ∧
      (∀ a, D.g a = sampleMatrix K (x a)) ∧
      (∀ a, D.z a = z (x a)) ∧
      (∀ a, D.R a = R) ∧
      (𝔼 s : Fin (k * m),
        dist (z ((s : ℕ) + 1))
          ((k : ℝ≥0)⁻¹ •
            model.eval D ((((s : ℕ) + 1 : ℕ) : K), 1)) ^ 2) ≤
        r ^ 2 - coneNorm ((k : ℝ≥0)⁻¹ • model.eval D (0, 1)) ^ 2 +
          4 * r ^ 2 / (k : ℝ) := by
  classical
  letI : Infinite K :=
    Infinite.of_injective (fun n : ℕ => (n : K))
      (fun _ _ h => Nat.cast_injective h)
  letI : NeZero k := ⟨hk.ne'⟩
  letI : NeZero m := ⟨hm.ne'⟩
  let D : (Fin k → Fin m) → SampleSlots K X integral k :=
    fun σ => sampleSlots (K := K) z hz (sampleCoord σ)
      (sampleCoord_injective σ)
  let h : (Fin k → Fin m) → ℕ → X :=
    fun σ x => model.eval (D σ) ((x : K), 1)
  let G : (Fin k → Fin m) → ℝ :=
    fun σ => model.energy (D σ)
  let score : (Fin k → Fin m) → ℕ → ℝ :=
    fun σ x => coneInner (z x) (h σ x)
  let f : Fin k → (Fin k → Fin m) → ℝ :=
    fun b σ => score σ (sampleCoord σ b)
  let q : (Fin k → Fin m) → Fin k → Fin m → ℝ :=
    fun σ b i => score σ (sampleCoord (Function.update σ b i) b)
  have r_nonneg : 0 ≤ r := by
    rw [← hr 0]
    exact dist_nonneg
  have degree_bound : ∀ σ, G σ ≤ ∑ b, f b σ := by
    intro σ
    exact sample_energy_le model z hz (sampleCoord σ)
      (sampleCoord_injective σ)
  -- Project 11 · P.M50694 · lines 115–124
  have move : ∀ σ b i,
      f b (Function.update σ b i) - q σ b i ≤ 2 * r ^ 2 := by
    intro σ b i
    let τ := Function.update σ b i
    let x := sampleCoord τ b
    change coneInner (z x) (h τ x) - coneInner (z x) (h σ x) ≤ 2 * r ^ 2
    refine (sample_pairing_sub_le (z x) (h τ x) (h σ x)).trans ?_
    have perturbation : dist (h τ x) (h σ x) ≤ r + r := by
      have replace := dist_replace_slot_le (K := K) (X := X)
        (integral := integral) (k := k) (p := ((x : K), 1))
        model (D τ) (D σ) b
        (fun a ha => by
          simp [D, τ, sampleSlots, sampleCoord_update_ne σ ha])
        (fun a ha => by
          simp [D, τ, sampleSlots, sampleCoord_update_ne σ ha])
        (sample_point_ne_zero (x : K))
      change dist (h τ x) (h σ x) ≤
        coneNorm (z (sampleCoord τ b)) + coneNorm (z (sampleCoord σ b))
        at replace
      rw [hr, hr] at replace
      exact replace
    rw [hr]
    nlinarith [mul_le_mul_of_nonneg_left perturbation r_nonneg]
  -- Project 11 · P.M50694 · lines 125–150
  obtain ⟨σ, hσ⟩ := exists_sample_configuration hk hm G f q score r
    degree_bound move (fun _ _ _ => rfl)
  refine ⟨sampleCoord σ, D σ, sampleCoord_bounds σ,
    fun _ => rfl, fun _ => rfl, fun _ => rfl, ?_⟩
  -- Project 11 · P.M50694 · lines 152–157
  have norm : ∀ x : ℕ, coneNorm (h σ x) ^ 2 = G σ := by
    intro x
    exact (model.energy_eq (D σ) ((x : K), 1)
      (sample_point_ne_zero (x : K))).symm
  have term : ∀ s : Fin (k * m),
      dist (z ((s : ℕ) + 1))
        ((k : ℝ≥0)⁻¹ • h σ ((s : ℕ) + 1)) ^ 2 =
      r ^ 2 + (k : ℝ)⁻¹ ^ 2 * G σ -
        2 * (k : ℝ)⁻¹ * score σ ((s : ℕ) + 1) := by
    intro s
    dsimp only [score]
    rw [dist_sq_eq, sample_norm_smul, sample_pairing_smul_right,
      hr, mul_pow, norm]
    push_cast
    ring
  -- Project 11 · P.M50694 · lines 158–161
  have zero_norm :
      coneNorm ((k : ℝ≥0)⁻¹ • model.eval (D σ) (0, 1)) ^ 2 =
        (k : ℝ)⁻¹ ^ 2 * G σ := by
    rw [sample_norm_smul, mul_pow,
      ← model.energy_eq (D σ) (0, 1) (sample_point_ne_zero (0 : K))]
    push_cast
    rfl
  -- Project 11 · P.M50694 · lines 162–166
  letI : NeZero (k * m) := ⟨Nat.mul_ne_zero hk.ne' hm.ne'⟩
  change (𝔼 s : Fin (k * m),
    dist (z ((s : ℕ) + 1))
      ((k : ℝ≥0)⁻¹ • h σ ((s : ℕ) + 1)) ^ 2) ≤ _
  rw [expect_congr rfl fun s _ => term s, zero_norm,
    expect_sub_distrib, expect_add_distrib, ← mul_expect,
    ← mul_expect, Fintype.expect_const, Fintype.expect_const,
    div_eq_mul_inv]
  exact sample_normalization_le (by exact_mod_cast hk) hσ

end SampleSelection

end RationalAbcReading.Lifts
