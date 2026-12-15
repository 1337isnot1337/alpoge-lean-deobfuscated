import RationalAbc.Lifts.MetricCone
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Data.Rat.Floor
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Tactic

/-!
# Test families in a Hadamard metric cone

Reading edition of Alpöge–Anonymous–Claude, MIT Project 11.

* `P.M46390`, lines 12–49. Finite point assignments on `OnePoint K`.
* `P.M46390`, lines 51–73. Separation of shifts and slots in characteristic `p`.
* `P.M54950`, lines 21, 24, 29–34, 39–41 and 50–53. Numerical parameters,
  approximation hypotheses and the test-family conclusion.
* `P.M46390`, lines 75–167. Construction and polar-pairing estimate.

The field, combination operator, zero-coordinate map and combination laws
are explicit parameters. The disjoint-support pairing law uses the
specialization with zero auxiliary assignment from `P.M46390`, lines 143–150.

The two real parameters `lower` and `upper` represent the arithmetic scale
values in `P.M54950`, line 24. The sample count is written directly as
`⌈t ^ 7⌉₊` to avoid a duplicate declaration in `SumDefect`.
-/

open scoped NNReal BigOperators

noncomputable section

namespace RationalAbcReading.Lifts

open MetricCone

section PointAssignments

variable {K : Type*} [Field K]
variable {X : Type*} [Zero X]
variable {k : ℕ} {c : Fin k → ℤ}

-- MIT Project 11 · P.M46390 · lines 15–17
open Classical in
/-- The finite set of points specified by the integer indices `c`. -/
def supportImage (K : Type*) [Field K] (c : Fin k → ℤ) :
    Finset (OnePoint K) :=
  Finset.univ.image fun i => ((c i : K) : OnePoint K)

-- MIT Project 11 · P.M46390 · lines 19–21
open Classical in
/-- Assign `z i` to the point indexed by `c i`. Assign zero elsewhere. -/
def extendByZero (c : Fin k → ℤ) (z : Fin k → X) (x : OnePoint K) : X :=
  if h : ∃ i, ((c i : K) : OnePoint K) = x then z h.choose else 0

-- MIT Project 11 · P.M46390 · lines 23–24
/-- Evaluate a finite combination at an integer point. -/
def indexedCombination
    (comb : Finset (OnePoint K) → (OnePoint K → X) → OnePoint K → X)
    (c : Fin k → ℤ) (z : Fin k → X) (σ : ℤ) : X :=
  comb (supportImage K c) (extendByZero c z) ((σ : K) : OnePoint K)

-- MIT Project 11 · P.M46390 · lines 23–24
theorem indexedCombination_apply
    (comb : Finset (OnePoint K) → (OnePoint K → X) → OnePoint K → X)
    (z : Fin k → X) (σ : ℤ) :
    indexedCombination comb c z σ =
      comb (supportImage K c) (extendByZero c z) ((σ : K) : OnePoint K) :=
  rfl

-- MIT Project 11 · P.M46390 · lines 26–31
/-- Extension by zero preserves a vanishing coordinate. -/
theorem extendByZero_coordinate_eq_zero
    {A : Type*} [Zero A] {coordinate : X → A}
    (hzero : coordinate 0 = 0)
    {z : Fin k → X} (hz : ∀ i, coordinate (z i) = 0)
    (x : OnePoint K) :
    coordinate (extendByZero c z x) = 0 := by
  classical
  unfold extendByZero
  split_ifs
  · exact hz _
  · exact hzero

variable (hc : Function.Injective fun i => (c i : K))

include hc

-- MIT Project 11 · P.M46390 · lines 33–38
/-- Injectivity ensures that extension recovers each prescribed value. -/
theorem extendByZero_apply (z : Fin k → X) (i : Fin k) :
    extendByZero c z ((c i : K) : OnePoint K) = z i := by
  classical
  have h : ∃ j, ((c j : K) : OnePoint K) = ((c i : K) : OnePoint K) :=
    ⟨i, rfl⟩
  rw [extendByZero, dite_eq_left h, hc (OnePoint.coe_injective h.choose_spec)]

-- MIT Project 11 · P.M46390 · lines 40–43
/-- Rewrite a sum over the support as a sum over its indices. -/
theorem sum_supportImage {A : Type*} [AddCommMonoid A]
    (f : OnePoint K → A) :
    ∑ x ∈ supportImage K c, f x = ∑ i, f ((c i : K) : OnePoint K) := by
  classical
  exact Finset.sum_image fun _ _ _ _ e => hc (OnePoint.coe_injective e)

-- MIT Project 11 · P.M46390 · lines 45–48
/-- An injective assignment has exactly `k` support points. -/
theorem card_supportImage : (supportImage K c).card = k := by
  classical
  rw [supportImage,
    Finset.card_image_of_injective _ fun _ _ e => hc (OnePoint.coe_injective e),
    Finset.card_univ, Fintype.card_fin]

end PointAssignments

section IndexSeparation

-- MIT Project 11 · P.M46390 · lines 51–60
/-- Two increasing integers with difference less than the characteristic
have distinct images in the ring. -/
theorem intCast_ne_of_sub_lt_charP
    {K : Type*} [Ring K] {p : ℕ} [CharP K p]
    {a b : ℤ} (h0 : a < b) (hp : b - a < p) :
    (a : K) ≠ b := by
  intro e
  have h : ((b - a : ℤ) : K) = 0 := by
    rw [Int.cast_sub, e, sub_self]
  rw [CharP.intCast_eq_zero_iff K p] at h
  obtain ⟨m, hm⟩ := h
  rcases lt_trichotomy m 0 with hm0 | rfl | hm0
  · nlinarith
  · omega
  · nlinarith

-- MIT Project 11 · P.M46390 · lines 62–73
/-- The slots have integer indices `0, -1, …, -(k - 1)`. -/
def testSlotIndex (k : ℕ) (i : Fin k) : ℤ :=
  -((i : ℕ) : ℤ)

-- MIT Project 11 · P.M46390 · lines 62–73
/-- The positive shifts and nonpositive slots are separately injective
and mutually disjoint after reduction to characteristic `p`. -/
theorem disjoint_shift_slot_indices
    (K : Type*) [Field K] {p k h : ℕ} [CharP K p]
    (hp : h + 1 + k < p) :
    (Function.Injective fun i : Fin k =>
      ((((i : ℕ) : ℤ) + 1 : ℤ) : K)) ∧
    (Function.Injective fun j : Fin (h + 2) =>
      ((testSlotIndex (h + 2) j : ℤ) : K)) ∧
    ∀ (i : Fin k) (j : Fin (h + 2)),
      ((((i : ℕ) : ℤ) + 1 : ℤ) : K) ≠
        ((testSlotIndex (h + 2) j : ℤ) : K) := by
  refine ⟨fun i j e => ?_, fun i j e => ?_, fun i j e => ?_⟩
  · rcases lt_trichotomy (i : ℕ) j with hij | hij | hij
    · exact absurd e
        (intCast_ne_of_sub_lt_charP (p := p) (by omega) (by omega))
    · exact Fin.ext hij
    · exact absurd e.symm
        (intCast_ne_of_sub_lt_charP (p := p) (by omega) (by omega))
  · simp only [testSlotIndex] at e
    rcases lt_trichotomy (i : ℕ) j with hij | hij | hij
    · exact absurd e.symm
        (intCast_ne_of_sub_lt_charP (p := p) (by omega) (by omega))
    · exact Fin.ext hij
    · exact absurd e
        (intCast_ne_of_sub_lt_charP (p := p) (by omega) (by omega))
  · refine intCast_ne_of_sub_lt_charP (p := p) ?_ ?_ e.symm
    · simp only [testSlotIndex]
      omega
    · simp only [testSlotIndex]
      omega

end IndexSeparation

section TestFamilyGeometry

variable {X : Type*} [MetricSpace X] [MetricCone X] [HadamardSpace X]

-- MIT Project 11 · P.M46390 · lines 108–116, 154–155
/-- Symmetry moves radial homogeneity to the second argument. -/
private theorem testFamily_inner_smul_right (x y : X) (a : ℝ≥0) :
    coneInner x (a • y) = (a : ℝ) * coneInner x y := by
  have symmetry : ∀ u z : X, coneInner u z = coneInner z u := by
    intro u z
    unfold coneInner
    rw [dist_comm u z]
    ring
  rw [symmetry x (a • y), coneInner_smul_left, symmetry y x]

-- MIT Project 11 · P.M46390 · lines 108–116
/-- The polar pairing of a point with itself is its squared radial norm. -/
private theorem testFamily_inner_self (x : X) :
    coneInner x x = coneNorm x ^ 2 := by
  unfold coneInner
  rw [dist_self]
  ring

-- MIT Project 11 · P.M46390 · line 108
/-- Radial homogeneity of the norm follows from the polar pairing. -/
private theorem testFamily_norm_smul (a : ℝ≥0) (x : X) :
    coneNorm (a • x) = (a : ℝ) * coneNorm x := by
  have hsquare :
      coneNorm (a • x) ^ 2 = ((a : ℝ) * coneNorm x) ^ 2 := by
    rw [← testFamily_inner_self, coneInner_smul_left,
      testFamily_inner_smul_right, testFamily_inner_self]
    ring
  have hx : 0 ≤ coneNorm x := by
    unfold coneNorm
    exact dist_nonneg
  have hax : 0 ≤ coneNorm (a • x) := by
    unfold coneNorm
    exact dist_nonneg
  have hproduct : 0 ≤ (a : ℝ) * coneNorm x :=
    mul_nonneg a.coe_nonneg hx
  nlinarith

-- MIT Project 11 · P.M46390 · lines 109–116
/-- A common radial factor scales the distance by the same factor. -/
private theorem testFamily_dist_smul (a : ℝ≥0) (x y : X) :
    dist (a • x) (a • y) = (a : ℝ) * dist x y := by
  have hsquare :
      dist (a • x) (a • y) ^ 2 = ((a : ℝ) * dist x y) ^ 2 := by
    rw [mul_pow (a : ℝ) (dist x y) 2, dist_sq_eq x y,
      dist_sq_eq (a • x) (a • y), testFamily_norm_smul,
      testFamily_norm_smul, coneInner_smul_left,
      testFamily_inner_smul_right]
    ring
  have hleft : 0 ≤ dist (a • x) (a • y) := dist_nonneg
  have hright : 0 ≤ (a : ℝ) * dist x y :=
    mul_nonneg a.coe_nonneg dist_nonneg
  nlinarith

-- MIT Project 11 · P.M46390 · lines 123–126
/-- The radial norm is a one-Lipschitz real-valued function. -/
private theorem testFamily_norm_sub_le_dist (x y : X) :
    |coneNorm x - coneNorm y| ≤ dist x y := by
  unfold coneNorm
  exact abs_sub_le_iff.mpr ⟨
    by linarith [dist_triangle x y (0 : X)],
    by linarith [dist_triangle y x (0 : X), dist_comm x y]⟩

end TestFamilyGeometry

section TestFamily

variable {K : Type*} [Field K]
variable {X : Type*} [MetricSpace X] [MetricCone X] [HadamardSpace X]

-- MIT Project 11 · P.M54950 · lines 24, 39–41
/-- The approximation hypothesis for the combination of positive shifts.

The combination has a quadratic lower bound on its norm. Its distance
from the corresponding multiple of `q σ` is at most `3 * l / t`. -/
def TestFamilyApproximation
    (comb : Finset (OnePoint K) → (OnePoint K → X) → OnePoint K → X)
    (coordinate : X → ℝ)
    (t l lower upper ν : ℝ) (q : ℤ → X) : Prop :=
  ∀ σ : ℤ,
    coneNorm (q σ) = ν ∧
    coordinate (q σ) = 0 ∧
    ∀ g : X,
      g = indexedCombination comb
        (fun i : Fin ⌈l⌉₊ => ((i : ℕ) : ℤ) + 1)
        (fun i => q (((i : ℕ) : ℤ) + 1)) σ →
      ((⌈l⌉₊ : ℝ) * ν) ^ 2 -
          2 * (⌈l⌉₊ : ℝ) * (lower * (upper - lower)) ≤
        coneNorm g ^ 2 ∧
      dist g ((⌈l⌉₊ : ℝ≥0) • q σ) ≤ 3 * l / t

-- MIT Project 11 · P.M46390 · lines 75–167
-- MIT Project 11 · P.M54950 · lines 21, 24, 29–34, 39–41, 50–53
/-- Construct the normalized test family.

The combination operator has three external laws.

* Its norm is independent of the evaluation point.
* Its norm is bounded by the sum of the input norms.
* On disjoint supports, its polar pairing satisfies the finite-support
  inequality used with the zero auxiliary assignment.

The numerical hypotheses expose the scale and characteristic bounds
used in the proof. The remaining arithmetic scale data enter through
`lower * (upper - lower)`. -/
theorem test_family_exists
    {p : ℕ} [Fact p.Prime] [NeZero p] [CharP K p]
    (comb : Finset (OnePoint K) → (OnePoint K → X) → OnePoint K → X)
    (coordinate : X → ℝ)
    (hcoordinate_zero : coordinate 0 = 0)
    (hcomb_norm_constant :
      ∀ (S : Finset (OnePoint K)) (z : OnePoint K → X)
        (x y : OnePoint K),
        coneNorm (comb S z x) = coneNorm (comb S z y))
    (hcomb_norm_le :
      ∀ (S : Finset (OnePoint K)) (z : OnePoint K → X)
        (x : OnePoint K),
        coneNorm (comb S z x) ≤ ∑ u ∈ S, coneNorm (z u))
    (hcomb_disjoint_pairing :
      ∀ (S T : Finset (OnePoint K)),
        Disjoint S T →
        3 ≤ T.card →
        ∀ (a z : OnePoint K → X),
          (∀ u, coordinate (a u) = 0 ∧ coordinate (z u) = 0) →
          ∀ (r : ℝ≥0), r = (T.card : ℝ≥0) →
          ∀ x : OnePoint K,
            (∑ u ∈ S,
              (coneNorm (comb T z x) ^ 2 / (r : ℝ) -
                dist (a u) (r⁻¹ • comb T z u) * coneNorm (comb T z x))) -
              coneNorm (comb T z x) *
                ((∑ u ∈ T, coneNorm (z u)) - coneNorm (comb T z x)) ≤
              coneInner (comb S a x) (comb T z x))
    {n : ℕ} {t η l lower upper ν : ℝ} {q : ℤ → X}
    (_hwidth : η = t⁻¹ ^ 2)
    (ht : 10 ^ 6 ≤ t)
    (_horder : (n : ℝ) ≤ t)
    (hpow : t ^ 20 ≤ l)
    (hlp : 2 * l ≤ (p : ℝ))
    (hν : 2 ≤ ν)
    (happrox :
      TestFamilyApproximation comb coordinate t l lower upper ν q) :
    ∃ (γ : ℤ → X) (μ : ℝ), ∀ σ : ℤ,
      coneNorm (γ σ) = μ ∧
      dist (γ σ) (q σ) ≤ 3 / t ∧
      ∀ a : Fin (⌈t ^ 7⌉₊ + 2) → X,
        (∀ j, coordinate (a j) = 0) →
        μ * ((∑ j, (μ - dist (a j) (γ (testSlotIndex _ j)))) -
          lower * (upper - lower) / (ν - 1)) ≤
          coneInner
            (indexedCombination comb (testSlotIndex _) a σ) (γ σ) := by
  classical
  -- MIT Project 11 · P.M46390 · lines 76–81
  unfold TestFamilyApproximation at happrox
  have t0 : 0 < t := by linarith
  have t1 : 1 ≤ t := by linarith
  have hl : l ≤ (⌈l⌉₊ : ℝ) := Nat.le_ceil l
  have hl_nonneg : 0 ≤ l := le_trans (by positivity : 0 ≤ t ^ 20) hpow
  have hceil : (⌈l⌉₊ : ℝ) < l + 1 :=
    Nat.ceil_lt_add_one hl_nonneg

  -- MIT Project 11 · P.M46390 · lines 82–87
  have hgap : t ^ 7 + 3 ≤ l := by
    have a : t ≤ t ^ 7 := le_self_pow₀ t1 (by norm_num)
    have b : t ≤ t ^ 13 := le_self_pow₀ t1 (by norm_num)
    have hmul : t ^ 7 * t ≤ t ^ 7 * t ^ 13 :=
      mul_le_mul_of_nonneg_left b (by positivity)
    have hpower : t ^ 20 = t ^ 7 * t ^ 13 := by
      simpa using pow_add t 7 13
    nlinarith [hpower, mul_nonneg
      (show 0 ≤ t ^ 7 - 1 by linarith)
      (show 0 ≤ t - 1 by linarith)]
  have hh : (⌈t ^ 7⌉₊ : ℝ) < t ^ 7 + 1 :=
    Nat.ceil_lt_add_one (by positivity)

  -- MIT Project 11 · P.M46390 · lines 88–95
  generalize hk : ⌈l⌉₊ = k at happrox hl hceil
  generalize hH : ⌈t ^ 7⌉₊ = h at hh ⊢
  have hp : h + 1 + k < p := by
    have hreal : (h : ℝ) + 1 + k < p := by
      linarith
    exact_mod_cast hreal
  have hk_three : 3 ≤ k := by
    have hreal : (3 : ℝ) ≤ k := by
      linarith [pow_pos t0 7]
    exact_mod_cast hreal

  -- MIT Project 11 · P.M46390 · lines 96–101
  obtain ⟨hshift, hslot, hseparate⟩ :=
    disjoint_shift_slot_indices K hp
  have hk_pos : (0 : ℝ) < k := by
    have hk_nat : 0 < k := by omega
    exact_mod_cast hk_nat
  have hk_nnreal : (0 : ℝ≥0) < k := by
    have hk_nat : 0 < k := by omega
    exact_mod_cast hk_nat
  let shifts : Fin k → ℤ := fun i => ((i : ℕ) : ℤ) + 1
  let z : Fin k → X := fun i => q (shifts i)
  let g : ℤ → X := indexedCombination comb shifts z
  have hz : ∑ i, coneNorm (z i) = (k : ℝ) * ν := by
    simp [z, fun σ => (happrox σ).1]

  -- MIT Project 11 · P.M46390 · lines 102–105
  have hconstant : ∀ σ, coneNorm (g σ) = coneNorm (g 0) := by
    intro σ
    exact hcomb_norm_constant (supportImage K shifts)
      (extendByZero shifts z) ((σ : K) : OnePoint K)
      (((0 : ℤ) : K) : OnePoint K)
  refine ⟨fun σ => (k : ℝ≥0)⁻¹ • g σ,
    (k : ℝ)⁻¹ * coneNorm (g 0), fun σ => ?_⟩

  -- MIT Project 11 · P.M46390 · lines 106–108
  obtain ⟨hq, -, hg⟩ := happrox σ
  obtain ⟨low, happrox_dist⟩ := hg (g σ) rfl
  have hscaled_norm :
      coneNorm ((k : ℝ≥0)⁻¹ • g σ) =
        (k : ℝ)⁻¹ * coneNorm (g σ) := by
    rw [testFamily_norm_smul]
    simp

  -- MIT Project 11 · P.M46390 · lines 109–116
  have hdist : dist ((k : ℝ≥0)⁻¹ • g σ) (q σ) ≤ 3 / t := by
    have e : q σ = (k : ℝ≥0)⁻¹ • ((k : ℝ≥0) • q σ) := by
      rw [smul_smul, inv_mul_cancel₀ hk_nnreal.ne', one_smul]
    rw [e, testFamily_dist_smul]
    calc
      (((k : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) *
          dist (g σ) ((k : ℝ≥0) • q σ)
          ≤ (k : ℝ)⁻¹ * (3 * l / t) := by
            push_cast
            exact mul_le_mul_of_nonneg_left happrox_dist (by positivity)
      _ = 3 / t * (l / k) := by ring
      _ ≤ 3 / t :=
        mul_le_of_le_one_right (by positivity) ((div_le_one hk_pos).2 hl)

  -- MIT Project 11 · P.M46390 · lines 117–120
  refine ⟨by rw [hscaled_norm, hconstant], hdist, fun a ha => ?_⟩
  set G := coneNorm (g σ) with hG
  have hG_nonneg : 0 ≤ G := by
    rw [hG]
    unfold coneNorm
    exact dist_nonneg
  rw [← hconstant σ, ← hG]

  -- MIT Project 11 · P.M46390 · lines 121–135
  have key :
      (k : ℝ) * ν - G ≤ lower * (upper - lower) / (ν - 1) := by
    have hdefect_nonneg : 0 ≤ (k : ℝ) * ν - G := by
      have hbound := hcomb_norm_le
        (supportImage K shifts) (extendByZero shifts z)
        ((σ : K) : OnePoint K)
      rw [sum_supportImage (c := shifts) hshift] at hbound
      simp only [extendByZero_apply (c := shifts) hshift] at hbound
      change coneNorm (g σ) ≤ ∑ i, coneNorm (z i) at hbound
      rw [hz, ← hG] at hbound
      linarith
    have hnorm_gap : ν - (k : ℝ)⁻¹ * G ≤ 3 / t := by
      have hnorm := testFamily_norm_sub_le_dist
        (q σ) ((k : ℝ≥0)⁻¹ • g σ)
      rw [hq, hscaled_norm, dist_comm] at hnorm
      change |ν - (k : ℝ)⁻¹ * G| ≤
        dist ((k : ℝ≥0)⁻¹ • g σ) (q σ) at hnorm
      exact (le_abs_self _).trans (hnorm.trans hdist)
    have hsmall : 3 / t ≤ 2 := by
      rw [div_le_iff₀ t0]
      linarith
    have hG_lower : (k : ℝ) * (ν - 2) ≤ G := by
      have hmul :
          (k : ℝ) * (ν - (k : ℝ)⁻¹ * G) ≤ (k : ℝ) * 2 :=
        mul_le_mul_of_nonneg_left (by linarith) hk_pos.le
      rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ hk_pos.ne', one_mul] at hmul
      linarith
    rw [le_div_iff₀ (by linarith : 0 < ν - 1)]
    have hscaled_defect :
        2 * (k : ℝ) * (((k : ℝ) * ν - G) * (ν - 1)) ≤
          2 * (k : ℝ) * (lower * (upper - lower)) := by
      have hfactor :
          2 * (k : ℝ) * (ν - 1) ≤ (k : ℝ) * ν + G := by
        linarith
      change ((k : ℝ) * ν) ^ 2 -
        2 * (k : ℝ) * (lower * (upper - lower)) ≤ G ^ 2 at low
      nlinarith [mul_le_mul_of_nonneg_left hfactor hdefect_nonneg]
    exact le_of_mul_le_mul_left hscaled_defect (by positivity)

  -- MIT Project 11 · P.M46390 · lines 136–142
  have hdisjoint :
      Disjoint (supportImage K (testSlotIndex (h + 2)))
        (supportImage K shifts) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [supportImage, Finset.mem_image, Finset.mem_univ,
      true_and] at hx hx'
    obtain ⟨j, rfl⟩ := hx
    obtain ⟨i, e⟩ := hx'
    exact hseparate i j (OnePoint.coe_injective e)

  -- MIT Project 11 · P.M46390 · lines 143–146
  have test := hcomb_disjoint_pairing
    (supportImage K (testSlotIndex (h + 2)))
    (supportImage K shifts)
    hdisjoint
    (by
      rw [card_supportImage (c := shifts) hshift]
      exact hk_three)
    (extendByZero (testSlotIndex (h + 2)) a)
    (extendByZero shifts z)
    (fun x => ⟨
      extendByZero_coordinate_eq_zero
        (c := testSlotIndex (h + 2)) hcoordinate_zero ha x,
      extendByZero_coordinate_eq_zero
        (c := shifts) (z := z) hcoordinate_zero
        (fun i => (happrox (shifts i)).2.1) x⟩)
    (k : ℝ≥0)
    (by rw [card_supportImage (c := shifts) hshift])
    ((σ : K) : OnePoint K)

  -- MIT Project 11 · P.M46390 · lines 147–150
  have hz_support :
      ∑ x ∈ supportImage K shifts, coneNorm (extendByZero shifts z x) =
        (k : ℝ) * ν := by
    rw [sum_supportImage (c := shifts) hshift, ← hz]
    exact Finset.sum_congr rfl fun i _ =>
      congrArg coneNorm (extendByZero_apply (c := shifts) hshift z i)
  rw [hz_support, sum_supportImage (c := testSlotIndex (h + 2)) hslot] at test
  simp only [extendByZero_apply (c := testSlotIndex (h + 2)) hslot] at test

  -- MIT Project 11 · P.M46390 · lines 152–155
  change
    (∑ j : Fin (h + 2),
      (G ^ 2 / ((k : ℝ≥0) : ℝ) -
        dist (a j) ((k : ℝ≥0)⁻¹ • g (testSlotIndex (h + 2) j)) * G)) -
      G * ((k : ℝ) * ν - G) ≤
    coneInner (indexedCombination comb (testSlotIndex (h + 2)) a σ)
      (g σ) at test
  change _ ≤ coneInner
    (indexedCombination comb (testSlotIndex (h + 2)) a σ)
    ((k : ℝ≥0)⁻¹ • g σ)
  rw [testFamily_inner_smul_right]

  -- MIT Project 11 · P.M46390 · lines 156–160
  have e :
      (∑ j : Fin (h + 2),
        (G ^ 2 / ((k : ℝ≥0) : ℝ) -
          dist (a j) ((k : ℝ≥0)⁻¹ • g (testSlotIndex (h + 2) j)) * G)) =
      G * ∑ j : Fin (h + 2),
        ((k : ℝ)⁻¹ * G -
          dist (a j) ((k : ℝ≥0)⁻¹ • g (testSlotIndex (h + 2) j))) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by
      push_cast
      ring
  rw [e] at test

  -- MIT Project 11 · P.M46390 · lines 161–166
  have main :
      G * ((∑ j : Fin (h + 2),
        ((k : ℝ)⁻¹ * G -
          dist (a j) ((k : ℝ≥0)⁻¹ • g (testSlotIndex (h + 2) j)))) -
        lower * (upper - lower) / (ν - 1)) ≤
      coneInner (indexedCombination comb (testSlotIndex (h + 2)) a σ)
        (g σ) := by
    nlinarith [mul_le_mul_of_nonneg_left key hG_nonneg]
  push_cast
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left main (by positivity)

end TestFamily

end RationalAbcReading.Lifts
