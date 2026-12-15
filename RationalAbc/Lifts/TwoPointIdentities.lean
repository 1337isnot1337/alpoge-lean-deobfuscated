import RationalAbc.Lifts.MetricCone
import RationalAbc.Lifts.ConeAlgebra
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Basic.NNReal.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two-point identities and normalized test families

MIT Project 11, `P.M93263`, lines 14–19 and 121–147.
MIT Project 11, `P.M46390`, lines 98–135 and 147–166.

The geometric identities hold in any Hadamard metric cone.
The test-family argument uses the raw quadratic estimate, the distance
estimate, and the unnormalized pairing inequality from the construction.
-/

open scoped NNReal BigOperators
open scoped RationalAbcReading.Lifts.MetricCone

noncomputable section

namespace RationalAbcReading.Lifts

open MetricCone

variable {X : Type*} [MetricSpace X] [MetricCone X] [HadamardSpace X]

omit [HadamardSpace X] in
private theorem polar_symm (x y : X) :
    coneInner x y = coneInner y x := by
  unfold coneInner
  rw [dist_comm x y]
  ring

omit [HadamardSpace X] in
private theorem polar_self (x : X) :
    coneInner x x = coneNorm x ^ 2 := by
  unfold coneInner
  rw [dist_self]
  ring

private theorem polar_smul_right (x y : X) (a : ℝ≥0) :
    coneInner x (a • y) = (a : ℝ) * coneInner x y := by
  rw [polar_symm x (a • y), coneInner_smul_left, polar_symm y x]

private theorem polar_box_lower (z x y : X) :
    coneInner z x + coneInner z y ≤ coneInner z (x ⊞₂ y) :=
  coneInner_add_le_box z x y

private theorem radial_dist_sq (a : ℝ≥0) (x y : X) :
    dist (a • x) (a • y) ^ 2 = (a : ℝ) ^ 2 * dist x y ^ 2 := by
  rw [dist_sq_eq (a • x) (a • y), coneNorm_smul, coneNorm_smul,
    coneInner_smul_left, polar_smul_right, dist_sq_eq x y]
  ring

private theorem radial_dist (a : ℝ≥0) (x y : X) :
    dist (a • x) (a • y) = (a : ℝ) * dist x y := by
  have hs := radial_dist_sq a x y
  have h₁ : 0 ≤ dist (a • x) (a • y) := dist_nonneg
  have h₂ : 0 ≤ (a : ℝ) * dist x y := mul_nonneg a.property dist_nonneg
  rw [← mul_pow] at hs
  nlinarith only [hs, h₁, h₂]

-- Project 11 · P.M93263 · lines 14–15
/-- Pairing a box with its first endpoint gives the exact polar expansion. -/
theorem coneInner_left_box (x y : X) :
    coneInner x (x ⊞₂ y) = coneNorm x ^ 2 + coneInner x y := by
  have hx := polar_box_lower x x y
  have hy := polar_box_lower y x y
  have hs := polar_box_lower (x ⊞₂ y) x y
  rw [polar_self x] at hx
  rw [polar_self y, polar_symm y x] at hy
  rw [polar_self, coneNorm_box_sq,
    polar_symm (x ⊞₂ y) x, polar_symm (x ⊞₂ y) y] at hs
  nlinarith only [hx, hy, hs]

-- Project 11 · P.M93263 · lines 17–19
/-- The squared distance from a box to twice its first endpoint. -/
theorem dist_box_two_smul_sq (x y : X) :
    dist (x ⊞₂ y) ((2 : ℝ≥0) • x) ^ 2 = dist x y ^ 2 := by
  rw [dist_sq_eq (x ⊞₂ y) ((2 : ℝ≥0) • x), dist_sq_eq x y,
    coneNorm_box_sq, coneNorm_smul, polar_smul_right,
    polar_symm (x ⊞₂ y) x, coneInner_left_box]
  push_cast
  ring

-- Project 11 · P.M93263 · lines 14–19
/-- The two endpoint identities for the doubled geodesic midpoint. -/
theorem two_point_identities (x y : X) :
    coneInner x (x ⊞₂ y) = coneNorm x ^ 2 + coneInner x y ∧
    dist (x ⊞₂ y) ((2 : ℝ≥0) • x) ^ 2 = dist x y ^ 2 := by
  exact ⟨coneInner_left_box x y, dist_box_two_smul_sq x y⟩

-- Project 11 · P.M93263 · lines 137–138
/-- The square of the radial normalization in the two-point calculation. -/
theorem two_point_radius_sq (r : ℝ) (j : ℕ) {w : ℝ} (hw : 0 ≤ w) :
    (r * Real.sqrt ((2 * (j : ℝ) + 1) * w)) ^ 2 =
      r ^ 2 * ((2 * (j : ℝ) + 1) * w) := by
  have hj : 0 ≤ (j : ℝ) := Nat.cast_nonneg j
  have hrad : 0 ≤ (2 * (j : ℝ) + 1) * w :=
    mul_nonneg (by linarith) hw
  rw [mul_pow, Real.sq_sqrt hrad]

-- Project 11 · P.M93263 · lines 125–147
/-- The two component contributions after the orthogonal span decomposition.

The two consecutive levels have squared norms `(j + 1) * w` and `j * w`.
Each component has squared displacement `w`. The second component uses
the opposite endpoint as its base point. -/
theorem two_point_component_identities
    (a b c d : X) (r : ℝ≥0) (j : ℕ) {w : ℝ} (hw : 0 ≤ w)
    (ha : coneNorm a ^ 2 = ((j : ℝ) + 1) * w)
    (hb : coneNorm b ^ 2 = (j : ℝ) * w)
    (hc : coneNorm c ^ 2 = (j : ℝ) * w)
    (hd : coneNorm d ^ 2 = ((j : ℝ) + 1) * w)
    (hab : dist b a ^ 2 = w)
    (hcd : dist c d ^ 2 = w) :
    coneInner (r • a) (r • (a ⊞₂ b)) +
        coneInner (r • c) (r • (c ⊞₂ d)) =
      2 * ((r : ℝ) * Real.sqrt ((2 * (j : ℝ) + 1) * w)) ^ 2 -
        (r : ℝ) ^ 2 * w ∧
    dist (r • (a ⊞₂ b)) ((2 : ℝ≥0) • (r • a)) ^ 2 +
        dist (r • (c ⊞₂ d)) ((2 : ℝ≥0) • (r • c)) ^ 2 =
      2 * (r : ℝ) ^ 2 * w := by
  have hab' : dist a b ^ 2 = w := by
    rw [dist_comm a b]
    exact hab
  have hpab : coneInner a b = (j : ℝ) * w := by
    have h := dist_sq_eq a b
    nlinarith only [h, ha, hb, hab']
  have hpcd : coneInner c d = (j : ℝ) * w := by
    have h := dist_sq_eq c d
    nlinarith only [h, hc, hd, hcd]
  have hscale (x : X) :
      (2 : ℝ≥0) • (r • x) = r • ((2 : ℝ≥0) • x) := by
    rw [smul_smul, mul_comm (2 : ℝ≥0) r, ← smul_smul]
  constructor
  · rw [coneInner_smul_left, coneInner_smul_left,
      polar_smul_right, polar_smul_right,
      coneInner_left_box, coneInner_left_box,
      two_point_radius_sq (r : ℝ) j hw, ha, hc, hpab, hpcd]
    ring
  · rw [hscale a, hscale c, radial_dist_sq, radial_dist_sq,
      dist_box_two_smul_sq, dist_box_two_smul_sq, hab', hcd]
    ring

section TestFamily

variable {k h : ℕ} {t l ν E : ℝ}

omit [HadamardSpace X] in
-- Project 11 · P.M46390 · lines 98–101
/-- The total radial norm of the `k` positive-index samples. -/
theorem test_family_sample_norm_sum
    (q : ℤ → X) (hq : ∀ σ, coneNorm (q σ) = ν) (k : ℕ) :
    ∑ i : Fin k, coneNorm (q (((i : ℕ) : ℤ) + 1)) = (k : ℝ) * ν := by
  simp [hq]

omit [HadamardSpace X] in
-- Project 11 · P.M46390 · lines 105–108
/-- Normalize the constructed family by the reciprocal sample count. -/
theorem test_family_normalized_norm (k : ℕ) (x : X) :
    coneNorm ((k : ℝ≥0)⁻¹ • x) = (k : ℝ)⁻¹ * coneNorm x := by
  rw [coneNorm_smul]
  simp

-- Project 11 · P.M46390 · lines 109–116
/-- Dividing the raw distance estimate by `k` gives the error `3 / t`. -/
theorem test_family_normalized_dist
    (g q : X) (hk : 0 < (k : ℝ)) (ht : 0 < t)
    (hl : l ≤ (k : ℝ))
    (hd : dist g ((k : ℝ≥0) • q) ≤ 3 * l / t) :
    dist ((k : ℝ≥0)⁻¹ • g) q ≤ 3 / t := by
  have hk₀ : (k : ℝ≥0) ≠ 0 := by
    have hk' : 0 < k := by exact_mod_cast hk
    exact_mod_cast hk'.ne'
  have he : q = (k : ℝ≥0)⁻¹ • ((k : ℝ≥0) • q) := by
    rw [smul_smul, inv_mul_cancel₀ hk₀, one_smul]
  calc
    dist ((k : ℝ≥0)⁻¹ • g) q =
        dist ((k : ℝ≥0)⁻¹ • g)
          ((k : ℝ≥0)⁻¹ • ((k : ℝ≥0) • q)) :=
      congrArg (fun x : X => dist ((k : ℝ≥0)⁻¹ • g) x) he
    _ = (k : ℝ)⁻¹ * dist g ((k : ℝ≥0) • q) := by
      rw [radial_dist]
      simp
    _ ≤ (k : ℝ)⁻¹ * (3 * l / t) :=
      mul_le_mul_of_nonneg_left hd (inv_nonneg.mpr hk.le)
    _ = 3 / t * (l / (k : ℝ)) := by ring
    _ ≤ 3 / t :=
      mul_le_of_le_one_right (by positivity) ((div_le_one hk).2 hl)

omit [HadamardSpace X] in
-- Project 11 · P.M46390 · lines 118–135
/-- Convert the quadratic norm deficit into the linear deficit.

The normalized distance first gives `k * (ν - 2) ≤ G`. This controls
the second factor in `(k * ν - G) * (k * ν + G)`. -/
theorem test_family_norm_deficit
    (g q : X) (hk : 0 < (k : ℝ)) (hν : 1 < ν)
    (hq : coneNorm q = ν)
    (hupper : coneNorm g ≤ (k : ℝ) * ν)
    (hlow : ((k : ℝ) * ν) ^ 2 - 2 * (k : ℝ) * E ≤ coneNorm g ^ 2)
    (hdist : dist ((k : ℝ≥0)⁻¹ • g) q ≤ 3 / t)
    (htwo : 3 / t ≤ 2) :
    (k : ℝ) * ν - coneNorm g ≤ E / (ν - 1) := by
  set G := coneNorm g with hG
  have hgap : 0 ≤ (k : ℝ) * ν - G := sub_nonneg.mpr hupper
  have hnear : ν - (k : ℝ)⁻¹ * G ≤ 3 / t := by
    have htriangle :
        coneNorm q ≤ dist q ((k : ℝ≥0)⁻¹ • g) +
          coneNorm ((k : ℝ≥0)⁻¹ • g) := by
      unfold coneNorm
      exact dist_triangle q ((k : ℝ≥0)⁻¹ • g) 0
    rw [hq, test_family_normalized_norm, dist_comm q, ← hG] at htriangle
    linarith only [htriangle, hdist]
  have hlower : (k : ℝ) * (ν - 2) ≤ G := by
    have hm : (k : ℝ) * (ν - (k : ℝ)⁻¹ * G) ≤ (k : ℝ) * 2 :=
      mul_le_mul_of_nonneg_left (hnear.trans htwo) hk.le
    rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ hk.ne', one_mul] at hm
    linarith only [hm]
  have hfactor : 2 * (k : ℝ) * (ν - 1) ≤ (k : ℝ) * ν + G := by
    linarith only [hlower]
  have hproduct :=
    mul_le_mul_of_nonneg_left hfactor hgap
  have hmain :
      2 * (k : ℝ) * (((k : ℝ) * ν - G) * (ν - 1)) ≤
        2 * (k : ℝ) * E := by
    nlinarith only [hproduct, hlow]
  rw [le_div_iff₀ (sub_pos.mpr hν)]
  exact le_of_mul_le_mul_left hmain (by positivity)

-- Project 11 · P.M46390 · lines 152–159
/-- Factor the common raw norm out of the finite pairing sum. -/
theorem test_family_factor_sum
    (k h : ℕ) (G : ℝ) (D : Fin (h + 2) → ℝ) :
    (∑ v, (G ^ 2 / ((k : ℝ≥0) : ℝ) - D v * G)) =
      G * ∑ v, ((k : ℝ)⁻¹ * G - D v) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro v _
  push_cast
  rw [div_eq_mul_inv]
  ring

-- Project 11 · P.M46390 · lines 152–166
/-- Normalize the raw pairing inequality and substitute the norm deficit. -/
theorem test_family_normalized_pairing
    (u g : X) (D : Fin (h + 2) → ℝ)
    (hgap : (k : ℝ) * ν - coneNorm g ≤ E / (ν - 1))
    (htest :
      (∑ v, (coneNorm g ^ 2 / ((k : ℝ≥0) : ℝ) - D v * coneNorm g)) -
          coneNorm g * ((k : ℝ) * ν - coneNorm g) ≤ coneInner u g) :
    ((k : ℝ)⁻¹ * coneNorm g) *
        ((∑ v, ((k : ℝ)⁻¹ * coneNorm g - D v)) - E / (ν - 1)) ≤
      coneInner u ((k : ℝ≥0)⁻¹ • g) := by
  have hG : 0 ≤ coneNorm g := by
    unfold coneNorm
    exact dist_nonneg
  rw [test_family_factor_sum k h (coneNorm g) D] at htest
  have hmain :
      coneNorm g *
          ((∑ v, ((k : ℝ)⁻¹ * coneNorm g - D v)) - E / (ν - 1)) ≤
        coneInner u g := by
    have hm := mul_le_mul_of_nonneg_left hgap hG
    nlinarith only [hm, htest]
  rw [polar_smul_right]
  push_cast
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hmain (by positivity)

-- Project 11 · P.M46390 · lines 98–135 and 147–166
/-- Construct the normalized test family from the raw interpolation estimates.

`q` is the prescribed family. `g` is its unnormalized interpolant.
`index` selects the `h + 2` test parameters. `test` evaluates the
interpolant of a finite family of test points.

The resulting family has constant radial norm, distance at most `3 / t`
from `q`, and the normalized polar lower bound with penalty `E / (ν - 1)`.
-/
theorem choose_test_family
    (q g : ℤ → X)
    (index : Fin (h + 2) → ℤ)
    (test : (Fin (h + 2) → X) → ℤ → X)
    (eligible : X → Prop)
    (hk : 3 ≤ k) (ht : 0 < t) (htwo : 3 / t ≤ 2)
    (hl : l ≤ (k : ℝ)) (hν : 1 < ν)
    (hq : ∀ σ, coneNorm (q σ) = ν)
    (hconst : ∀ σ, coneNorm (g σ) = coneNorm (g 0))
    (hupper : ∀ σ, coneNorm (g σ) ≤
      ∑ i : Fin k, coneNorm (q (((i : ℕ) : ℤ) + 1)))
    (hlow : ∀ σ,
      ((k : ℝ) * ν) ^ 2 - 2 * (k : ℝ) * E ≤ coneNorm (g σ) ^ 2)
    (hd : ∀ σ, dist (g σ) ((k : ℝ≥0) • q σ) ≤ 3 * l / t)
    (hraw : ∀ σ (a : Fin (h + 2) → X), (∀ v, eligible (a v)) →
      (∑ v, (coneNorm (g σ) ^ 2 / ((k : ℝ≥0) : ℝ) -
        dist (a v) ((k : ℝ≥0)⁻¹ • g (index v)) * coneNorm (g σ))) -
        coneNorm (g σ) *
          ((∑ i : Fin k, coneNorm (q (((i : ℕ) : ℤ) + 1))) -
            coneNorm (g σ)) ≤
        coneInner (test a σ) (g σ)) :
    ∃ (f : ℤ → X) (N : ℝ), ∀ σ,
      coneNorm (f σ) = N ∧
      dist (f σ) (q σ) ≤ 3 / t ∧
      ∀ a : Fin (h + 2) → X, (∀ v, eligible (a v)) →
        N * ((∑ v, (N - dist (a v) (f (index v)))) - E / (ν - 1)) ≤
          coneInner (test a σ) (f σ) := by
  have hkNat : 0 < k := by omega
  have hkReal : 0 < (k : ℝ) := by exact_mod_cast hkNat
  have hz := test_family_sample_norm_sum q hq k
  refine ⟨fun σ => (k : ℝ≥0)⁻¹ • g σ,
    (k : ℝ)⁻¹ * coneNorm (g 0), ?_⟩
  intro σ
  have hdist : dist ((k : ℝ≥0)⁻¹ • g σ) (q σ) ≤ 3 / t :=
    test_family_normalized_dist (g σ) (q σ) hkReal ht hl (hd σ)
  have hbound : coneNorm (g σ) ≤ (k : ℝ) * ν :=
    (hupper σ).trans_eq hz
  have hgap : (k : ℝ) * ν - coneNorm (g σ) ≤ E / (ν - 1) :=
    test_family_norm_deficit (g σ) (q σ) hkReal hν (hq σ)
      hbound (hlow σ) hdist htwo
  refine ⟨?_, hdist, ?_⟩
  · rw [test_family_normalized_norm, hconst σ]
  · intro a ha
    have htest := hraw σ a ha
    rw [hz] at htest
    rw [← hconst σ]
    exact test_family_normalized_pairing (test a σ) (g σ)
      (fun v => dist (a v) ((k : ℝ≥0)⁻¹ • g (index v))) hgap htest

end TestFamily

end RationalAbcReading.Lifts
