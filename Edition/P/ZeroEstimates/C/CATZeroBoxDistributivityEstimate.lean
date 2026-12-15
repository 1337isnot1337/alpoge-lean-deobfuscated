/- Reading edition
Derives the CAT(0) midpoint and quadruple inequalities to bound the failure of
distributivity for the cone-metric box sum against the square root of the Gram
superadditivity defect.
-/

module
public import P.Auxiliary.C.ConeMetricInnerProductLemmas

@[expose] public section

open scoped NNReal
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.MetricCone

variable {X : Type} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X]

theorem dist_mid_sq_le2 (x y z : X) :
    dist z (CompleteCATZeroSpace.mid x y) ^ 2 ≤ dist z x ^ 2 / 2 + dist z y ^ 2 / 2 - dist x y ^ 2 / 4 := by
  have h := CompleteCATZeroSpace.dist_sq_interp_le x y z (t := 1 / 2) ⟨by norm_num, by norm_num⟩
  have e : CompleteCATZeroSpace.mid x y = CompleteCATZeroSpace.interp x y (1 / 2) := rfl
  rw [e]
  linarith

theorem dist_left_mid_sq_le (x y : X) : dist x (CompleteCATZeroSpace.mid x y) ^ 2 ≤ dist x y ^ 2 / 4 := by
  have h := dist_mid_sq_le2 x y x
  rw [dist_self] at h
  linarith

theorem dist_right_mid_sq_le (x y : X) : dist y (CompleteCATZeroSpace.mid x y) ^ 2 ≤ dist x y ^ 2 / 4 := by
  have h := dist_mid_sq_le2 x y y
  rw [dist_self, dist_comm y x] at h
  linarith

theorem quadruple_dist_sq_le (x y a b : X) :
    dist x b ^ 2 + dist y a ^ 2 ≤ dist x a ^ 2 + dist y b ^ 2 + 2 * dist x y * dist a b := by
  have h := inner_four_point_le x y a b
  have e1 := dist_sq_eq_norm_sq_sub_inner x a
  have e2 := dist_sq_eq_norm_sq_sub_inner y a
  have hDistXBSq := dist_sq_eq_norm_sq_sub_inner x b
  have hDistYBSq := dist_sq_eq_norm_sq_sub_inner y b
  linarith

theorem box_eq_mid_two_smul (x y : X) : x ⊞₂ y = CompleteCATZeroSpace.mid ((2 : ℝ≥0) • x) ((2 : ℝ≥0) • y) := by
  rw [mid_eq_half_smul_box, ← smul_box, smul_smul]
  norm_num

theorem dist_box_shift_sq_le_dist_sq_sub {A B F x y S : X} {r : ℝ≥0} (hx : x = A ⊞₂ r • F) (hy : y = B ⊞₂ r • F)
    (hS : S = A ⊞₂ B) : dist (x ⊞₂ y) (S ⊞₂ (2 * r) • F) ^ 2 ≤ dist A B ^ 2 - dist x y ^ 2 := by
  have hNormXSq : norm2 x ^ 2 = norm2 A ^ 2 + r ^ 2 * norm2 F ^ 2 + 2 * r * pairing2 A F := by
    rw [hx, normOf_box_sq, normOf_smul, inner_smul_right2]; ring
  have ny : norm2 y ^ 2 = norm2 B ^ 2 + r ^ 2 * norm2 F ^ 2 + 2 * r * pairing2 B F := by
    rw [hy, normOf_box_sq, normOf_smul, inner_smul_right2]; ring
  have hNormSSq : norm2 S ^ 2 = norm2 A ^ 2 + norm2 B ^ 2 + 2 * pairing2 A B := by rw [hS, normOf_box_sq]
  have nu := normOf_box_sq x y
  have hNormSBoxTwoRFSq : norm2 (S ⊞₂ (2 * r) • F) ^ 2 = norm2 S ^ 2 + 4 * r ^ 2 * norm2 F ^ 2 + 4 * r * pairing2 S F := by
    rw [normOf_box_sq, normOf_smul, inner_smul_right2]; push_cast; ring
  have duv := dist_sq_eq_norm_sq_sub_inner (x ⊞₂ y) (S ⊞₂ (2 * r) • F)
  have hDistSqXY := dist_sq_eq_norm_sq_sub_inner x y
  have hDistABSq := dist_sq_eq_norm_sq_sub_inner A B
  have p1 := inner_box_left_of_compatible (x ⊞₂ y) S ((2 * r) • F)
  rw [inner_smul_right2] at p1
  push_cast at p1
  have p2 := inner_box_left_of_compatible S x y
  have hInnerSX := inner_box_left_of_compatible S A (r • F)
  rw [inner_smul_right2, ← hx] at hInnerSX
  have hInnerSY := inner_box_left_of_compatible S B (r • F)
  rw [inner_smul_right2, ← hy] at hInnerSY
  have hInnerAS := inner_box_left_of_compatible A A B
  rw [← hS, inner_self] at hInnerAS
  have hInnerBS := inner_box_left_of_compatible B A B
  rw [← hS, inner_self] at hInnerBS
  have hInnerFBoxXY := inner_box_left_of_compatible F x y
  rw [inner_comm F (x ⊞₂ y)] at hInnerFBoxXY
  have hInnerFX := inner_box_left_of_compatible F A (r • F)
  rw [inner_smul_right2, inner_self, ← hx, inner_comm F A] at hInnerFX
  have hInnerFY := inner_box_left_of_compatible F B (r • F)
  rw [inner_smul_right2, inner_self, ← hy, inner_comm F B] at hInnerFY
  have hr : (0 : ℝ) ≤ r := r.2
  have hScaledInnerBound := mul_le_mul_of_nonneg_left (le_trans (add_le_add hInnerFX hInnerFY) hInnerFBoxXY) (by positivity : (0 : ℝ) ≤ 2 * r)
  have c1 := inner_comm (x ⊞₂ y) S
  have hInnerASComm := inner_comm A S
  have hInnerBSComm := inner_comm B S
  have hInnerBAComm := inner_comm B A
  linarith

theorem dist_two_smul_box_sq_eq (A B F : X) (r : ℝ≥0) :
    dist ((2 : ℝ≥0) • (r • F)) (A ⊞₂ B) ^ 2 =
      (dist ((2 : ℝ≥0) • A) ((2 : ℝ≥0) • (r • F)) ^ 2 + dist ((2 : ℝ≥0) • B) ((2 : ℝ≥0) • (r • F)) ^ 2) / 2 -
        dist A B ^ 2 - 4 * r * (pairing2 (A ⊞₂ B) F - pairing2 A F - pairing2 B F) := by
  have d1 := dist_sq_eq_norm_sq_sub_inner ((2 : ℝ≥0) • (r • F)) (A ⊞₂ B)
  have d2 := dist_sq_eq_norm_sq_sub_inner ((2 : ℝ≥0) • A) ((2 : ℝ≥0) • (r • F))
  have d3 := dist_sq_eq_norm_sq_sub_inner ((2 : ℝ≥0) • B) ((2 : ℝ≥0) • (r • F))
  have hDistABSq2 := dist_sq_eq_norm_sq_sub_inner A B
  have n1 : norm2 ((2 : ℝ≥0) • (r • F)) = 2 * r * norm2 F := by rw [normOf_smul, normOf_smul]; push_cast; ring
  have hNormTwoA : norm2 ((2 : ℝ≥0) • A) = 2 * norm2 A := by rw [normOf_smul]; push_cast; ring
  have hNormTwoB : norm2 ((2 : ℝ≥0) • B) = 2 * norm2 B := by rw [normOf_smul]; push_cast; ring
  have hNormBoxABSq := normOf_box_sq A B
  have hGramTwoRFBoxAB : pairing2 ((2 : ℝ≥0) • (r • F)) (A ⊞₂ B) = 2 * r * pairing2 (A ⊞₂ B) F := by
    rw [inner_smul_left2, inner_smul_left2, inner_comm F]; push_cast; ring
  have hGramTwoATwoRF : pairing2 ((2 : ℝ≥0) • A) ((2 : ℝ≥0) • (r • F)) = 4 * r * pairing2 A F := by
    rw [inner_smul_smul, inner_smul_right2]; push_cast; ring
  have hGramTwoBTwoRF : pairing2 ((2 : ℝ≥0) • B) ((2 : ℝ≥0) • (r • F)) = 4 * r * pairing2 B F := by
    rw [inner_smul_smul, inner_smul_right2]; push_cast; ring
  rw [n1, hNormBoxABSq, hGramTwoRFBoxAB] at d1
  rw [hNormTwoA, n1, hGramTwoATwoRF] at d2
  rw [hNormTwoB, n1, hGramTwoBTwoRF] at d3
  rw [d1, d2, d3]
  linarith

theorem dist_mid_sq_le_mid_cross {a b f x y S : X} (hx : x = CompleteCATZeroSpace.mid a f) (hy : y = CompleteCATZeroSpace.mid b f)
    (hS : S = CompleteCATZeroSpace.mid a b) :
    dist f S ^ 2 ≤ (dist a f ^ 2 + dist b f ^ 2) / 2 + dist x y * dist a b - dist a b ^ 2 / 2 - dist x y ^ 2 := by
  have h1 := dist_mid_sq_le2 x y f
  have h2 := dist_right_mid_sq_le a f
  rw [← hx] at h2
  have h3 := dist_right_mid_sq_le b f
  rw [← hy] at h3
  have h4 := dist_mid_sq_le2 x y S
  rw [dist_comm S x, dist_comm S y] at h4
  have h5 := dist_mid_sq_le2 a b x
  rw [← hS] at h5
  have hMidABY := dist_mid_sq_le2 a b y
  rw [← hS] at hMidABY
  have h7 := dist_left_mid_sq_le a f
  rw [← hx, dist_comm a x] at h7
  have hDistYB := dist_left_mid_sq_le b f
  rw [← hy, dist_comm b y] at hDistYB
  have hMidpointComparison := quadruple_dist_sq_le x y a b
  have hDistFMidSTriangle := dist_triangle f (CompleteCATZeroSpace.mid x y) S
  rw [dist_comm (CompleteCATZeroSpace.mid x y) S] at hDistFMidSTriangle
  have hDistFSSqLe := pow_le_pow_left₀ dist_nonneg hDistFMidSTriangle 2
  have h12 := sq_nonneg (dist f (CompleteCATZeroSpace.mid x y) - dist S (CompleteCATZeroSpace.mid x y))
  nlinarith

theorem dist_sub_box_shift_sq_le_gram_defect {A B F x y : X} {r : ℝ≥0} (hx : x = A ⊞₂ r • F) (hy : y = B ⊞₂ r • F) :
    (dist A B - dist x y) ^ 2 ≤ 4 * r * (pairing2 (A ⊞₂ B) F - pairing2 A F - pairing2 B F) := by
  have key := dist_mid_sq_le_mid_cross (hx.trans (box_eq_mid_two_smul A (r • F))) (hy.trans (box_eq_mid_two_smul B (r • F)))
    (box_eq_mid_two_smul A B)
  have hBoxABFBound := dist_two_smul_box_sq_eq A B F r
  have hDistTwoATwoB : dist ((2 : ℝ≥0) • A) ((2 : ℝ≥0) • B) = 2 * dist A B := by rw [MetricCone.dist_smul_smul]; push_cast; ring
  rw [hDistTwoATwoB] at key
  nlinarith

theorem sq_sub_sq_le_four_mul_sqrt {c D t : ℝ} (hD0 : 0 ≤ D) (hDLeC : D ≤ c) (h : (c - D) ^ 2 ≤ 4 * t) :
    c ^ 2 - D ^ 2 ≤ 4 * c * √t := by
  have ht : 0 ≤ t := by nlinarith [sq_nonneg (c - D)]
  have hs := Real.sq_sqrt ht
  have hs0 := Real.sqrt_nonneg t
  have h1 : c - D ≤ 2 * √t := by
    by_contra hc
    push_neg at hc
    nlinarith [mul_pos (sub_pos.2 hc) (by linarith : (0 : ℝ) < c - D + 2 * √t)]
  nlinarith [mul_le_mul_of_nonneg_right h1 (by linarith : (0 : ℝ) ≤ c + D),
    mul_le_mul_of_nonneg_left (by linarith : c + D ≤ 2 * c) (by linarith : (0 : ℝ) ≤ 2 * √t)]

theorem dist_box_add_shift_sq_le_sqrt_gram (A B F : X) (r : ℝ≥0) :
    dist ((A ⊞₂ r • F) ⊞₂ (B ⊞₂ r • F)) ((A ⊞₂ B) ⊞₂ (2 * r) • F) ^ 2 ≤
      4 * dist A B * √(r * (pairing2 (A ⊞₂ B) F - pairing2 A F - pairing2 B F)) := by
  have h1 := dist_box_shift_sq_le_dist_sq_sub (A := A) (B := B) (F := F) (r := r) rfl rfl rfl
  have h2 := dist_sub_box_shift_sq_le_gram_defect (A := A) (B := B) (F := F) (r := r) (x := A ⊞₂ r • F) (y := B ⊞₂ r • F) rfl rfl
  have hD : dist (A ⊞₂ r • F) (B ⊞₂ r • F) ≤ dist A B := by
    have h := dist_box_eq_of_compatible A (r • F) B (r • F)
    rwa [dist_self, add_zero] at h
  refine h1.trans (sq_sub_sq_le_four_mul_sqrt dist_nonneg hD ?_)
  linarith

end ZeroEstimates
