/- Reading edition
Defines support points of a finite planar configuration in each direction θ and builds
closed polygonal paths through them whose projected total variation is bounded by twice
the directional width.
-/

module

public import P.Auxiliary.S.SupportFunctionAngularIntegrals

@[expose] public section

open Finset Real
noncomputable section
namespace AuxiliaryTheory.FourPointObstruction.PlanarSupportGeometry
open PlanarValuation PlanarValuation.SupportFunction
variable {V : Type} [Fintype V] [Nonempty V]

private theorem abs_sub_le_variation_sub (g : ℕ → ℝ) {a b : ℕ} (h : a ≤ b) :
    |g b - g a| ≤ ∑ k ∈ range b, |g (k + 1) - g k| - ∑ k ∈ range a, |g (k + 1) - g k| := by
  induction b, h using Nat.le_induction with
  | base => simp
  | succ b _ ih =>
    rw [sum_range_succ]
    linarith [abs_sub_le (g (b + 1)) (g b) (g a)]

theorem two_mul_abs_sub_le_closed_variation (g : ℕ → ℝ) {n i j : ℕ} (hn : g n = g 0) (hi : i ≤ n)
    (hj : j ≤ n) :
    2 * |g i - g j| ≤ ∑ k ∈ range n, |g (k + 1) - g k| := by
  wlog hij : i ≤ j generalizing i j
  · rw [abs_sub_comm]; exact this hj hi (by omega)
  have h1 := abs_sub_le_variation_sub g (Nat.zero_le i)
  have h2 := abs_sub_le_variation_sub g hij
  have h3 := abs_sub_le_variation_sub g hj
  rw [range_zero, sum_empty, sub_zero] at h1
  rw [hn] at h3
  linarith [abs_sub_le (g i) (g 0) (g j), abs_sub_comm (g i) (g j)]

def IsSupportPoint (y : V → EuclideanPlane) (θ : ℝ) (p : EuclideanPlane) : Prop := p ∈ Set.range y ∧ ∀ v, directionalProjection θ (y v) ≤ directionalProjection θ p

omit [Fintype V] [Nonempty V] in
theorem IsSupportPoint.le {y : V → EuclideanPlane} {θ θ' : ℝ} {p q : EuclideanPlane} (hp : IsSupportPoint y θ p) (hq : IsSupportPoint y θ' q) :
    directionalProjection θ q ≤ directionalProjection θ p := by
  obtain ⟨v, rfl⟩ := hq.1
  exact hp.2 v

theorem IsSupportPoint.support_eq_projection {y : V → EuclideanPlane} {θ : ℝ} {p : EuclideanPlane} (hp : IsSupportPoint y θ p) :
    supportFunction (Set.range y) θ = directionalProjection θ p := by
  obtain ⟨v, rfl⟩ := hp.1
  exact le_antisymm (range_support_le hp.2) (projection_le_range_support y v θ)

theorem exists_periodic_path (y : V → EuclideanPlane) : ∃ P : ℝ → EuclideanPlane, (∀ θ, IsSupportPoint y θ (P θ)) ∧ P (2 * π) = P 0 := by
  choose v hWitness using fun f : EuclideanPlane → ℝ => Finite.exists_max (f ∘ y)
  have h : directionalProjection (2 * π) = directionalProjection 0 := by funext p; simp [directionalProjection]
  exact ⟨fun θ => y (v (directionalProjection θ)), fun θ => ⟨⟨_, rfl⟩, hWitness (directionalProjection θ)⟩, congrArg (y ∘ v) h⟩

omit [Fintype V] [Nonempty V] in
theorem IsSupportPoint.directional_projection_antitone {y : V → EuclideanPlane} {φ a b : ℝ} {p q : EuclideanPlane} (hp : IsSupportPoint y a p) (hq : IsSupportPoint y b q) (ha : φ ≤ a)
    (hab : a < b)
    (hb : b ≤ φ + π) : directionalProjection φ q ≤ directionalProjection φ p := by
  rcases ha.eq_or_lt with rfl | ha
  · exact hp.le hq
  have h1 := hp.le hq
  have h2 := hq.le hp
  have s1 := sin_pos_of_pos_of_lt_pi (sub_pos.2 hab) (by linarith)
  have s2 : 0 ≤ sin (b - φ) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hSinSubNonneg : 0 ≤ sin (a - φ) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have key : sin (b - a) * (directionalProjection φ q - directionalProjection φ p) =
      sin (b - φ) * (directionalProjection a q - directionalProjection a p) - sin (a - φ) * (directionalProjection b q - directionalProjection b p) := by
    simp only [directionalProjection, sin_sub]; ring
  nlinarith [mul_nonneg s2 (sub_nonneg.2 h1), mul_nonneg hSinSubNonneg (sub_nonneg.2 h2)]

private def variationPotential (f : ℝ → ℝ) (φ M m θ : ℝ) : ℝ :=
  if θ ≤ φ then f θ else if θ ≤ φ + π then 2 * M - f θ else 2 * M + 2 * m + f θ

omit [Nonempty V] in
private theorem abs_projection_sub_le_potential_sub {y : V → EuclideanPlane} {P : ℝ → EuclideanPlane} (hP : ∀ θ, IsSupportPoint y θ (P θ)) {φ a b : ℝ}
    (hφ : φ ∈ Set.Ico 0 π) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 2 * π) :
    |directionalProjection φ (P b) - directionalProjection φ (P a)| ≤
      variationPotential (fun θ => directionalProjection φ (P θ)) φ (supportFunction (Set.range y) φ) (supportFunction (Set.range y) (φ + π)) b -
      variationPotential (fun θ => directionalProjection φ (P θ)) φ (supportFunction (Set.range y) φ) (supportFunction (Set.range y) (φ + π)) a := by
  have hM : ∀ θ, directionalProjection φ (P θ) ≤ supportFunction (Set.range y) φ ∧
      -directionalProjection φ (P θ) ≤ supportFunction (Set.range y) (φ + π) := fun θ => by
    obtain ⟨v, hWitness⟩ := (hP θ).1
    rw [← hWitness, ← directional_projection_add_pi]; exact ⟨projection_le_range_support y v φ, projection_le_range_support y v _⟩
  have hsub : ∀ p, directionalProjection (φ - π) p = -directionalProjection φ p := fun p => by
    have := directional_projection_add_pi (φ - π) p; rw [sub_add_cancel] at this; linarith
  have hProjectionLeOfBLe : b ≤ φ → directionalProjection φ (P a) ≤ directionalProjection φ (P b) := fun h => by
    have := IsSupportPoint.directional_projection_antitone (φ := φ - π) (hP a) (hP b) (by linarith [hφ.2]) hab (by linarith)
    rw [hsub, hsub] at this; linarith
  have down : φ < a → b ≤ φ + π → directionalProjection φ (P b) ≤ directionalProjection φ (P a) := fun h h' =>
    IsSupportPoint.directional_projection_antitone (hP a) (hP b) h.le hab h'
  have hProjectionLeOfPiLt : φ + π < a → directionalProjection φ (P a) ≤ directionalProjection φ (P b) := fun h => by
    have := IsSupportPoint.directional_projection_antitone (φ := φ + π) (hP a) (hP b) h.le hab (by linarith [hφ.1])
    rw [directional_projection_add_pi, directional_projection_add_pi] at this; linarith
  obtain ⟨hALower, hAUpper⟩ := hM a
  obtain ⟨hb1, hb2⟩ := hM b
  simp only [variationPotential]
  rw [abs_le]
  rcases le_or_gt b φ with h1 | h1
  · rw [if_pos h1, if_pos (hab.le.trans h1)]; constructor <;> linarith [hProjectionLeOfBLe h1]
  rcases le_or_gt a φ with h2 | h2
  · rw [if_neg (not_le.2 h1), if_pos h2]; split_ifs <;> constructor <;> linarith
  rw [if_neg (not_le.2 h1), if_neg (not_le.2 h2)]
  rcases le_or_gt b (φ + π) with h3 | h3
  · rw [if_pos h3, if_pos (hab.le.trans h3)]; constructor <;> linarith [down h2 h3]
  rw [if_neg (not_le.2 h3)]
  rcases le_or_gt a (φ + π) with h4 | h4
  · rw [if_pos h4]; constructor <;> linarith
  · rw [if_neg (not_le.2 h4)]; constructor <;> linarith [hProjectionLeOfPiLt h4]

omit [Nonempty V] in
theorem projection_variation_le_twice_width {y : V → EuclideanPlane} {P : ℝ → EuclideanPlane} (hP : ∀ θ, IsSupportPoint y θ (P θ))
    (hP0 : P (2 * π) = P 0) {n : ℕ}
    {t : ℕ → ℝ} (ht : StrictMono t) (h0 : t 0 = 0) (hn : t n = 2 * π) (φ : ℝ) :
    ∑ i ∈ range n, |directionalProjection φ (P (t (i + 1)) - P (t i))| ≤
      2 * (supportFunction (Set.range y) φ + supportFunction (Set.range y) (φ + π)) := by
  have hper : Function.Periodic (fun φ => ∑ i ∈ range n, |directionalProjection φ (P (t (i + 1)) - P (t i))| -
      2 * (supportFunction (Set.range y) φ + supportFunction (Set.range y) (φ + π))) π := fun φ => by
    simp only [directional_projection_add_pi, abs_neg, add_assoc, ← two_mul, support_periodic (Set.range y) φ]; ring
  rw [← sub_nonpos]
  obtain ⟨φ, hφ, e⟩ := hper.exists_mem_Ico₀ pi_pos φ
  refine e.trans_le (sub_nonpos.2 ?_)
  set C := variationPotential (fun θ => directionalProjection φ (P θ)) φ (supportFunction (Set.range y) φ) (supportFunction (Set.range y) (φ + π))
    with hC
  calc _ ≤ ∑ i ∈ range n, (C (t (i + 1)) - C (t i)) := sum_le_sum fun i hi => by
        rw [directional_projection_sub]
        exact abs_projection_sub_le_potential_sub hP hφ (h0 ▸ ht.monotone i.zero_le) (ht i.lt_succ_self)
          (hn ▸ ht.monotone (mem_range.1 hi))
    _ = C (t n) - C (t 0) := sum_range_sub (fun i => C (t i)) n
    _ = _ := by
        rw [hn, h0, hC]
        simp only [variationPotential]
        rw [if_neg (show ¬ 2 * π ≤ φ by linarith [hφ.2, pi_pos]),
          if_neg (show ¬ 2 * π ≤ φ + π by linarith [hφ.2]), if_pos hφ.1, hP0]
        ring

private theorem exists_grid_angle_near {n : ℕ} (hn : 0 < n) {θ : ℝ} (hθ : θ ∈ Set.Ico 0 (2 * π)) :
    ∃ i ≤ n, dist θ (i * (2 * π / n)) ≤ 2 * π / n := by
  have hα : 0 < 2 * π / n := div_pos two_pi_pos (Nat.cast_pos.2 hn)
  refine ⟨⌊θ / (2 * π / n)⌋₊, Nat.floor_le_of_le ?_, ?_⟩
  · rw [div_le_iff₀ hα]
    have : (n : ℝ) * (2 * π / n) = 2 * π := by field_simp
    linarith [hθ.2]
  have h1 := Nat.floor_le (div_nonneg hθ.1 hα.le)
  have h2 := Nat.lt_floor_add_one (θ / (2 * π / n))
  rw [le_div_iff₀ hα] at h1
  rw [div_lt_iff₀ hα] at h2
  rw [Real.dist_eq, abs_le]; constructor <;> nlinarith

theorem exists_closed_support_approximation (y : V → EuclideanPlane) {η : ℝ} (hη : 0 < η) : ∃ (n : ℕ) (p : ℕ → EuclideanPlane), p n = p 0 ∧
    (∀ φ, ∑ i ∈ range n, |directionalProjection φ (p (i + 1) - p i)| ≤
      2 * (supportFunction (Set.range y) φ + supportFunction (Set.range y) (φ + π))) ∧
    ∀ θ, ∃ i ≤ n, supportFunction (Set.range y) θ ≤ directionalProjection θ (p i) + η := by
  obtain ⟨R, hR, hy⟩ := (bounded_finite_range y).exists_pos_norm_le
  obtain ⟨P, hP, hP0⟩ := exists_periodic_path y
  obtain ⟨n, hn⟩ := exists_nat_gt (4 * R * (2 * π) / η)
  have hNPos : (0 : ℝ) < n := (div_pos (by positivity) hη).trans hn
  set α := 2 * π / n with hAlphaDef2
  have hα : 0 < α := div_pos two_pi_pos hNPos
  have hnα : (n : ℝ) * α = 2 * π := by rw [hAlphaDef2]; field_simp
  have hR' : 4 * R * α < η := by
    rw [div_lt_iff₀ hη] at hn
    have := congrArg (4 * R * ·) hnα
    nlinarith
  refine ⟨n, fun i => P (i * α), by simp [hnα, hP0], fun φ => ?_, fun θ => ?_⟩
  · exact projection_variation_le_twice_width hP hP0 (t := fun i => i * α)
      (fun a b h => mul_lt_mul_of_pos_right (Nat.cast_lt.2 h) hα) (by simp) hnα φ
  obtain ⟨k, hk, -⟩ := existsUnique_sub_zsmul_mem_Ico two_pi_pos θ 0
  rw [zero_add] at hk
  obtain ⟨i, hi, hd⟩ := exists_grid_angle_near (Nat.cast_pos.1 hNPos) hk
  rw [← hAlphaDef2] at hd
  have e : ∀ q, directionalProjection θ q = directionalProjection (θ - k • (2 * π)) q := fun q => by
    simp [directionalProjection, zsmul_eq_mul, cos_sub_int_mul_two_pi, sin_sub_int_mul_two_pi]
  refine ⟨i, hi, range_support_le fun v => ?_⟩
  simp only [e]
  have h1 := projection_le_add_angle_error (θ - k • (2 * π)) (i * α) (y v)
  have h2 := projection_le_add_angle_error (i * α) (θ - k • (2 * π)) (P (i * α))
  rw [dist_comm] at h2
  have h3 := (hP (i * α)).2 v
  have hDistNonneg := dist_nonneg (x := θ - k • (2 * π)) (y := (i : ℝ) * α)
  linarith [mul_le_mul (hy _ ⟨v, rfl⟩) hd hDistNonneg hR.le, mul_le_mul (hy _ (hP (i * α)).1) hd hDistNonneg hR.le]

end AuxiliaryTheory.FourPointObstruction.PlanarSupportGeometry
