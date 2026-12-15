/- Reading edition
Polarizes a function satisfying the parallelogram law into a symmetric ℚ-bilinear form,
and uses this to show approximately quadratic nonnegative functions lie within bounded
distance of a quadratic form.
-/

import P.MixedShimura.T.ThetaHeightAndDependencePrinciples

set_option autoImplicit false

noncomputable section

namespace MixedShimura2.levelCount.ParallelogramPolarization

open Filter Topology

variable {A : Type} [AddCommGroup A] [Module ℚ A]

def polarization (f : A → ℝ) (x y : A) : ℝ := (f (x + y) - f (x - y)) / 4

theorem parallelogram_zero_and_even (f : A → ℝ) (hf : ∀ x y, f (x + y) + f (x - y) = 2 * f x + 2 * f y) :
    f 0 = 0 ∧ ∀ y, f (-y) = f y := by
  have h0 : f 0 = 0 := by
    have := hf 0 0
    rw [add_zero, sub_zero] at this
    linarith
  refine ⟨h0, fun y => ?_⟩
  have := hf 0 y
  rw [zero_add, zero_sub] at this
  linarith

theorem polar_add_left3 (f : A → ℝ) (hf : ∀ x y, f (x + y) + f (x - y) = 2 * f x + 2 * f y) (u v y : A) :
    polarization f (u + v) y = polarization f u y + polarization f v y := by
  obtain ⟨h0, hneg⟩ := parallelogram_zero_and_even f hf
  obtain ⟨x, x', hu, hSubEq⟩ : ∃ x x' : A, x + x' = u ∧ x - x' = v :=
    ⟨(1 / 2 : ℚ) • (u + v), (1 / 2 : ℚ) • (u - v), by module, by module⟩
  subst hu hSubEq
  have e0 : x + x' + (x - x') = x + x := by abel
  rw [e0]
  have hPlusY : f (x + x' + y) + f (x - x' + y) = 2 * f (x + y) + 2 * f x' := by
    have := hf (x + y) x'
    rwa [show x + y + x' = x + x' + y by abel, show x + y - x' = x - x' + y by abel] at this
  have hPlusNegY : f (x + x' - y) + f (x - x' - y) = 2 * f (x - y) + 2 * f x' := by
    have := hf (x - y) x'
    rwa [show x - y + x' = x + x' - y by abel, show x - y - x' = x - x' - y by abel] at this
  have hDoubleX : f (x + x + y) + f y = 2 * f (x + y) + 2 * f x := by
    have := hf (x + y) x
    rwa [show x + y + x = x + x + y by abel, show x + y - x = y by abel] at this
  have hDoubleXNeg : f (x + x - y) + f (-y) = 2 * f (x - y) + 2 * f x := by
    have := hf (x - y) x
    rwa [show x - y + x = x + x - y by abel, show x - y - x = -y by abel] at this
  rw [hneg] at hDoubleXNeg
  unfold polarization
  linarith

theorem polar_self2 (f : A → ℝ) (hf : ∀ x y, f (x + y) + f (x - y) = 2 * f x + 2 * f y) (x : A) :
    polarization f x x = f x := by
  obtain ⟨h0, -⟩ := parallelogram_zero_and_even f hf
  have := hf x x
  rw [sub_self, h0] at this
  unfold polarization
  rw [sub_self, h0]
  linarith

theorem polarization_comm (f : A → ℝ) (hf : ∀ x y, f (x + y) + f (x - y) = 2 * f x + 2 * f y) (x y : A) :
    polarization f x y = polarization f y x := by
  obtain ⟨-, hneg⟩ := parallelogram_zero_and_even f hf
  unfold polarization
  rw [add_comm y x, show y - x = -(x - y) by abel, hneg]

def polarHom2 (f : A → ℝ) (hf : ∀ x y, f (x + y) + f (x - y) = 2 * f x + 2 * f y) (y : A) : A →+ ℝ :=
  AddMonoidHom.mk' (fun u => polarization f u y) (fun u v => polar_add_left3 f hf u v y)

def Index4 (f : A → ℝ) (hf : ∀ x y, f (x + y) + f (x - y) = 2 * f x + 2 * f y) : A →ₗ[ℚ] A →ₗ[ℚ] ℝ :=
  LinearMap.mk₂ ℚ (polarization f) (fun u v y => polar_add_left3 f hf u v y)
    (fun c u y => map_rat_smul (polarHom2 f hf y) c u)
    (fun u y z => by rw [polarization_comm f hf, polar_add_left3 f hf, polarization_comm f hf y, polarization_comm f hf z])
    (fun c u y => by
      rw [polarization_comm f hf, polarization_comm f hf u]
      exact map_rat_smul (polarHom2 f hf u) c y)

theorem polarBilin_apply (f : A → ℝ) (hf : ∀ x y, f (x + y) + f (x - y) = 2 * f x + 2 * f y) (x y : A) :
    Index4 f hf x y = polarization f x y := rfl

end MixedShimura2.levelCount.ParallelogramPolarization

namespace MixedShimura2.levelCount

open Filter Topology MixedShimura2.levelCount.ParallelogramPolarization

theorem quasi_quadratic_approximation_proof : MixedShimura2.Special2.ApproximateQuadraticFormPrinciple := by
  intro A _ _ h C hpos hC
  have hTwoHZeroLe : 2 * h 0 ≤ C := by
    have hCZero := hC 0 0
    rw [add_zero, sub_zero] at hCZero
    have := (abs_le.mp hCZero).1
    linarith
  have hCNonneg6 : 0 ≤ C := by linarith [hpos 0]
  have hDoubleDefect : ∀ x, |h (x + x) - 4 * h x| ≤ 3 * C / 2 := by
    intro x
    have h1 := hC x x
    rw [sub_self] at h1
    obtain ⟨a1, a2⟩ := abs_le.mp h1
    have := hpos 0
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  let g : ℕ → A → ℝ := fun n x => h ((2 ^ n : ℕ) • x) / 4 ^ n
  have hX : ∀ (n : ℕ) (x : A), (2 ^ (n + 1) : ℕ) • x = (2 ^ n : ℕ) • x + (2 ^ n : ℕ) • x := by
    intro n x
    rw [pow_succ, mul_two, add_nsmul]
  have hDistStep : ∀ x n, dist (g n x) (g (n + 1) x) ≤ 3 * C / 8 * (1 / 4) ^ n := by
    intro x n
    have e : g n x - g (n + 1) x = -(h ((2 ^ n : ℕ) • x + (2 ^ n : ℕ) • x) - 4 * h ((2 ^ n : ℕ) • x)) / 4 ^ (n + 1) := by
      simp only [g]
      rw [hX, pow_succ]
      field_simp
      ring
    rw [Real.dist_eq, e, abs_div, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 4 ^ (n + 1))]
    have := hDoubleDefect ((2 ^ n : ℕ) • x)
    rw [div_le_iff₀ (by positivity)]
    have e2 : 3 * C / 8 * (1 / 4 : ℝ) ^ n * 4 ^ (n + 1) = 3 * C / 2 := by
      rw [pow_succ, one_div, inv_pow]
      field_simp
      ring
    rw [e2]
    exact this
  have hcs : ∀ x, CauchySeq (fun n => g n x) := fun x =>
    cauchySeq_of_le_geometric (1 / 4) (3 * C / 8) (by norm_num) (hDistStep x)
  let f : A → ℝ := fun x => limUnder atTop (fun n => g n x)
  have ht : ∀ x, Tendsto (fun n => g n x) atTop (𝓝 (f x)) := fun x => (hcs x).tendsto_limUnder
  have hnn : ∀ x, 0 ≤ f x := fun x =>
    ge_of_tendsto' (ht x) (fun n => div_nonneg (hpos _) (by positivity))
  have hFHClose : ∀ x, |f x - h x| ≤ C := by
    intro x
    have := dist_le_of_le_geometric_of_tendsto₀ (1 / 4) (3 * C / 8) (by norm_num) (hDistStep x) (ht x)
    have hGZeroEq : g 0 x = h x := by simp [g]
    rw [hGZeroEq, Real.dist_eq, abs_sub_comm] at this
    have hGeomSum : 3 * C / 8 / (1 - 1 / 4 : ℝ) = C / 2 := by ring
    rw [hGeomSum] at this
    linarith
  have hParallelogram : ∀ x y, f (x + y) + f (x - y) = 2 * f x + 2 * f y := by
    intro x y
    have hTendsto : Tendsto (fun n => g n (x + y) + g n (x - y) - 2 * g n x - 2 * g n y) atTop
        (𝓝 (f (x + y) + f (x - y) - 2 * f x - 2 * f y)) :=
      ((((ht _).add (ht _)).sub ((ht x).const_mul 2)).sub ((ht y).const_mul 2))
    have t0 : Tendsto (fun n : ℕ => C * (1 / 4 : ℝ) ^ n) atTop (𝓝 0) := by
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
        (by norm_num : (1 / 4 : ℝ) < 1)).const_mul C
      rwa [mul_zero] at this
    have hTendstoZero : Tendsto (fun n => g n (x + y) + g n (x - y) - 2 * g n x - 2 * g n y) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun n => ?_) t0
      have e : g n (x + y) + g n (x - y) - 2 * g n x - 2 * g n y =
          (h ((2 ^ n : ℕ) • x + (2 ^ n : ℕ) • y) + h ((2 ^ n : ℕ) • x - (2 ^ n : ℕ) • y)
            - 2 * h ((2 ^ n : ℕ) • x) - 2 * h ((2 ^ n : ℕ) • y)) / 4 ^ n := by
        simp only [g]
        rw [smul_add, smul_sub]
        field_simp
      rw [Real.norm_eq_abs, e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4 ^ n),
        div_le_iff₀ (by positivity)]
      have e2 : C * (1 / 4 : ℝ) ^ n * 4 ^ n = C := by
        rw [one_div, inv_pow]
        field_simp
      rw [e2]
      exact hC _ _
    have := tendsto_nhds_unique hTendsto hTendstoZero
    linarith
  refine ⟨Index4 f hParallelogram, fun x y => ?_, fun x => ?_⟩
  · rw [polarBilin_apply, polarBilin_apply, polarization_comm f hParallelogram]
  · rw [polarBilin_apply, polar_self2 f hParallelogram]
    exact ⟨hnn x, hFHClose x⟩

end MixedShimura2.levelCount

end
