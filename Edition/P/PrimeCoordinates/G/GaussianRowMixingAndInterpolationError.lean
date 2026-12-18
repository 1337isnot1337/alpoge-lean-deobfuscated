/- Reading edition
Proves Gaussian moment and metric bounds on T.G j to T.G (j+1) geodesics under
WindowParams. Gives 3-sample interpolation at 6 for p ≥ 7, k-point geodesic bounds for k
≥ 3 and 2 exp(windowLogWidth η)/k ≤ α ≤ 1, and a 7 l √(windowLogWidth η) T.q error bound.
-/

module

public import P.PrimeCoordinates.P.PrimeShiftInvariantLineInterpolation
import P.PrimeCoordinates.I.IndependenceAndGridBoundaryShifts
import P.PrimeCoordinates.G.GaussianMomentsOfWeightedSupportSums

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.WeightedStepFiberCompatibility
open MetricCone EquivariantIndependence
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {n : ℕ} {η l : ℝ}

theorem geodesicPoint_eq_mixRows (x y : LevelFunction W n) {α : ℝ} (hα : 0 ≤ α) (E : SampleDomain → ZMod (p ^ n)) :
    geodesicPoint α (x E) (y E) = mixRows x y α.toNNReal E := by
  lift α to ℝ≥0 using hα
  rw [geodesicPoint, mixRows, Real.toNNReal_coe]
  rfl
theorem mixRows_one (x y : LevelFunction W n) : mixRows x y 1 = y := funext fun E => by simp [mixRows]

theorem exists_jointly_uniform_partner {E : SampleDomain → ZMod (p ^ n)} (hE : Uniform2 E) : ∃ E' : SampleDomain → ZMod (p ^ n), Uniform2 (pair2 E E') :=
  let ⟨E', u, ind⟩ := exists_uniform_indep (ZMod (p ^ n)) hE.1
  ⟨E', uniform_pair_iff.2 ⟨hE, u, ind.symm⟩⟩

variable [W.IsDense] {D : WeightedSupportSystem W}
theorem hasGaussianMoments_zero (D : WeightedSupportSystem W) (hp : 3 ≤ p) : HasGaussianEvenMomentBounds (0 : W.M.F) := by
  obtain ⟨E, -, -, hE, -⟩ := exists_disjoint_uniform_copy (Empty → ZMod p) ∅
  simpa [coneSum] using D.hasGaussianMoments_coneSum hp (E := fun α ω => E ω α) hE (fun _ => 0) fun α => α.elim

theorem scaled_shift_norm_sq {x y : LevelFunction W n} (hx : EquivariantPolarFamily x) (hy : Eqv y) {E₁ E₂ : SampleDomain → ZMod (p ^ n)} (hE : Uniform2 (pair2 E₁ E₂))
    (s : ℤ) : norm2 (x (linearCombo E₁ E₂ s) ⊞₂ y E₂) ^ 2 = norm2 (x E₁) ^ 2 + norm2 (y E₂) ^ 2 := by
  obtain ⟨u₁, hUniformE2, ind⟩ := uniform_pair_iff.1 (nondegenerate_line_point_pair hE s)
  rw [normOf_box_sq, gram_eq_zero_of_indep ind (hx.inFixedPolar _ u₁) (hx.eqv.invariant_of_uniform u₁) (hy.invariant_of_uniform hUniformE2),
    norm_eq_of_equivariant_nondegenerate hx.eqv u₁ (uniform_pair_iff.1 hE).1, mul_zero, add_zero]

variable (T : IntervalDimensionModel D n η l) {j : ℕ}

theorem hasGaussianMoments_growth_level (hp : 3 ≤ p) (hj : j ≤ n) {E : SampleDomain → ZMod (p ^ n)} (hE : Uniform2 E) : HasGaussianEvenMomentBounds (T.G j E) := by
  obtain _ | j := j
  · exact T.generator_zero_level E ▸ hasGaussianMoments_zero D hp
  · obtain ⟨E', hPairUniform⟩ := exists_jointly_uniform_partner hE
    exact mixRows_one (T.G j) (T.G (j + 1)) ▸ (T.gaussian_moments_and_box j hj 1 le_rfl E E' hPairUniform).1

variable (hj : j < n)
include hj

omit [W.IsDense] in
theorem growth_geodesic_moments_and_bounds (h : WindowParams p η l) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) {E : SampleDomain → ZMod (p ^ n)} (hE : Uniform2 E) :
    HasGaussianEvenMomentBounds (geodesicPoint α (T.G j E) (T.G (j + 1) E)) ∧ norm2 (geodesicPoint α (T.G j E) (T.G (j + 1) E)) ^ 2 ≤ (j + 1) * windowLogWidth η ∧
      dist (geodesicPoint α (T.G j E) (T.G (j + 1) E)) (T.G (j + 1) E) ^ 2 = (1 - α) ^ 2 * windowLogWidth η := by
  have le : α.toNNReal ≤ 1 := Real.toNNReal_le_one.2 hα.2
  have w₀ : 0 ≤ windowLogWidth η := by linarith [h.windowLogWidth_bounds.1, h.eta_pos]
  obtain ⟨E', hPairUniform⟩ := exists_jointly_uniform_partner hE
  have self := T.gram_mix_rows j hj _ le _ le E hE
  have top := T.gram_mix_rows j hj _ le 1 le_rfl E hE
  rw [inner_self, Real.coe_toNNReal _ hα.1] at self
  rw [mixRows_one, Real.coe_toNNReal _ hα.1, NNReal.coe_one] at top
  rw [geodesicPoint_eq_mixRows _ _ hα.1, dist_sq_eq_norm_sq_sub_inner, self, top, (T.gram_partition_generator (j + 1) hj E hE).2]
  refine ⟨(T.gaussian_moments_and_box j hj _ le E E' hPairUniform).1, mul_le_mul_of_nonneg_right ?_ w₀, ?_⟩
  · nlinarith [hα.1, hα.2]
  · push_cast
    ring

variable {E₁ E₂ : SampleDomain → ZMod (p ^ n)} (hE : Uniform2 (pair2 E₁ E₂))
include hE

omit [W.IsDense] in
theorem three_sample_row_interpolation (hp : 7 ≤ p) {r : LevelFunction W n} (hr : r = T.f j ∨ r = T.G (j + 1)) :
    let x := fun v : Fin 3 => l.toNNReal • r (linearCombo E₁ E₂ (sampleDegrees v)) ⊞₂ l.toNNReal • T.G j E₂
    let u := fiberInterpInt p (fun v => (sampleDegrees v : ℤ)) x 6
    InFixedPolar u ∧ cut2 W (upperLevel η l) u = T.q j (linearCombo E₁ E₂ 6) ⊞₂ upperScaleNN η l • T.G j E₂ ∧
    ∀ {Δ : Type} (Z : SampleDomain → Δ) (y : Fin 3 → W.M.F), Indep (pair2 E₁ E₂) Z → (∀ v, Invariant2 Z (y v)) →
      fiberInterpInt p (fun v => (sampleDegrees v : ℤ)) (fun v => x v ⊞₂ y v) 6 = u ⊞₂ fiberInterpInt p (fun v => (sampleDegrees v : ℤ)) y 6 := by
  intro x u
  have shift : PrimeShiftInvariant r (T.G j) := by
    rcases hr with rfl | rfl
    exacts [T.prepend_box_up_shear_invariant j hj, T.shiftAdd j hj]
  have label : ∀ v, projectivePairSum (LevelFunction.mul l.toNNReal r) (LevelFunction.mul l.toNNReal (T.G j)) E₁ E₂ (primeFieldNode p (sampleDegrees v)) = x v := fun v =>
    (shift.smul l.toNNReal).shiftedStep_at_integer_node hE _
  have hSixEq : primeFieldNode p 6 = (6 : ZMod p) := by simp [primeFieldNode]
  obtain ⟨split, inFixedPolar, cut⟩ := T.endpoint_row_pair_estimate j hj r hr E₁ E₂ hE
  have hu := integer_interp_eq_fibre_interp label 6
  refine ⟨?_, ?_, fun Z y hIndep hy => ?_⟩
  · rwa [← sample_nodes_eq_zero_two_three, ← hSixEq, ← hu] at inFixedPolar
  · rwa [← sample_nodes_eq_zero_two_three, ← hSixEq, ← hu, PrimeShiftInvariant.shiftedStep_at_integer_node (T.prime_shift_invariant j hj) hE] at cut
  · have ext := (nodeIndex_cast_injective (sample_degrees_injective_mod_prime hp)).extend_apply y fun _ => 0
    rw [integer_interp_eq_fibre_interp (w := fun v => _ ⊞₂ _) fun v => congrArg₂ (· ⊞₂ ·) (label v) (ext v), integer_interp_eq_fibre_interp ext]
    refine (split Z _ _ _ hIndep fun v hvMem => ?_).trans (congrArg (· ⊞₂ _) hu.symm)
    obtain ⟨i, rfl⟩ : ∃ i, primeFieldNode p (sampleDegrees i) = v := by simpa [intNodeFinset] using hvMem
    exact (ext i).symm ▸ hy i

variable {k : ℕ} {c : Fin k → ℤ} (hk : 3 ≤ k) (hc : Function.Injective fun i => (c i : ZMod p))
include hk hc

theorem row_interpolation_of_alpha_lower (h : WindowParams p η l) {α : ℝ} (hα : 2 * Real.exp (windowLogWidth η) / k ≤ α) (hα₁ : α ≤ 1) (s : ℤ) :
    let x := fun v : Fin k =>
      lowerScaleNN η l • (geodesicPoint α (T.G j (linearCombo E₁ E₂ (c v))) (T.G (j + 1) (linearCombo E₁ E₂ (c v))) ⊞₂ T.G j E₂)
    (∀ v, (k * norm2 (x v)) ^ 2 - norm2 (fiberInterpInt p c x s) ^ 2 ≤ 2 * k * lo η l * (upperWindow η l - lo η l)) ∧
    dist (((k : ℝ≥0) * lowerScaleNN η l)⁻¹ • fiberInterpInt p c x s)
      (geodesicPoint (α - 1 / k) (T.G j (linearCombo E₁ E₂ s)) (T.G (j + 1) (linearCombo E₁ E₂ s)) ⊞₂
        geodesicPoint (1 / k) (T.G j E₂) (T.G (j + 1) E₂)) ≤ η * √(2 * windowLogWidth η) / k := by
  intro x
  have k₃ : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have k₀ : (0 : ℝ) < k := by linarith
  have hLoNonneg2 : 0 ≤ lo η l := mul_nonneg (by linarith [h.two_le_l]) (by linarith [h.eta_lt_quarter])
  have hLoLe : lo η l ≤ upperWindow η l := by rw [lo, upperWindow]; nlinarith [h.eta_pos, h.two_le_l]
  have inv : 1 / k ≤ α := by
    refine le_trans (div_le_div_of_nonneg_right ?_ k₀.le) hα
    linarith [Real.one_le_exp (show 0 ≤ windowLogWidth η by linarith [h.windowLogWidth_bounds.1, h.eta_pos])]
  have inv₀ : (0 : ℝ) ≤ 1 / k := by positivity
  lift α to ℝ≥0 using inv₀.trans inv
  have le : α ≤ 1 := by exact_mod_cast hα₁
  have coe_inv : (1 / k : ℝ) = ((k : ℝ≥0)⁻¹ : ℝ≥0) := by simp
  have inv' : (k : ℝ≥0)⁻¹ ≤ α := by rwa [coe_inv, NNReal.coe_le_coe] at inv
  obtain ⟨hPolarMix, -, -⟩ := T.equivariant_polar_family_of_weights j hj α le
  have low := T.G_equivariant j hj.le
  have label : ∀ t, projectivePairSum (mixRows (T.G j) (T.G (j + 1)) α) (T.G j) E₁ E₂ (primeFieldNode p t) =
      mixRows (T.G j) (T.G (j + 1)) α (linearCombo E₁ E₂ t) ⊞₂ T.G j E₂ := PrimeShiftInvariant.shiftedStep_at_integer_node (T.mix_rows_shift_add j hj α le) hE
  have hx : ∀ v, x v = lowerScaleNN η l • (mixRows (T.G j) (T.G (j + 1)) α (linearCombo E₁ E₂ (c v)) ⊞₂ T.G j E₂) := fun v => by
    simp only [x, geodesicPoint_eq_mixRows _ _ α.coe_nonneg, Real.toNNReal_coe]
  obtain ⟨norm, -, hDistLe⟩ := T.mix_rows_large_set_estimate j hj α le (intNodeFinset p c) E₁ E₂ (primeFieldNode p s) hE
    (by rw [card_intNodeFinset hc, mul_comm (k : ℝ)]; exact (div_le_iff₀ k₀).1 hα)
  rw [← integer_interp_eq_fibre_interp (z := x) fun v => by rw [hx, label]; rfl, card_intNodeFinset hc] at norm hDistLe
  refine ⟨fun v => ?_, ?_⟩
  · have hSqEq : norm2 (x v) ^ 2 = norm2 ((lo η l).toNNReal •
        projectivePairSum (mixRows (T.G j) (T.G (j + 1)) α) (T.G j) E₁ E₂ (primeFieldNode p s)) ^ 2 := by
      rw [hx, label, normOf_smul, normOf_smul, mul_pow, mul_pow, scaled_shift_norm_sq hPolarMix low.eqv hE, scaled_shift_norm_sq hPolarMix low.eqv hE, lowerScaleNN]
    have hProdNonneg : 0 ≤ 2 * k * lo η l * (upperWindow η l - lo η l) := by have := sub_nonneg.2 hLoLe; positivity
    rw [mul_pow, hSqEq, norm]
    nlinarith [mul_le_mul_of_nonneg_left hα₁ hProdNonneg, pow_le_pow_left₀ hLoNonneg2 hLoLe 2]
  · obtain ⟨hPolarDiff, -, -⟩ := T.equivariant_polar_family_of_weights j hj (α - (k : ℝ≥0)⁻¹) (tsub_le_self.trans le)
    obtain ⟨hPolarInvK, -, above⟩ := T.equivariant_polar_family_of_weights j hj (k : ℝ≥0)⁻¹ (inv'.trans le)
    have shift := PrimeShiftInvariant.trans (T.mix_rows_shift_add j hj _ (tsub_le_self.trans le)) hPolarDiff.eqv low hPolarInvK.eqv above
    rw [shift.shiftedStep_at_integer_node hE] at hDistLe
    rwa [coe_inv, ← NNReal.coe_sub inv', geodesicPoint_eq_mixRows _ _ (NNReal.coe_nonneg _), geodesicPoint_eq_mixRows _ _ (NNReal.coe_nonneg _),
      Real.toNNReal_coe, Real.toNNReal_coe]

omit [W.IsDense] in
theorem q_row_interpolation_dist_le (s : ℤ) : dist (fiberInterpInt p c (fun v => T.q j (linearCombo E₁ E₂ (c v)) ⊞₂ upperScaleNN η l • T.G j E₂) s)
    ((k : ℝ≥0) • (T.q j (linearCombo E₁ E₂ s) ⊞₂ upperScaleNN η l • T.G j E₂)) ≤ 7 * l * √(windowLogWidth η) := by
  have label := PrimeShiftInvariant.shiftedStep_at_integer_node (y := LevelFunction.mul (upperThreshold η l) (T.G j)) (T.prime_shift_invariant j hj) hE
  have hDistLe := T.q_fibreInterp_dist_le j hj (intNodeFinset p c) E₁ E₂ (primeFieldNode p s) hE ((card_intNodeFinset hc).symm ▸ hk)
  dsimp only at hDistLe
  rwa [← integer_interp_eq_fibre_interp fun v => label (c v), card_intNodeFinset hc, label] at hDistLe

end AuxiliaryTheory.PrimeCoordinates.WeightedStepFiberCompatibility
