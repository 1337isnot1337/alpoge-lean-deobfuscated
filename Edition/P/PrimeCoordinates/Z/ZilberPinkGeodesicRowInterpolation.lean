/- Reading edition
This is a mirrored copy of the geodesic row-mixing file. It proves that mixed rows give
geodesic points with Gaussian moments, controlled norms and distances, and it proves
bounds on the error of interpolated constrained rows.
-/

module

public import P.PrimeCoordinates.P.PrimeShiftInvariantBranchPointsPart2
import P.PrimeCoordinates.I.IndependenceAndDeterminacy
import P.PrimeCoordinates.W.WeightedSupportGaussianMomentsPart2

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.WeightedStepFiberCompatibility
open MetricCone EquivariantIndependence
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {n : ℕ} {η l : ℝ}

theorem geodesicPoint_eq_mixRows (x y : LevelFunction W n) {α : ℝ} (hα : 0 ≤ α) (E : SampleDomain → ZMod (p ^ n)) :
    geodesicPoint α (x E) (y E) = mixRows x y α.toNNReal E := by
  rw [geodesicPoint, mixRows, NNReal.sub_def, NNReal.coe_one, Real.coe_toNNReal _ hα]

theorem mixRows_one (x y : LevelFunction W n) : mixRows x y 1 = y := funext fun E => by simp [mixRows]

theorem exists_jointly_surjective_system {E : SampleDomain → ZMod (p ^ n)} (hE : Uniform2 E) :
    ∃ E' : SampleDomain → ZMod (p ^ n), Uniform2 (pair2 E E') := by
  obtain ⟨E', hRenamed, hind⟩ := exists_nondegenerate_indep (ZMod (p ^ n)) hE.1
  exact ⟨E', nondegenerate_pair_iff.2 ⟨hE, hRenamed, hind.symm⟩⟩

variable [W.IsDense] {D : WeightedSupportSystem W}

theorem hasGaussianMoments_zero (D : WeightedSupportSystem W) (hp : 3 ≤ p) : HasGaussianMoments (0 : W.M.F) := by
  simpa using D.gaussian_moments_and_box hp
    (nondegenerate_coord_family (Fact.out : p.Prime).two_le (σ := Empty) Function.Embedding.ofIsEmpty) 0 (·.elim)

theorem scaled_shift_norm_sq {x y : LevelFunction W n} (hx : EquivariantPolarFamily x) (hy : Eqv y) {E₁ E₂ : SampleDomain → ZMod (p ^ n)}
    (hE : Uniform2 (pair2 E₁ E₂)) (s : ℤ) :
    norm2 (x (linearCombo E₁ E₂ s) ⊞₂ y E₂) ^ 2 = norm2 (x E₁) ^ 2 + norm2 (y E₂) ^ 2 := by
  obtain ⟨hL, h₂, hind⟩ := nondegenerate_pair_iff.1 (nondegenerate_line_point_pair hE s)
  have key := (indep_product_formulas hind (hx.outputNode _ hL) (fun q _ => (gram_zero_left4 q).le)
    (by simpa using hx.outputNode _ hL) (hx.eqv.perm_apply_eq_of_fixes_torsion hL) (stabilizer_fixed_closed_subcone _).1.zero (hy.perm_apply_eq_of_fixes_torsion h₂)
    (stabilizer_fixed_closed_subcone _).1.zero).1
  have e := norm_eq_of_equivariant_nondegenerate hx.eqv hL (nondegenerate_pair_iff.1 hE).1
  simp only [box_zero, norm2] at key e ⊢; rw [key, e]

variable (T : IntervalDimensionModel D n η l) {j : ℕ}

theorem hasGaussianMoments_growth_level (hp : 3 ≤ p) (hj : j ≤ n) {E : SampleDomain → ZMod (p ^ n)} (hE : Uniform2 E) :
    HasGaussianMoments (T.G j E) := by
  obtain ⟨E', hRenamed⟩ := exists_jointly_surjective_system hE
  rcases hj.lt_or_eq with h | rfl
  · simpa [mixRows] using (T.gaussian_moments_and_box j h 0 zero_le_one E E' hRenamed).1
  · cases j with
    | zero => rw [T.generator_zero_level]; exact hasGaussianMoments_zero D hp
    | succ m => simpa [mixRows_one] using (T.gaussian_moments_and_box m m.lt_succ_self 1 le_rfl E E' hRenamed).1

variable (hj : j < n)
include hj

omit [W.IsDense] in
theorem growth_geodesic_moments_and_bounds (h : WindowParameterBounds p η l) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) {E : SampleDomain → ZMod (p ^ n)}
    (hE : Uniform2 E) : HasGaussianMoments (geodesicPoint α (T.G j E) (T.G (j + 1) E)) ∧
      norm2 (geodesicPoint α (T.G j E) (T.G (j + 1) E)) ^ 2 ≤ (j + 1) * dyadicScale η ∧
      dist (geodesicPoint α (T.G j E) (T.G (j + 1) E)) (T.G (j + 1) E) ^ 2 = (1 - α) ^ 2 * dyadicScale η := by
  have ha := Real.toNNReal_le_one.2 hα.2
  have m := T.gram_mix_rows j hj _ ha _ ha E hE
  have m1 := T.gram_mix_rows j hj _ ha 1 le_rfl E hE
  have o := T.gram_mix_rows j hj 1 le_rfl 1 le_rfl E hE
  rw [mixRows_one] at m1 o
  rw [geodesicPoint_eq_mixRows _ _ hα.1, dist_sq_eq_norm_sq_sub_inner, ← inner_self, ← inner_self, m, m1, o, Real.coe_toNNReal _ hα.1]
  refine ⟨(T.gaussian_moments_and_box j hj _ ha E _ (exists_jointly_surjective_system hE).choose_spec).1, ?_, by push_cast; ring⟩
  have hScaleNonneg : 0 ≤ dyadicScale η := by linarith [h.variance_le_two.1, h.hEtaNonneg3]
  nlinarith [mul_nonneg (mul_nonneg hα.1 (sub_nonneg.2 hα.2)) hScaleNonneg, mul_nonneg (sub_nonneg.2 hα.2) hScaleNonneg]

variable {E₁ E₂ : SampleDomain → ZMod (p ^ n)} (hE : Uniform2 (pair2 E₁ E₂))
include hE

omit [W.IsDense] in
theorem three_sample_row_interpolation (hp : 7 ≤ p) {r : LevelFunction W n} (hr : r = T.f j ∨ r = T.G (j + 1)) :
    let x := fun v : Fin 3 => l.toNNReal • r (linearCombo E₁ E₂ (sampleDegrees v)) ⊞₂ l.toNNReal • T.G j E₂
    let u := hDataZ p (fun v => (sampleDegrees v : ℤ)) x 6
    InFixedPolar u ∧ cut2 W (upperLevel η l) u = T.q j (linearCombo E₁ E₂ 6) ⊞₂ upperScaleNN η l • T.G j E₂ ∧
    ∀ {Δ : Type} (Z : SampleDomain → Δ) (y : Fin 3 → W.M.F), Indep (pair2 E₁ E₂) Z → (∀ v, Invariant2 Z (y v)) →
      hDataZ p (fun v => (sampleDegrees v : ℤ)) (fun v => x v ⊞₂ y v) 6 = u ⊞₂ hDataZ p (fun v => (sampleDegrees v : ℤ)) y 6 := by
  intro x u
  have hBranchSix : branchSpace p 6 = ((6 : ZMod p) : OnePoint (ZMod p)) := by simp [branchSpace]
  have hShiftInv : PrimeShiftInvariant r (T.G j) := by
    rcases hr with rfl | rfl; exacts [T.prepend_box_up_shear_invariant j hj, T.shiftByPMul j hj]
  have hShiftedNode := (hShiftInv.smul l.toNNReal).shiftedStep_at_integer_node hE
  have hu : u = fibreInterp p (zeroTwoThreePoints p) (component2 (LevelFunction.mul l.toNNReal r) (LevelFunction.mul l.toNNReal (T.G j)) E₁ E₂)
      (6 : ZMod p) := by rw [← hBranchSix, ← sample_nodes_eq_zero_two_three]; exact integer_interp_eq_fibre_interp (fun i => hShiftedNode _) 6
  obtain ⟨split, outputNode, hSplitProp⟩ := T.endpoint_row_pair_estimate j hj r hr E₁ E₂ hE
  have hShiftedSix := (show PrimeShiftInvariant (T.q j) (LevelFunction.mul (upperThreshold η l) (T.G j)) from T.prime_shift_invariant j hj).shiftedStep_at_integer_node hE 6
  rw [hBranchSix] at hShiftedSix
  refine ⟨hu ▸ outputNode, by rw [hu]; exact hSplitProp.trans hShiftedSix, fun {Δ} Z y hDataZ hy => ?_⟩
  have inj := nodeIndex_cast_injective (sample_degrees_injective_mod_prime (p := p) hp)
  let w := Function.extend (fun i => branchSpace p (sampleDegrees i : ℤ)) y 0
  have fix : ∀ t ∈ zeroTwoThreePoints p, Invariant2 Z (w t) := fun t _ => by
    classical
    simp only [w, Function.extend_def]
    split_ifs
    exacts [hy _, (stabilizer_fixed_closed_subcone Z).1.zero]
  rw [integer_interp_eq_fibre_interp (w := fun t => component2 (LevelFunction.mul l.toNNReal r) (LevelFunction.mul l.toNNReal (T.G j)) E₁ E₂ t ⊞₂ w t)
      (fun i => congrArg₂ (· ⊞₂ ·) (hShiftedNode _) (inj.extend_apply y 0 i)),
    integer_interp_eq_fibre_interp (w := w) (fun i => inj.extend_apply y 0 i), sample_nodes_eq_zero_two_three, hBranchSix, split Z w _ _ hDataZ fix, hu]

variable {k : ℕ} {c : Fin k → ℤ} (hk : 3 ≤ k) (hc : Function.Injective fun i => (c i : ZMod p))
include hk hc

theorem row_interpolation_of_alpha_lower (h : WindowParameterBounds p η l) {α : ℝ} (hα : 2 * Real.exp (dyadicScale η) / k ≤ α) (hα₁ : α ≤ 1) (s : ℤ) :
    let x := fun v : Fin k =>
      lowerScaleNN η l • (geodesicPoint α (T.G j (linearCombo E₁ E₂ (c v))) (T.G (j + 1) (linearCombo E₁ E₂ (c v))) ⊞₂ T.G j E₂)
    (∀ v, (k * norm2 (x v)) ^ 2 - norm2 (hDataZ p c x s) ^ 2 ≤ 2 * k * lo η l * (upperWindow η l - lo η l)) ∧
    dist (((k : ℝ≥0) * lowerScaleNN η l)⁻¹ • hDataZ p c x s)
      (geodesicPoint (α - 1 / k) (T.G j (linearCombo E₁ E₂ s)) (T.G (j + 1) (linearCombo E₁ E₂ s)) ⊞₂
        geodesicPoint (1 / k) (T.G j E₂) (T.G (j + 1) E₂)) ≤ η * √(2 * dyadicScale η) / k := by
  intro x
  have kpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hInvKLeAlpha : 1 / (k : ℝ) ≤ α :=
    (div_le_div_of_nonneg_right (by linarith [Real.add_one_le_exp (dyadicScale η), h.variance_le_two.1, h.hEtaNonneg3])
      kpos.le).trans hα
  have α0 : 0 ≤ α := (one_div_pos.2 kpos).le.trans hInvKLeAlpha
  have hCoeToNNReal := Real.coe_toNNReal _ α0
  have ha := Real.toNNReal_le_one.2 hα₁
  have card := card_prime_projective_line hc
  obtain ⟨n1, -, d1⟩ := T.mix_rows_large_set_estimate j hj _ ha (threeBranchMatrices p c) E₁ E₂ (branchSpace p s) hE
    (by rw [card, hCoeToNNReal]; exact (div_le_iff₀' kpos).1 hα)
  have sh : PrimeShiftInvariant (mixRows (T.G j) (T.G (j + 1)) α.toNNReal) (T.G j) := T.mix_rows_shift_add j hj _ ha
  have hSmulEq : ∀ i, lowerScaleNN η l • component2 (mixRows (T.G j) (T.G (j + 1)) α.toNNReal) (T.G j) E₁ E₂ (branchSpace p (c i)) =
      x i := fun i => by rw [sh.shiftedStep_at_integer_node hE, ← geodesicPoint_eq_mixRows _ _ α0]
  have m1 := (T.mix_rows_admissible_and_bounds j hj _ ha).1
  have hMono := T.up_symmetric j hj.le
  rw [integer_interp_eq_fibre_interp
    (w := fun t => lowerScaleNN η l • component2 (mixRows (T.G j) (T.G (j + 1)) α.toNNReal) (T.G j) E₁ E₂ t) hSmulEq]
  rw [card] at n1 d1
  refine ⟨fun v => ?_, ?_⟩
  · dsimp only at n1; simp only [lowerScaleNN] at *
    rw [n1, ← hSmulEq v, normOf_smul, normOf_smul, mul_pow, mul_pow, mul_pow, sh.shiftedStep_at_integer_node hE, sh.shiftedStep_at_integer_node hE,
      scaled_shift_norm_sq m1 hMono.eqv hE, scaled_shift_norm_sq m1 hMono.eqv hE, hCoeToNNReal]
    have b : 0 ≤ lo η l ∧ lo η l ≤ upperWindow η l := by
      unfold lo upperWindow; constructor <;> nlinarith [h.routing_lower_bound, h.hEtaNonneg3, h.eta_lt_quarter]
    have : 0 ≤ lo η l * (upperWindow η l - lo η l) := mul_nonneg b.1 (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left hα₁ (mul_nonneg kpos.le this)]
  · have sub : α.toNNReal - (k : ℝ≥0)⁻¹ = (α - 1 / k).toNNReal := by
      rw [NNReal.sub_def, NNReal.coe_inv, NNReal.coe_natCast, hCoeToNNReal, one_div]
    have inv : (k : ℝ≥0)⁻¹ = (1 / (k : ℝ)).toNNReal := by
      rw [one_div, ← NNReal.coe_natCast, ← NNReal.coe_inv, Real.toNNReal_coe]
    have hsub : α.toNNReal - (k : ℝ≥0)⁻¹ ≤ 1 := tsub_le_self.trans ha
    have hInvKProp := T.mix_rows_admissible_and_bounds j hj (k : ℝ≥0)⁻¹
      (inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ k by omega)))
    have hTrans := PrimeShiftInvariant.trans (fun L L' => T.mix_rows_shift_add j hj _ hsub L L')
      (T.mix_rows_admissible_and_bounds j hj _ hsub).1.eqv hMono hInvKProp.1.eqv hInvKProp.2.2
    rwa [hTrans.shiftedStep_at_integer_node hE, sub, inv, ← geodesicPoint_eq_mixRows _ _ (sub_nonneg.2 hInvKLeAlpha),
      ← geodesicPoint_eq_mixRows _ _ (by positivity)] at d1

omit [W.IsDense] in
theorem q_row_interpolation_dist_le (s : ℤ) :
    dist (hDataZ p c (fun v => T.q j (linearCombo E₁ E₂ (c v)) ⊞₂ upperScaleNN η l • T.G j E₂) s)
      ((k : ℝ≥0) • (T.q j (linearCombo E₁ E₂ s) ⊞₂ upperScaleNN η l • T.G j E₂)) ≤ 7 * l * √(dyadicScale η) := by
  have sh : PrimeShiftInvariant (T.q j) (LevelFunction.mul (upperThreshold η l) (T.G j)) := T.prime_shift_invariant j hj
  have card := card_prime_projective_line hc
  have key := T.three_point_set_estimate j hj (threeBranchMatrices p c) E₁ E₂ (branchSpace p s) hE (by rw [card]; exact hk)
  dsimp only at key
  rw [card, sh.shiftedStep_at_integer_node hE] at key
  rwa [integer_interp_eq_fibre_interp (w := component2 (T.q j) (LevelFunction.mul (upperThreshold η l) (T.G j)) E₁ E₂)
    (z := fun v => T.q j (linearCombo E₁ E₂ (c v)) ⊞₂ upperScaleNN η l • T.G j E₂) (fun i => sh.shiftedStep_at_integer_node hE (c i)) s]

end AuxiliaryTheory.PrimeCoordinates.WeightedStepFiberCompatibility
