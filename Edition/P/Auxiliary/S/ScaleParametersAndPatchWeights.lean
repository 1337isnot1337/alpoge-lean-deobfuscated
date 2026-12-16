/- Reading edition
Bounds window scales and their log ratio for 0 < η < 1/4 and truncation error by the
fourth moment. Defines lo-scaled patch weights, derives Gram and mass sums, and proves
PrimePowerCombinationLaws for combinationFromSystem when 0 < x and upperWindow η x ≤ l.
-/

module

public import P.Auxiliary.P.PrimePowerFiltrationCombinationLaws

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace AuxiliaryTheory.GrowthScaleModels.ElementaryShear
open MetricCone PrimeCoordinates

section Windows
variable {η x : ℝ}

theorem lo_pos (hη : η < 1 / 4) (hx : 0 < x) : 0 < lo η x := mul_pos hx (by linarith)

theorem lo_le_upper (hη : 0 < η) (hx : 0 < x) : lo η x ≤ upperWindow η x := mul_le_mul_of_nonneg_left (by linarith) hx.le

theorem log_nonneg2 (hη : 0 < η) (hEtaLtQuarter : η < 1 / 4) : 0 ≤ windowLogWidth η :=
  Real.log_nonneg ((one_le_div (by linarith)).2 (by linarith))

theorem exp_windowLogRatio_le (hη : 0 < η) (hEtaLtQuarter : η < 1 / 4) : Real.exp (windowLogWidth η) ≤ 1 + η := by
  rw [windowLogWidth, Real.exp_log (div_pos (by linarith) (by linarith)), div_le_iff₀ (by linarith)]
  nlinarith

theorem windowLogRatio_le_one (hη : 0 < η) (hEtaLtQuarter : η < 1 / 4) : windowLogWidth η ≤ 1 := by
  linarith [Real.add_one_le_exp (windowLogWidth η), exp_windowLogRatio_le hη hEtaLtQuarter]

theorem upper_sub_lo_le (hη : 0 < η) (hEtaLtQuarter : η < 1 / 4) (hx : 0 < x) :
    upperWindow η x - lo η x ≤ (1 + η) * lo η x * windowLogWidth η := by
  have hl := lo_pos hEtaLtQuarter hx
  have hw := log_nonneg2 hη hEtaLtQuarter
  have ratio : upperWindow η x = lo η x * Real.exp (windowLogWidth η) := by
    rw [windowLogWidth, Real.exp_log (div_pos (by linarith) (by linarith)), lo, upperWindow, mul_assoc,
      mul_div_cancel₀ _ (by linarith)]
  have conv : Real.exp (windowLogWidth η) - 1 ≤ Real.exp (windowLogWidth η) * windowLogWidth η := by
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-windowLogWidth η)) (Real.exp_pos (windowLogWidth η)).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h
    linarith
  have := mul_le_mul_of_nonneg_right (exp_windowLogRatio_le hη hEtaLtQuarter) hw
  rw [ratio]
  nlinarith
end Windows

theorem dist_truncate_sq_le_moment {L : Type*} [CompleteValuedLattice L] (x : Filtration2 L) (A : ℝ≥0)
    (int : Integrable (fun t : ℝ => t ^ (2 * 2)) x.marginalMeasure) :
    (A * dist x (x.truncate2 A)) ^ 2 ≤ ∫ t, t ^ (2 * 2) ∂x.marginalMeasure := by
  rw [mul_pow, Filtration2.dist_truncate_sq, ← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun t => by positivity) int (ae_of_all _ fun t => ?_)
  have hA : (0 : ℝ) ≤ A := A.2
  have h : A * max (|t| - A) 0 ≤ t ^ 2 := by
    rw [← sq_abs]
    rcases le_total (|t| - A) 0 with h | h
    · rw [max_eq_right h, mul_zero]
      positivity
    · rw [max_eq_left h]
      nlinarith [abs_nonneg t]
  have h0 : 0 ≤ A * max (|t| - A) 0 := by positivity
  dsimp only
  rw [← mul_pow, pow_mul]
  exact pow_le_pow_left₀ h0 h 2

variable {n : ℕ} {η : ℝ} {Λ : Finset ℝ} {σ : Type}

def patchWeights (η : ℝ) (Λ : Finset ℝ) (a : σ × Fin n → ℝ≥0) (q : σ × Λ × Fin n) : ℝ≥0 :=
  a (q.1, q.2.2) * (lo η q.2.1).toNNReal

theorem patch_weights_add (a b : σ × Fin n → ℝ≥0) : patchWeights η Λ (a + b) = patchWeights η Λ a + patchWeights η Λ b :=
  funext fun _ => add_mul _ _ _

theorem patch_weights_smul (t : ℝ≥0) (a : σ × Fin n → ℝ≥0) : patchWeights η Λ (t • a) = t • patchWeights η Λ a :=
  funext fun _ => mul_assoc _ _ _

theorem tail_sum_patch_weights (a : σ × Fin n → ℝ≥0) (α : σ) (l : Λ) (m : ℕ) :
    tailWeight (fun j => patchWeights η Λ a (α, l, j)) m = tailWeight (fun j => a (α, j)) m * (lo η l).toNNReal := by
  simp only [tailWeight, patchWeights, Finset.sum_mul, ite_mul, zero_mul]

theorem coe_to_nnreal_lo (hη : η < 1 / 4) (hl : ∀ x ∈ Λ, 0 < x) (l : Λ) : ((lo η l).toNNReal : ℝ) = lo η l :=
  Real.coe_toNNReal _ (lo_pos hη (hl l l.2)).le

theorem sum_patch_weights_le {l : ℝ≥0} (hη : 0 < η) (hl : ∀ x ∈ Λ, 0 < x ∧ upperWindow η x ≤ l) (a : σ × Fin n → ℝ≥0) (α : σ)
    (x : Λ) : ∑ j, patchWeights η Λ a (α, x, j) ≤ l * ∑ j, a (α, j) := by
  have : (lo η x).toNNReal ≤ l := Real.toNNReal_le_iff_le_coe.2 ((lo_le_upper hη (hl x x.2).1).trans (hl x x.2).2)
  simp only [patchWeights, ← Finset.sum_mul]
  rw [mul_comm]
  exact mul_le_mul_left this _

theorem triple_form_patch_eq_matrix [Fintype σ] [DecidableEq σ] (hη : η < 1 / 4) (hl : ∀ x ∈ Λ, 0 < x) (a b : σ × Fin n → ℝ≥0) :
    ∑ α, ∑ l : Λ, ∑ j : Fin n, ∑ j' : Fin n,
      (patchWeights η Λ a (α, l, j) * patchWeights η Λ b (α, l, j') : ℝ) * (min (j : ℕ) j' + 1) * windowLogWidth η =
    ∑ x, ∑ y, (a x : ℝ) * blockMinGram σ n (∑ x ∈ Λ, lo η x ^ 2 * windowLogWidth η) x y * b y := by
  simp only [Fintype.sum_prod_type, blockMinGram, mul_ite, ite_mul, mul_zero, zero_mul]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ (α := σ))]
  refine Finset.sum_congr rfl fun j' _ => ?_
  rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _), ← Finset.sum_coe_sort Λ, Finset.mul_sum, Finset.mul_sum,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [patchWeights, NNReal.coe_mul, coe_to_nnreal_lo hη hl]
  ring

theorem patch_weighted_sum_eq_mass (hη : η < 1 / 4) (hl : ∀ x ∈ Λ, 0 < x) (a : Unit × Fin n → ℝ≥0) :
    ∑ l : Λ, ∑ j : Fin n, (patchWeights η Λ a ((), l, j) : ℝ) * (j + 1) * windowLogWidth η =
      weightedLevelMass n (∑ x ∈ Λ, lo η x * windowLogWidth η) fun j => a ((), j) := by
  rw [Finset.sum_comm, weightedLevelMass]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_coe_sort Λ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [patchWeights, NNReal.coe_mul, coe_to_nnreal_lo hη hl]
  ring

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : PrimeCoordinates.ResidueClosureModel p}

theorem tensor_eq_comb_patch [Fintype σ] (𝒥 : PrimeCoordinates.CombinationSystem W n η Λ) (E : σ → SampleDomain →
    ZMod (p ^ n)) (a : σ × Fin n → ℝ≥0) :
    combinationFromSystem 𝒥 E a = 𝒥.comb E (patchWeights η Λ a) := rfl

theorem scheme_tensor_admissible (𝒥 : PrimeCoordinates.CombinationSystem W n η Λ) (l : ℝ≥0) (hη : 0 < η ∧
    η < 1 / 4) (hl : ∀ x ∈ Λ, 0 < x ∧ upperWindow η x ≤ l) :
    PrimePowerCombinationLaws (combinationFromSystem 𝒥) (∑ x ∈ Λ, lo η x ^ 2 * windowLogWidth η) (∑ x ∈ Λ, lo η x * windowLogWidth η) l where
  add E a b hE := by rw [tensor_eq_comb_patch, patch_weights_add, 𝒥.weightedGeneratorSum_add E _ _ hE]; rfl
  smul E t a hE := by rw [tensor_eq_comb_patch, patch_weights_smul, 𝒥.weighted_sum_smul E _ _ hE]; rfl
  gram E a b hE := (𝒥.gram E _ _ hE).trans (triple_form_patch_eq_matrix hη.2 (fun x hx => (hl x hx).1) a b)
  sub E i a hE h := 𝒥.sub E i _ hE fun q hq => by rw [h (q.1, q.2.2) hq, zero_mul]
  hEquivariant E a g hE := 𝒥.hEquivariant E _ g hE
  invariant_under_unit_shear E a α γ β χ hNonzero hβ hE h := by
    obtain ⟨β, rfl⟩ := hβ
    have := 𝒥.shear_invariance E (patchWeights η Λ a) α γ β χ 0 hNonzero hE fun x m => by
      have := mul_le_mul_left (h m) (lo η x).toNNReal
      rwa [← tail_sum_patch_weights, ← tail_sum_patch_weights] at this
    simpa [tensor_eq_comb_patch] using this
  independent_shift E Z f a hE hDataZ h := 𝒥.independent_shift E Z f _ l hE hDataZ fun x =>
    (sum_patch_weights_le hη.1 hl a () x).trans (mul_le_of_le_one_right' h)
  mod E E' a hE hRenamed := 𝒥.combination_bound E E' (patchWeights η Λ a) _ hE hRenamed (sum_patch_weights_le hη.1 hl a ())
  pairing_indep E Z a hE hDataZ := by
    rw [scaledRvFiltration, one_smul]
    exact (𝒥.mass_pair_of_indep E Z _ hE hDataZ).trans (patch_weighted_sum_eq_mass hη.2 (fun x hx => (hl x hx).1) a)
  combination_mem E a hE := 𝒥.combination_mem E _ hE
  prod E Z a b y y' hE hDataZ hy hy' := 𝒥.prod E Z _ _ y y' hE hDataZ hy hy'
  mean E a hE := 𝒥.mean E _ hE
  tail E a A hE := by
    obtain ⟨int, bound⟩ := 𝒥.moment E (patchWeights η Λ a) 2 hE
    refine (dist_truncate_sq_le_moment _ A int).trans (bound.trans_eq ?_)
    norm_num [tensor_eq_comb_patch, Nat.doubleFactorial]

end AuxiliaryTheory.GrowthScaleModels.ElementaryShear
