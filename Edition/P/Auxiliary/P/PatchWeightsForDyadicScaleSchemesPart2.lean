/- Reading edition
Defines patch weights scaling coordinate weights by the lower scale endpoint, proves
additivity, homogeneity, tail and sum bounds, and expresses the scheme tensor as a patched
combination satisfying the admissibility laws.
-/

module

public import P.Auxiliary.P.PrimePowerFiltrationCombinationLawsPart3

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm.ElementaryShear
open MetricCone PrimeCoordinates

section Windows
variable {η x : ℝ}

theorem lo_pos (hη : η < 1 / 4) (hx : 0 < x) : 0 < lo η x := by unfold lo; nlinarith

theorem lo_le_upper (hη : 0 < η) (hx : 0 < x) : lo η x ≤ upperWindow η x := by unfold lo upperWindow; nlinarith

theorem log_nonneg2 (hη : 0 < η) (eta_le_one_div_fifty : η < 1 / 4) : 0 ≤ dyadicScale η := by unfold dyadicScale; exact Real.log_nonneg ((le_div_iff₀ (by linarith)).2 (by linarith))

theorem exp_variance_le (hη : 0 < η) (eta_le_one_div_fifty : η < 1 / 4) : Real.exp (dyadicScale η) ≤ 1 + η := by
  unfold dyadicScale; rw [Real.exp_log (div_pos (by linarith) (by linarith)), div_le_iff₀ (by linarith)]; nlinarith

theorem variance_le_one (hη : 0 < η) (eta_le_one_div_fifty : η < 1 / 4) : dyadicScale η ≤ 1 := by linarith [Real.add_one_le_exp (dyadicScale η), exp_variance_le hη eta_le_one_div_fifty]

theorem upper_sub_lo_le (hη : 0 < η) (eta_le_one_div_fifty : η < 1 / 4) (hx : 0 < x) :
    upperWindow η x - lo η x ≤ (1 + η) * lo η x * dyadicScale η := by
  have hlo := lo_pos eta_le_one_div_fifty hx
  have hw := log_nonneg2 hη eta_le_one_div_fifty
  have hr : upperWindow η x = lo η x * Real.exp (dyadicScale η) := by
    unfold lo upperWindow dyadicScale
    rw [Real.exp_log (div_pos (by linarith) (by linarith))]; field_simp
    exact (div_self (show (0 : ℝ) < 4 - η by linarith).ne').symm
  have he := Real.exp_pos (dyadicScale η)
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-dyadicScale η)) he.le
  rw [Real.exp_neg, mul_inv_cancel₀ he.ne'] at h
  have key : Real.exp (dyadicScale η) - 1 ≤ Real.exp (dyadicScale η) * dyadicScale η := by nlinarith
  rw [hr]; nlinarith [mul_le_mul_of_nonneg_left key hlo.le,
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (exp_variance_le hη eta_le_one_div_fifty) hw) hlo.le]
end Windows

theorem dist_truncate_sq_le_moment {L : Type*} [CompleteValuedLattice L] (x : Filtration2 L) (A : ℝ≥0)
    (int : Integrable (fun t : ℝ => t ^ (2 * 2)) x.extendedGroupLaw) :
    (A * dist x (x.truncate2 A)) ^ 2 ≤ ∫ t, t ^ (2 * 2) ∂x.extendedGroupLaw := by
  rw [mul_pow, Filtration2.dist_truncate_sq, ← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun t => by positivity) int (ae_of_all _ fun t => ?_)
  show (A : ℝ) ^ 2 * max (|t| - A) 0 ^ 2 ≤ t ^ (2 * 2)
  have key : (A : ℝ) * max (|t| - A) 0 ≤ |t| ^ 2 := by
    rcases le_total (|t| - (A : ℝ)) 0 with h | h
    · rw [max_eq_right h, mul_zero]; positivity
    · rw [max_eq_left h]; nlinarith [abs_nonneg t]
  have := pow_le_pow_left₀ (mul_nonneg A.2 (le_max_right _ _)) key 2
  rw [show t ^ (2 * 2) = (|t| ^ 2) ^ 2 by rw [sq_abs]; ring, ← mul_pow]; exact this

variable {n : ℕ} {η : ℝ} {Λ : Finset ℝ} {σ : Type}

def patchState (η : ℝ) (Λ : Finset ℝ) (a : σ × Fin n → ℝ≥0) (q : σ × Λ × Fin n) : ℝ≥0 :=
  a (q.1, q.2.2) * (lo η q.2.1).toNNReal

theorem patch_weights_add (a b : σ × Fin n → ℝ≥0) : patchState η Λ (a + b) = patchState η Λ a + patchState η Λ b := by
  funext q; simp only [patchState, Pi.add_apply, add_mul]

theorem patch_weights_smul (t : ℝ≥0) (a : σ × Fin n → ℝ≥0) : patchState η Λ (t • a) = t • patchState η Λ a := by
  funext q; simp only [patchState, Pi.smul_apply, smul_eq_mul, mul_assoc]

theorem tail_sum_patch_weights (a : σ × Fin n → ℝ≥0) (α : σ) (l : Λ) (m : ℕ) :
    level2 (fun j => patchState η Λ a (α, l, j)) m = level2 (fun j => a (α, j)) m * (lo η l).toNNReal := by
  unfold level2 patchState; rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp

theorem coe_to_nnreal_lo (hη : η < 1 / 4) (hl : ∀ x ∈ Λ, 0 < x) (l : Λ) : ((lo η l).toNNReal : ℝ) = lo η l := by
  rw [Real.coe_toNNReal]; exact (lo_pos hη (hl _ l.2)).le

theorem sum_patch_weights_le {l : ℝ≥0} (hη : 0 < η) (hl : ∀ x ∈ Λ, 0 < x ∧ upperWindow η x ≤ l) (a : σ × Fin n → ℝ≥0) (α : σ)
    (x : Λ) : ∑ j, patchState η Λ a (α, x, j) ≤ l * ∑ j, a (α, j) := by
  have hlo : (lo η x).toNNReal ≤ l :=
    Real.toNNReal_le_iff_le_coe.2 ((lo_le_upper hη (hl x x.2).1).trans (hl x x.2).2)
  simp only [patchState, ← Finset.sum_mul, mul_comm l]
  exact mul_le_mul_of_nonneg_left hlo (by positivity)

theorem triple_form_patch_eq_matrix [Fintype σ] [DecidableEq σ] (hη : η < 1 / 4) (hl : ∀ x ∈ Λ, 0 < x) (a b : σ × Fin n → ℝ≥0) :
    ∑ α, ∑ l : Λ, ∑ j : Fin n, ∑ j' : Fin n,
      (patchState η Λ a (α, l, j) * patchState η Λ b (α, l, j') : ℝ) * (min (j : ℕ) j' + 1) * dyadicScale η =
    ∑ x, ∑ y, (a x : ℝ) * blockMinGram σ n (∑ x ∈ Λ, lo η x ^ 2 * dyadicScale η) x y * b y := by
  conv_rhs =>
    simp only [Fintype.sum_prod_type, blockMinGram, mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_irrel,
      Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [← Finset.sum_coe_sort Λ]
    simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j' _ => Finset.sum_congr rfl fun l _ => ?_
  simp only [patchState, NNReal.coe_mul, coe_to_nnreal_lo hη hl]; push_cast; ring

theorem patch_weighted_sum_eq_mass (hη : η < 1 / 4) (hl : ∀ x ∈ Λ, 0 < x) (a : Unit × Fin n → ℝ≥0) :
    ∑ l : Λ, ∑ j : Fin n, (patchState η Λ a ((), l, j) : ℝ) * (j + 1) * dyadicScale η =
      mass2 n (∑ x ∈ Λ, lo η x * dyadicScale η) fun j => a ((), j) := by
  unfold mass2; rw [← Finset.sum_coe_sort Λ]; simp only [Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
  simp only [patchState, NNReal.coe_mul, coe_to_nnreal_lo hη hl]; ring

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : PrimeCoordinates.ResidueClosureModel p}

theorem tensor_eq_comb_patch [Fintype σ] (𝒥 : PrimeCoordinates.CombinationSystem W n η Λ) (E : σ → SampleDomain → ZMod (p ^ n)) (a : σ × Fin n → ℝ≥0) :
    schemeTensor 𝒥 E a = 𝒥.comb E (patchState η Λ a) := rfl

theorem scheme_tensor_admissible (𝒥 : PrimeCoordinates.CombinationSystem W n η Λ) (l : ℝ≥0) (hη : 0 < η ∧ η < 1 / 4) (hl : ∀ x ∈ Λ, 0 < x ∧ upperWindow η x ≤ l) :
    PrimePowerCombinationLaws (schemeTensor 𝒥) (∑ x ∈ Λ, lo η x ^ 2 * dyadicScale η) (∑ x ∈ Λ, lo η x * dyadicScale η) l where
  add E a b hE := by simp only [tensor_eq_comb_patch, patch_weights_add]; exact 𝒥.weightedGeneratorSum_add E _ _ hE
  smul E t a hE := by simp only [tensor_eq_comb_patch, patch_weights_smul]; exact 𝒥.weighted_sum_smul E t _ hE
  gram E a b hE := (𝒥.gram E (patchState η Λ a) (patchState η Λ b) hE).trans
    (triple_form_patch_eq_matrix hη.2 (fun x hx => (hl x hx).1) a b)
  sub E i a hE h := by
    rw [tensor_eq_comb_patch, tensor_eq_comb_patch]
    exact 𝒥.sub E i (patchState η Λ a) hE fun q hq => by simp [patchState, h (q.1, q.2.2) hq]
  hEquivariant E a g hE := 𝒥.hEquivariant E (patchState η Λ a) g hE
  shearMatrix E a α γ β χ hNonzero hβ hE h := by
    rcases hβ with ⟨u, rfl⟩
    have key : ∀ (x : Λ) (m : ℕ),
        level2 (fun j => patchState η Λ a (α, x, j)) m ≤ level2 (fun j => patchState η Λ a (γ, x, j)) m := fun x m => by
      rw [tail_sum_patch_weights, tail_sum_patch_weights]; exact mul_le_mul_of_nonneg_right (h m) (by positivity)
    simpa [tensor_eq_comb_patch] using 𝒥.shearMatrix E (patchState η Λ a) α γ u χ 0 hNonzero hE key
  independent_shift E Z f a hE hDataZ h := by
    refine 𝒥.independent_shift E Z f (patchState η Λ a) l hE hDataZ fun x => ?_
    exact (sum_patch_weights_le hη.1 hl a () x).trans (by simpa using mul_le_mul_of_nonneg_left h (by positivity))
  mod E E' a hE hRenamed := 𝒥.pointChange E E' (patchState η Λ a) (l * ∑ j, a ((), j)) hE hRenamed (sum_patch_weights_le hη.1 hl a ())
  independentZeta E Z a hE hDataZ := by
    simp only [component2, one_smul]
    exact (𝒥.independent_combination E Z (patchState η Λ a) hE hDataZ).trans (patch_weighted_sum_eq_mass hη.2 (fun x hx => (hl x hx).1) a)
  combination_mem E a hE := 𝒥.combination_mem E (patchState η Λ a) hE
  prod E Z a b y y' hE hDataZ hy hy' := 𝒥.prod E Z (patchState η Λ a) (patchState η Λ b) y y' hE hDataZ hy hy'
  mean E a hE := 𝒥.mean E (patchState η Λ a) hE
  tail E a A hE := by
    obtain ⟨hint, hle⟩ := 𝒥.moment E (patchState η Λ a) 2 hE
    refine (dist_truncate_sq_le_moment _ A hint).trans (hle.trans (le_of_eq ?_))
    norm_num [tensor_eq_comb_patch, Nat.doubleFactorial]

end AuxiliaryTheory.EffectiveMixedShimuraModelForm.ElementaryShear
