/- Reading edition
Computes the standard Gaussian fourth moment and bounds the negative degree of each
truncated discretized step to derive the discretization estimate with constant 2000.
-/

module

public import P.Auxiliary.A.AdjustedDegreeDefectEstimates
public import P.Auxiliary.G.GaussianTailEntropyBounds
public import P.Auxiliary.G.GeneratedSubobjectsAndReduction
public import P.Auxiliary.S.StandardGaussianMomentFormulas

@[expose] public section

open MeasureTheory
open scoped NNReal
noncomputable section
namespace ZeroEstimates.BoxEstimates
open AuxiliaryTheory AuxiliaryTheory.ArithmeticModel

theorem gaussian_fourth_moment_eq_three2 : gaussianFourthMoment = 3 := by
  unfold gaussianFourthMoment
  show ∫ z, z ^ (2 * 2) ∂ProbabilityTheory.gaussianReal 0 1 = 3
  rw [gaussian_even_moment_eq_doubleFactorial]
  norm_num [Nat.doubleFactorial]

theorem gaussian_discretization_const_le : (3 + 4 * √gaussianFourthMoment) * Real.pi ≤ 2000 := by
  rw [gaussian_fourth_moment_eq_three2]
  have hs : √(3 : ℝ) ≤ 2 := by
    have h0 := Real.sqrt_nonneg (3 : ℝ)
    have h1 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
    nlinarith
  have hp := Real.pi_le_four
  have hp0 := Real.pi_pos
  nlinarith

variable {A : ArithmeticModel} (d : DegreeTheory A)

theorem deg_top_unit : d.deg (⊤ : A.M.Sub Unit) = 0 := by
  have := d.adjustedDegree_top (LocalPointData.triv A) (ι := Unit); rwa [d.adjustedDegree_triv] at this

theorem deg_bot_unit : d.deg (⊥ : A.M.Sub Unit) = 0 := by
  have := d.adjustedDegree_bot (LocalPointData.triv A) (ι := Unit); rwa [d.adjustedDegree_triv] at this

theorem truncate_discretize_step (y : A.M.F) {δ : ℝ} (θ : ℝ) (h : 0 < δ) (a : ℝ≥0) (b : ℝ) :
    ((y.discretize δ θ h).truncate2 a).step b =
      if b ≤ -(a : ℝ) then ⊤ else if b ≤ a then y.step (θ + δ * ⌈(b - θ) / δ⌉) else ⊥ := rfl

theorem abs_shifted_ceil_sub_le {δ : ℝ} (θ b : ℝ) (h : 0 < δ) : |θ + δ * ⌈(b - θ) / δ⌉ - b| ≤ δ := by
  have ht : δ * ((b - θ) / δ) = b - θ := by field_simp
  have h1 : δ * ((b - θ) / δ) ≤ δ * ⌈(b - θ) / δ⌉ :=
    mul_le_mul_of_nonneg_left (Int.le_ceil _) h.le
  have h2 : δ * (⌈(b - θ) / δ⌉ : ℝ) ≤ δ * ((b - θ) / δ + 1) :=
    mul_le_mul_of_nonneg_left (Int.ceil_lt_add_one _).le h.le
  rw [abs_le]; constructor <;> nlinarith

open Classical in
theorem finite_basic_truncate_discretize {x : PartitionPath CoordSlot} (hx : x.IsFinitelyAdapted) {δ : ℝ} (θ : ℝ) (h : 0 < δ) (a : ℝ≥0) :
    A.isFiniteBasic (((A.F x).discretize δ θ h).truncate2 a) := by
  constructor
  · apply Set.Finite.subset (insert ⊤ (insert ⊥ ((Finset.Icc ⌈(-(a : ℝ) - θ) / δ⌉ ⌈((a : ℝ) - θ) / δ⌉).image
      fun n : ℤ => (A.F x).step (θ + δ * n))) : Finset (A.M.Sub Unit)).finite_toSet
    rintro _ ⟨b, rfl⟩
    rw [truncate_discretize_step]
    split_ifs with h1 h2
    · simp
    · simp only [Finset.coe_insert, Finset.coe_image, Set.mem_insert_iff, Set.mem_image, Finset.mem_coe,
        Finset.mem_Icc]
      right; right
      refine ⟨⌈(b - θ) / δ⌉, ⟨Int.ceil_mono ?_, Int.ceil_mono ?_⟩, rfl⟩
      · have : -(a : ℝ) - θ ≤ b - θ := by linarith
        exact div_le_div_of_nonneg_right this h.le
      · have : b - θ ≤ (a : ℝ) - θ := by linarith
        exact div_le_div_of_nonneg_right this h.le
    · simp
  · intro b
    rw [truncate_discretize_step]
    split_ifs
    · exact generated_of_mem (top_mem_basicSubs A)
    · exact generated_of_mem ⟨x, _, hx, rfl⟩
    · exact generated_of_mem (bot_mem_basicSubs A)

theorem neg_deg_discretized_step_le {x : PartitionPath CoordSlot} (hx : x.IsFinitelyAdapted) {δ : ℝ} (θ : ℝ) (h : 0 < δ) (a : ℝ≥0)
    (b : ℝ) : -d.deg ((((A.F x).discretize δ θ h).truncate2 a).step b) ≤
      (3 + 4 * √gaussianFourthMoment) * (1 + (b / (x.norm + δ)) ^ 2)⁻¹ := by
  have hK : 0 ≤ (3 + 4 * √gaussianFourthMoment) * (1 + (b / (x.norm + δ)) ^ 2)⁻¹ := by positivity
  rw [truncate_discretize_step]
  split_ifs
  · rw [deg_top_unit]; linarith
  · have hst := d.step _ ⟨x, θ + δ * ⌈(b - θ) / δ⌉, hx, rfl⟩
    rw [A.toEquivariantModel.val_step_embed hx] at hst
    have hσ : 0 ≤ x.norm := by rw [← (A.toEquivariantModel.degree_norm_embed hx).2]; exact dist_nonneg
    have := binEntropy_gaussianTail_le_profile hσ h (abs_shifted_ceil_sub_le θ b h)
    linarith
  · rw [deg_bot_unit]; linarith

theorem discretization_bound_of_step_estimate {C : ℝ} (hC : (3 + 4 * √gaussianFourthMoment) * Real.pi ≤ C) : d.DiscretizationBound C := by
  intro x δ θ h a hx
  have hfin := finite_basic_truncate_discretize (A := A) hx θ h a
  refine ⟨hfin, ?_⟩
  have hσ : 0 ≤ x.norm := by rw [← (A.toEquivariantModel.degree_norm_embed hx).2]; exact dist_nonneg
  have hs : 0 < x.norm + δ := by linarith
  have hint := d.integrable_deg_step hfin
  have hb := (integrable_inv_one_add_div_sq hs).const_mul (3 + 4 * √gaussianFourthMoment)
  have hK : 0 ≤ 3 + 4 * √gaussianFourthMoment := by positivity
  have key : d.D (((A.F x).discretize δ θ h).truncate2 a) ≤ (3 + 4 * √gaussianFourthMoment) * ((x.norm + δ) * Real.pi) := by
    rw [DegreeTheory.D, ← integral_neg, ← integral_inv_one_add_div_sq hs, ← integral_const_mul]
    exact integral_mono hint.neg hb fun b => neg_deg_discretized_step_le d hx θ h a b
  rw [(A.toEquivariantModel.degree_norm_embed hx).2]
  have : (3 + 4 * √gaussianFourthMoment) * Real.pi * (x.norm + δ) ≤ C * (x.norm + δ) :=
    mul_le_mul_of_nonneg_right hC hs.le
  nlinarith

end ZeroEstimates.BoxEstimates
