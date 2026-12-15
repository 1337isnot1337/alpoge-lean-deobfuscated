/- Reading edition
Rescales a positive argument into the interval [1, p) by dividing by a power of p, proves
measurability and invariance, and shows admissible weights are bounded and L²-approximable
by simple functions.
-/

module

public import P.AuxiliaryBounds.L.LogarithmicMeasureUniqueness

namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
export _root_.AuxiliaryTheory.PrimeCoordinates (liftArgumentPerm)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
open _root_.AuxiliaryTheory _root_.AuxiliaryTheory.PrimeCoordinates

variable {p : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
theorem measurable_normalized_scaling (c : ℝ) : Measurable (liftArgumentPerm p c) :=
  (measurable_const.mul measurable_id).div (measurable_from_top.comp
    (Int.measurable_floor.comp ((Real.measurable_log.comp (measurable_const_mul c)).div_const _)))
theorem normalized_scaling_mem_ico_of_mul_pos {c μ : ℝ} (h : 0 < c * μ) : liftArgumentPerm p c μ ∈ Set.Ico (1 : ℝ) p := by
  have hp : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt
  have hpos : (0 : ℝ) < (p : ℝ) ^ ⌊Real.logb p (c * μ)⌋ := zpow_pos (by linarith) _
  refine ⟨(le_div_iff₀ hpos).2 ?_, (div_lt_iff₀ hpos).2 ?_⟩ <;> rw [← Real.rpow_intCast]
  · rw [one_mul, ← Real.le_logb_iff_rpow_le hp h]; exact Int.floor_le _
  · rw [mul_comm (p : ℝ), ← Real.rpow_add_one (by positivity), ← Real.logb_lt_iff_lt_rpow hp h]
    exact Int.lt_floor_add_one _
theorem normalized_scaling_pow_eq_self (n : ℕ) {μ : ℝ} (h : μ ∈ Set.Ico (1 : ℝ) p) : liftArgumentPerm p ((p : ℝ) ^ n) μ = μ := by
  have hp : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt
  have hμ : 0 < μ := one_pos.trans_le h.1
  have h1 : Real.logb p μ < 1 := by rw [Real.logb_lt_iff_lt_rpow hp hμ, Real.rpow_one]; exact h.2
  have hfl : ⌊Real.logb p ((p : ℝ) ^ n * μ)⌋ = n := by
    rw [Real.logb_mul (by positivity) hμ.ne', Real.logb_pow, Real.logb_self_eq_one hp, mul_one,
      Int.floor_eq_iff]; push_cast; constructor <;> linarith [Real.logb_nonneg hp h.1]
  rw [liftArgumentPerm, hfl, zpow_natCast, mul_div_cancel_left₀ _ (by positivity)]
theorem isAdmissibleWeight.liftArgumentPerm {γ : ℝ → ℝ≥0} (h : isAdmissibleWeight p γ) {c : ℝ} (hc : 0 < c) :
    isAdmissibleWeight p (γ ∘ liftArgumentPerm p c) := by
  obtain ⟨b, hb⟩ := h.2
  exact ⟨h.1.comp (measurable_normalized_scaling c), b, by
    rintro _ ⟨μ, hμ, rfl⟩; exact hb ⟨_, normalized_scaling_mem_ico_of_mul_pos (mul_pos hc (one_pos.trans_le hμ.1)), rfl⟩⟩
omit [Fact p.Prime] in
theorem isAdmissibleWeight.exists_bound_on_ico {γ : ℝ → ℝ≥0} (h : isAdmissibleWeight p γ) :
    ∃ ϱ : ℝ≥0, ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ ≤ ϱ :=
  h.2.imp fun _ hb μ hμ => hb ⟨μ, hμ, rfl⟩
omit [Fact p.Prime] in
theorem isAdmissibleWeight.profile_mem_lp_two {γ : ℝ → ℝ≥0} (h : isAdmissibleWeight p γ) {m : Measure ℝ} [IsFiniteMeasure m]
    (hm : m (Set.Ico 1 (p : ℝ))ᶜ = 0) : MemLp (fun μ => (γ μ : ℝ)) 2 m := by
  obtain ⟨ϱ, hBound⟩ := h.exists_bound_on_ico
  exact MemLp.of_bound h.1.coe_nnreal_real.aestronglyMeasurable ϱ
    ((ae_iff.2 hm : ∀ᵐ μ ∂m, μ ∈ Set.Ico 1 (p : ℝ)).mono
      fun μ hμ => by simpa using hBound μ hμ)
omit [Fact p.Prime] in
theorem admissible_weight_simple_func (f : SimpleFunc ℝ ℝ≥0) : isAdmissibleWeight p f :=
  ⟨f.measurable, (f.finite_range.subset (Set.image_subset_range _ _)).bddAbove⟩
omit [Fact p.Prime] in
theorem isAdmissibleWeight.exists_simple_func_integral_sq_sub_tendsto {γ : ℝ → ℝ≥0} (h : isAdmissibleWeight p γ) {m : Measure ℝ} [IsFiniteMeasure m]
    (hm : m (Set.Ico 1 (p : ℝ))ᶜ = 0) : ∃ f : ℕ → SimpleFunc ℝ ℝ≥0,
      Tendsto (fun n => ∫ μ, (f n μ - γ μ : ℝ) ^ 2 ∂m) atTop (𝓝 0) := by
  let f := SimpleFunc.approxOn γ h.1 Set.univ 0 (Set.mem_univ _)
  refine ⟨f, (by simp : ∫ μ, ((γ μ : ℝ) - γ μ) ^ 2 ∂m = 0) ▸
    tendsto_integral_of_dominated_convergence
    (fun μ => (γ μ : ℝ) ^ 2) (fun n => (((f n).measurable.coe_nnreal_real.sub
    h.1.coe_nnreal_real).pow_const 2).aestronglyMeasurable) (h.profile_mem_lp_two hm).integrable_sq
    (fun n => ?_)
    (Eventually.of_forall fun μ => ((NNReal.continuous_coe.tendsto _).comp
      (SimpleFunc.tendsto_approxOn h.1 (Set.mem_univ (0 : ℝ≥0)) (x := μ) (by simp))
        |>.sub_const _).pow 2)⟩
  refine Eventually.of_forall fun μ => ?_
  have h' := SimpleFunc.edist_approxOn_le h.1 (Set.mem_univ (0 : ℝ≥0)) μ n
  simp only [edist_dist, ENNReal.ofReal_le_ofReal_iff dist_nonneg, NNReal.dist_eq] at h'
  rw [Real.norm_eq_abs, abs_pow, ← sq_abs (γ μ : ℝ)]
  exact pow_le_pow_left₀ (abs_nonneg _) (by simpa using h') 2

end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
