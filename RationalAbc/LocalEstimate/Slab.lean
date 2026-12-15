import RationalAbc.LocalEstimate.Gaussian

/-!
# A slab bound for a nonempty sum

The first coordinates of distinct pairs are independent. Their sum
over a nonempty set of indices has variance at least σ². Its density
is largest at zero, so a slab of width w has mass at most 2w/(5σ).
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
open RationalAbcReading.WeightedCount.Support

noncomputable section

namespace RationalAbcReading.LocalEstimate

variable {B : Type} [Fintype B]

-- Project 11 · P.M13835 · lines 14–26
private theorem law_first_coordinate (j : B → ℕ) (κ : ℝ) (β : B) :
    HasLaw (fun ω : PairSample B => (ω β).1)
      (gaussianReal 0 ((j β + 1) * κ).toNNReal) (gaussianPairs j κ) := by
  refine ⟨(measurable_pi_apply β).fst.aemeasurable, ?_⟩
  have hmp := measurePreserving_eval
    (fun β : B => (gaussianReal 0 ((j β + 1) * κ).toNNReal).prod
      (gaussianReal 0 ((j β + 1) * κ).toNNReal)) β
  have hcomp : (fun ω : PairSample B => (ω β).1) =
      Prod.fst ∘ fun ω : PairSample B => ω β := rfl
  rw [hcomp, ← Measure.map_map measurable_fst (measurable_pi_apply β)]
  unfold gaussianPairs
  rw [hmp.map_eq, Measure.map_fst_prod]
  simp

-- Project 11 · P.M13835 · lines 28–56
-- Add a fresh summand and use independence to add the variances.
private theorem law_sum_first_coordinates (j : B → ℕ) (κ : ℝ) (T : Finset B) :
    HasLaw (fun ω : PairSample B => ∑ β ∈ T, (ω β).1)
      (gaussianReal 0 (∑ β ∈ T, ((j β + 1) * κ).toNNReal)) (gaussianPairs j κ) := by
  classical
  have hprob : IsProbabilityMeasure (gaussianPairs j κ) := by unfold gaussianPairs; infer_instance
  have hind : iIndepFun (fun β (ω : PairSample B) => (ω β).1) (gaussianPairs j κ) := by
    unfold gaussianPairs
    exact iIndepFun_pi (X := fun _ (u : ℝ × ℝ) => u.1) fun _ => measurable_fst.aemeasurable
  induction T using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, gaussianReal_zero_var]
    exact hasLaw_dirac_of_ae_eq (.of_forall fun _ => rfl)
  | insert β T hβ ih =>
    have hsum : (fun ω : PairSample B => ∑ γ ∈ insert β T, (ω γ).1) =
        (fun ω : PairSample B => (ω β).1) +
          fun ω : PairSample B => ∑ γ ∈ T, (ω γ).1 := by
      funext ω
      simp [Finset.sum_insert hβ]
    have hindep : IndepFun (fun ω : PairSample B => (ω β).1)
        (fun ω : PairSample B => ∑ γ ∈ T, (ω γ).1) (gaussianPairs j κ) := by
      have h := (hind.indepFun_finsetSum_of_notMem
        (fun γ => (measurable_pi_apply γ).fst) hβ).symm
      convert h using 1
      funext ω
      simp [Finset.sum_apply]
    have hlaw := gaussianReal_add_gaussianReal_of_indepFun hindep (law_first_coordinate j κ β) ih
    rw [hsum, Finset.sum_insert hβ]
    refine ⟨by fun_prop, ?_⟩
    simpa using hlaw

-- Project 11 · P.M13835 · lines 58–70
private theorem gaussian_interval_le {v : ℝ≥0} (hv : v ≠ 0) (c w : ℝ) (hw : 0 ≤ w) :
    (gaussianReal 0 v).real (Set.Icc c (c + w)) ≤ (√(2 * Real.pi * v))⁻¹ * w := by
  rw [Measure.real, gaussianReal_apply_eq_integral _ hv,
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Icc
      fun x _ => gaussianPDFReal_nonneg _ _ x)]
  have hbound : ∀ x ∈ Set.Icc c (c + w), ‖gaussianPDFReal 0 v x‖ ≤ (√(2 * Real.pi * v))⁻¹ := by
    intro x _
    rw [Real.norm_of_nonneg (gaussianPDFReal_nonneg _ _ x), gaussianPDFReal]
    refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 ?_)
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg _)) (by positivity)
  have h := norm_setIntegral_le_of_norm_le_const (μ := volume) measure_Icc_lt_top hbound
  rw [Real.volume_real_Icc_of_le (by linarith)] at h
  simpa using (le_abs_self _).trans h

-- Project 11 · P.M13835 · lines 72–100
-- One index suffices for the variance lower bound.
theorem slab_measure_bound : SlabBound := by
  intro B _ j σ c w T hσ hw hT
  obtain ⟨β₀, hβ₀⟩ := hT
  set V : ℝ≥0 := ∑ β ∈ T, ((j β + 1) * σ ^ 2).toNNReal with hVdef
  have hVlower : σ ^ 2 ≤ (V : ℝ) := by
    have h₁ : ((j β₀ + 1) * σ ^ 2).toNNReal ≤ V :=
      Finset.single_le_sum (f := fun β => ((j β + 1) * σ ^ 2).toNNReal)
        (fun _ _ => zero_le) hβ₀
    have h₂ : σ ^ 2 ≤ (((j β₀ + 1) * σ ^ 2).toNNReal : ℝ) := by
      rw [Real.coe_toNNReal _ (by positivity)]
      nlinarith [sq_nonneg σ, (Nat.cast_nonneg (j β₀) : (0 : ℝ) ≤ j β₀)]
    exact h₂.trans (by exact_mod_cast h₁)
  have hV : V ≠ 0 := by
    intro h0
    have : σ ^ 2 ≤ 0 := by simpa [h0] using hVlower
    nlinarith [sq_pos_of_pos hσ]
  have hpush := (law_sum_first_coordinates j (σ ^ 2) T).measureReal_eq
    (p := fun x => c ≤ x ∧ x ≤ c + w) measurableSet_Icc
  rw [hpush]
  refine (gaussian_interval_le hV c w hw).trans ?_
  -- Since 2π ≥ (5/2)², the normalizing factor is at most 2/(5σ).
  have hsq : 5 / 2 * σ ≤ √(2 * Real.pi * V) := by
    refine Real.le_sqrt_of_sq_le ?_
    nlinarith [Real.pi_gt_d2, sq_nonneg σ]
  have hpos : 0 < 5 / 2 * σ := by positivity
  have hinv : (√(2 * Real.pi * V))⁻¹ ≤ 2 / 5 / σ := by
    rw [show 2 / 5 / σ = (5 / 2 * σ)⁻¹ by field_simp]
    exact inv_anti₀ hpos hsq
  calc (√(2 * Real.pi * V))⁻¹ * w ≤ 2 / 5 / σ * w := mul_le_mul_of_nonneg_right hinv hw
    _ = 2 / 5 * w / σ := by ring

end RationalAbcReading.LocalEstimate
