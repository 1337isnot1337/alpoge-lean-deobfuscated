/- Reading edition
Pushes profiles forward along a classification map into the projective line over ZMod p
and bounds the expected squared cone defect under random independent classes, both
pointwise and integrated over the window.
-/

module
public import P.ZeroEstimates.E.ExpectedReductionDefectByResampling
public import P.AuxiliaryBounds.P.ProjectiveFiltrationWeightProfiles
public import P.ZeroEstimates.L.LogMeasureTotalMass

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates.WeightSum
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels Classical

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]

def pushProfile (A : ι → ℕ → ℝ → ℝ≥0) (x : ι → OnePoint (ZMod p)) (v : OnePoint (ZMod p)) : ℕ → ℝ → ℝ≥0 :=
  fun m μ => ∑ i, if x i = v then A i m μ else 0

private theorem limitDensity_congr {N : Finset (OnePoint (ZMod p))} {ω ω' : OnePoint (ZMod p) → ℝ≥0}
    (h : ∀ v ∈ N, ω v = ω' v) : limitDensity N ω = limitDensity N ω' := by
  have hl := limitDensity_lipschitz N ω ω'
  have h0 : ∑ v ∈ N, |(ω v : ℝ) - ω' v| = 0 := Finset.sum_eq_zero fun v hWitness => by simp [h v hWitness]
  rw [h0] at hl
  exact NNReal.coe_injective (sub_eq_zero.mp (abs_nonpos_iff.mp hl))

private theorem continuous_limitDensity (N : Finset (OnePoint (ZMod p))) :
    Continuous fun ω : OnePoint (ZMod p) → ℝ≥0 => limitDensity N ω := by
  refine (LipschitzWith.of_dist_le_mul (K := (N.card : ℝ≥0)) fun ω ω' => ?_).continuous
  rw [NNReal.dist_eq]
  calc |(limitDensity N ω : ℝ) - limitDensity N ω'| ≤ ∑ v ∈ N, |(ω v : ℝ) - ω' v| := limitDensity_lipschitz N ω ω'
    _ ≤ ∑ v ∈ N, dist ω ω' := Finset.sum_le_sum fun v _ => by
        rw [← NNReal.dist_eq]; exact dist_le_pi_dist ω ω' v
    _ = (N.card : ℝ≥0) * dist ω ω' := by simp

private theorem measurable_upperCone (N : Finset (OnePoint (ZMod p))) (g : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0)
    (m : ℕ) (hg : ∀ v, Measurable (g v m)) : Measurable fun μ => ZeroEstimates.Cone.scaledNormalizedWeight N g m μ := by
  unfold ZeroEstimates.Cone.scaledNormalizedWeight
  exact measurable_real_toNNReal.mul ((continuous_limitDensity N).measurable.comp
    (measurable_pi_iff.mpr fun v => (hg v).div measurable_real_toNNReal))

private theorem measurable_excess (N : Finset (OnePoint (ZMod p))) (g : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0)
    (m : ℕ) (hg : ∀ v, Measurable (g v m)) : Measurable fun μ => ZeroEstimates.Cone.positiveWeightExcess N g m μ := by
  unfold ZeroEstimates.Cone.positiveWeightExcess
  refine measurable_real_toNNReal.comp ((Finset.measurable_sum _ fun v _ => ?_).sub
    (measurable_const.mul measurable_id))
  exact (measurable_const.mul ((hg v).coe_nnreal_real.min measurable_id)).sub (hg v).coe_nnreal_real

private theorem push_div_const (d : ι → ℝ≥0) (c : ℝ≥0) (x : ι → OnePoint (ZMod p)) :
    push (fun i => d i / c) x = fun v => (∑ i, if x i = v then d i else 0) / c := by
  funext v
  simp only [push, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp

private theorem upper_sq_sub_excess_sq_eq (d : ι → ℝ≥0) {μ : ℝ} (hμ : 0 < μ) (x : ι → OnePoint (ZMod p)) :
    (ZeroEstimates.Cone.scaledNormalizedWeight (imageSupport x) (fun v _ _ => ∑ i, if x i = v then d i else 0) 0 μ : ℝ) ^ 2 -
        (ZeroEstimates.Cone.positiveWeightExcess (imageSupport x) (fun v _ _ => ∑ i, if x i = v then d i else 0) 0 μ : ℝ) ^ 2 =
      μ ^ 2 * reductionDefect (fun i => d i / μ.toNNReal) x := by
  have hCoeMuToNNReal : ((μ.toNNReal : ℝ≥0) : ℝ) = μ := Real.coe_toNNReal _ hμ.le
  have h1 : (ZeroEstimates.Cone.scaledNormalizedWeight (imageSupport x) (fun v _ _ => ∑ i, if x i = v then d i else 0) 0 μ : ℝ) =
      μ * limitDensity (imageSupport x) (push (fun i => d i / μ.toNNReal) x) := by
    simp only [ZeroEstimates.Cone.scaledNormalizedWeight, push_div_const, NNReal.coe_mul, hCoeMuToNNReal]
  have h2 : (ZeroEstimates.Cone.positiveWeightExcess (imageSupport x) (fun v _ _ => ∑ i, if x i = v then d i else 0) 0 μ : ℝ) =
      μ * max (identityScore (imageSupport x) (push (fun i => d i / μ.toNNReal) x)) 0 := by
    simp only [ZeroEstimates.Cone.positiveWeightExcess, identityScore, push_div_const, NNReal.coe_div, hCoeMuToNNReal, Real.coe_toNNReal']
    rw [mul_max_of_nonneg _ _ hμ.le, mul_zero, mul_sub, Finset.mul_sum]
    congr 2
    · refine Finset.sum_congr rfl fun v _ => ?_
      rw [mul_sub, ← mul_assoc, mul_comm μ 2, mul_assoc, mul_comm μ (min _ _), min_mul_of_nonneg _ _ hμ.le,
        div_mul_cancel₀ _ hμ.ne', one_mul, mul_div_cancel₀ _ hμ.ne']
    · ring
  rw [h1, h2, reductionDefect]
  ring

private theorem sum_push_eq_sum (w : ι → ℝ≥0) (x : ι → OnePoint (ZMod p)) :
    ∑ v ∈ imageSupport x, push w x v = ∑ i, w i := by
  simp only [push]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_ite_eq]
  simp [imageSupport]

private theorem reductionDefect_le_sq_sum (w : ι → ℝ≥0) (x : ι → OnePoint (ZMod p)) : reductionDefect w x ≤ (∑ i, (w i : ℝ)) ^ 2 := by
  have hD : (limitDensity (imageSupport x) (push w x) : ℝ) ≤ ∑ i, (w i : ℝ) := by
    have h := limitDensity_le_sum (imageSupport x) (push w x)
    rw [sum_push_eq_sum] at h
    exact_mod_cast h
  have h0 : (0 : ℝ) ≤ limitDensity (imageSupport x) (push w x) := NNReal.coe_nonneg _
  unfold reductionDefect
  nlinarith [sq_nonneg (max (identityScore (imageSupport x) (push w x)) 0)]

variable {T : ι → Type} [∀ i, Fintype (T i)] (cls : ∀ i, T i → OnePoint (ZMod p)) (π : ∀ i, T i → ℝ≥0)

theorem expected_defect_le (hπ : ∀ i, ∑ t, π i t = 1) {ρ : ℝ}
    (hRhoNonneg5 : 0 ≤ ρ)
    (hρ : ∀ i v, ∑ t, (if cls i t = v then (π i t : ℝ) else 0) ≤ ρ) (d : ι → ℝ≥0) {μ t l : ℝ} (hμ : 1 ≤ μ)
    (hμp : μ < p) (hd : ∀ i, (d i : ℝ) ≤ t) (hl : ∑ i, (d i : ℝ) ≤ l) (hLLeTwoP : l ≤ 2 * p) :
    ∑ τ : ∀ j, T j, (∏ j, (π j (τ j) : ℝ)) *
        (if Function.Injective (fun j => cls j (τ j)) then
          ((ZeroEstimates.Cone.scaledNormalizedWeight (imageSupport fun j => cls j (τ j))
              (fun v _ _ => ∑ i, if cls i (τ i) = v then d i else 0) 0 μ : ℝ) ^ 2 -
            (ZeroEstimates.Cone.positiveWeightExcess (imageSupport fun j => cls j (τ j))
              (fun v _ _ => ∑ i, if cls i (τ i) = v then d i else 0) 0 μ : ℝ) ^ 2) else 0) ≤
      t ^ 2 + (Fintype.card ι : ℝ) ^ 2 + ρ * ((Fintype.card ι : ℝ) ^ 2 + 2) * l ^ 2 := by
  have hμ0 : 0 < μ := by linarith
  have hCoeMuToNNReal : ((μ.toNNReal : ℝ≥0) : ℝ) = μ := Real.coe_toNNReal _ hμ0.le
  set w : ι → ℝ≥0 := fun i => d i / μ.toNNReal with hw
  have hwc : ∀ i, (w i : ℝ) = d i / μ := fun i => by simp [hw, hCoeMuToNNReal]
  have hsum : ∑ i, (w i : ℝ) = (∑ i, (d i : ℝ)) / μ := by simp only [hwc, Finset.sum_div]
  have hS0 : 0 ≤ ∑ i, (d i : ℝ) := Finset.sum_nonneg fun i _ => (d i).2
  have ha : ∀ i, (w i : ℝ) ≤ t / μ := fun i => by rw [hwc]; exact div_le_div_of_nonneg_right (hd i) hμ0.le
  have hSumWeightsLeTwoP : ∑ i, (w i : ℝ) ≤ 2 * p := by
    rw [hsum]; exact (div_le_self hS0 hμ).trans (hl.trans hLLeTwoP)
  have hClassBound := expected_reductionDefect_le w cls π hπ hρ ha hSumWeightsLeTwoP
  have hk : (0 : ℝ) ≤ ((Fintype.card ι : ℝ) ^ 2 + 2) := by positivity
  calc _ ≤ ∑ τ : ∀ j, T j, (∏ j, (π j (τ j) : ℝ)) * (μ ^ 2 * reductionDefect w fun j => cls j (τ j)) := by
        refine Finset.sum_le_sum fun τ _ => mul_le_mul_of_nonneg_left ?_
          (Finset.prod_nonneg fun j _ => (π j (τ j)).2)
        rw [upper_sq_sub_excess_sq_eq d hμ0]
        split_ifs
        · exact le_rfl
        · exact mul_nonneg (sq_nonneg _) (reductionDefect_nonneg w _)
    _ = μ ^ 2 * ∑ τ : ∀ j, T j, (∏ j, (π j (τ j) : ℝ)) * reductionDefect w fun j => cls j (τ j) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun τ _ => by ring
    _ ≤ μ ^ 2 * ((t / μ) ^ 2 + ((Fintype.card ι : ℝ) / p) ^ 2 +
          ρ * ((Fintype.card ι : ℝ) ^ 2 + 2) * (∑ i, (w i : ℝ)) ^ 2) :=
        mul_le_mul_of_nonneg_left hClassBound (sq_nonneg _)
    _ = t ^ 2 + (μ / p) ^ 2 * (Fintype.card ι : ℝ) ^ 2 +
          ρ * ((Fintype.card ι : ℝ) ^ 2 + 2) * (∑ i, (d i : ℝ)) ^ 2 := by
        rw [hsum]; field_simp
    _ ≤ t ^ 2 + 1 * (Fintype.card ι : ℝ) ^ 2 + ρ * ((Fintype.card ι : ℝ) ^ 2 + 2) * l ^ 2 := by
        have hp0 : (0 : ℝ) < p := by linarith
        have h1 : (μ / p) ^ 2 ≤ 1 := by
          rw [div_pow, div_le_one (by positivity)]
          exact pow_le_pow_left₀ hμ0.le hμp.le 2
        have h2 : (∑ i, (d i : ℝ)) ^ 2 ≤ l ^ 2 := pow_le_pow_left₀ hS0 hl 2
        gcongr
    _ = _ := by ring

theorem expected_integrated_defect_le (hπ : ∀ i, ∑ t, π i t = 1) {ρ : ℝ}
    (hRhoNonneg5 : 0 ≤ ρ)
    (hρ : ∀ i v, ∑ t, (if cls i t = v then (π i t : ℝ) else 0) ≤ ρ) (n : ℕ) (A C : ι → ℕ → ℝ → ℝ≥0)
    (hA : ∀ i m, Measurable (A i m)) (hC : ∀ i m, Measurable (C i m)) (hWindowBounds : ∀ μ ∈ admissibleInterval p, 1 ≤ μ ∧ μ < p)
    {t l : ℝ} (hd : ∀ i m, ∀ μ ∈ admissibleInterval p, ((A i m μ - C i m μ : ℝ≥0) : ℝ) ≤ t)
    (hl : ∀ m, ∀ μ ∈ admissibleInterval p, ∑ i, ((A i m μ - C i m μ : ℝ≥0) : ℝ) ≤ l) (hLLeTwoP : l ≤ 2 * p) :
    ∑ τ : ∀ j, T j, (∏ j, (π j (τ j) : ℝ)) *
        (if Function.Injective (fun j => cls j (τ j)) then
          ZeroEstimates.Cone.integratedSquareDifference p n (imageSupport fun j => cls j (τ j)) (pushProfile A fun j => cls j (τ j))
            (pushProfile C fun j => cls j (τ j)) else 0) ≤
      (1 / 2) * n * Real.log p * (t ^ 2 + (Fintype.card ι : ℝ) ^ 2 + ρ * ((Fintype.card ι : ℝ) ^ 2 + 2) * l ^ 2) := by
  have hWindowMeasurable : MeasurableSet (admissibleInterval p) := (show MeasurableSet (admissibleInterval p) from measurableSet_Ioo)
  have hfin : IsFiniteMeasure (logMeasure p) := isFiniteMeasure_logMeasure
  set K := t ^ 2 + (Fintype.card ι : ℝ) ^ 2 + ρ * ((Fintype.card ι : ℝ) ^ 2 + 2) * l ^ 2 with hK
  set F : ℕ → (ι → OnePoint (ZMod p)) → ℝ → ℝ := fun m x μ =>
    (ZeroEstimates.Cone.scaledNormalizedWeight (imageSupport x) (pushProfile A x - pushProfile C x) m μ : ℝ) ^ 2 -
      (ZeroEstimates.Cone.positiveWeightExcess (imageSupport x) (pushProfile A x - pushProfile C x) m μ : ℝ) ^ 2 with hFEq5
  have hConeEq : ∀ x, ZeroEstimates.Cone.integratedSquareDifference p n (imageSupport x) (pushProfile A x) (pushProfile C x) =
      (1 / 2) * ∑ m ∈ Finset.range n, ∫ μ in admissibleInterval p, F m x μ ∂logMeasure p := fun x => rfl
  have hsub : ∀ x : ι → OnePoint (ZMod p), Function.Injective x → ∀ m μ, ∀ v ∈ imageSupport x,
      (pushProfile A x - pushProfile C x) v m μ = ∑ i, if x i = v then (A i m μ - C i m μ) else 0 := by
    intro x hx m μ v hWitness
    obtain ⟨i0, -, rfl⟩ := Finset.mem_image.mp hWitness
    have hSumEqAtIndex : ∀ f : ι → ℝ≥0, (∑ i, if x i = x i0 then f i else 0) = f i0 := fun f => by
      rw [Finset.sum_eq_single i0 (fun b _ hb => by simp [hx.ne hb]) (fun h => absurd (Finset.mem_univ _) h)]
      simp
    simp only [Pi.sub_apply, pushProfile]
    rw [hSumEqAtIndex (fun i => A i m μ), hSumEqAtIndex (fun i => C i m μ), hSumEqAtIndex (fun i => A i m μ - C i m μ)]
  have hgs : ∀ x : ι → OnePoint (ZMod p), Function.Injective x → ∀ m μ,
      ZeroEstimates.Cone.scaledNormalizedWeight (imageSupport x) (pushProfile A x - pushProfile C x) m μ =
        ZeroEstimates.Cone.scaledNormalizedWeight (imageSupport x) (fun v _ _ => ∑ i, if x i = v then (A i m μ - C i m μ) else 0) 0 μ := by
    intro x hx m μ
    unfold ZeroEstimates.Cone.scaledNormalizedWeight
    congr 1
    exact limitDensity_congr fun v hWitness => by simp only [hsub x hx m μ v hWitness]
  have hgi : ∀ x : ι → OnePoint (ZMod p), Function.Injective x → ∀ m μ,
      ZeroEstimates.Cone.positiveWeightExcess (imageSupport x) (pushProfile A x - pushProfile C x) m μ =
        ZeroEstimates.Cone.positiveWeightExcess (imageSupport x) (fun v _ _ => ∑ i, if x i = v then (A i m μ - C i m μ) else 0) 0 μ := by
    intro x hx m μ
    unfold ZeroEstimates.Cone.positiveWeightExcess
    congr 2
    exact Finset.sum_congr rfl fun v hWitness => by rw [hsub x hx m μ v hWitness]
  have hDiffMeasurable : ∀ (x : ι → OnePoint (ZMod p)) (m : ℕ) (v : OnePoint (ZMod p)), Measurable ((pushProfile A x - pushProfile C x) v m) := by
    intro x m v
    have hP : ∀ B : ι → ℕ → ℝ → ℝ≥0, (∀ i m, Measurable (B i m)) → Measurable (pushProfile B x v m) := by
      intro B hB
      unfold pushProfile
      exact Finset.measurable_sum _ fun i _ => by by_cases h : x i = v <;> simp [h, hB i m]
    exact (hP A hA).sub (hP C hC)
  have hFIntegrable : ∀ (m : ℕ) (x : ι → OnePoint (ZMod p)), Function.Injective x → Integrable (F m x) ((logMeasure p).restrict (admissibleInterval p)) := by
    intro m x hx
    refine (integrable_const (l ^ 2)).mono' ?_ ?_
    · exact (((measurable_upperCone _ _ m (hDiffMeasurable x m)).coe_nnreal_real.pow_const 2).sub
        ((measurable_excess _ _ m (hDiffMeasurable x m)).coe_nnreal_real.pow_const 2)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem hWindowMeasurable] with μ hμ
      have hμ0 : 0 < μ := by linarith [(hWindowBounds μ hμ).1]
      have hCoeMuToNNReal : ((μ.toNNReal : ℝ≥0) : ℝ) = μ := Real.coe_toNNReal _ hμ0.le
      simp only [hFEq5]
      rw [hgs x hx m μ, hgi x hx m μ, upper_sq_sub_excess_sq_eq (fun i => A i m μ - C i m μ) hμ0 x, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (sq_nonneg _) (reductionDefect_nonneg _ _))]
      calc
        _ ≤ μ ^ 2 * (∑ i, (((A i m μ - C i m μ) / μ.toNNReal : ℝ≥0) : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_left (reductionDefect_le_sq_sum _ x) (sq_nonneg _)
        _ = (∑ i, ((A i m μ - C i m μ : ℝ≥0) : ℝ)) ^ 2 := by
          simp only [NNReal.coe_div, hCoeMuToNNReal, ← Finset.sum_div]
          field_simp
        _ ≤ l ^ 2 := pow_le_pow_left₀ (Finset.sum_nonneg fun i _ => NNReal.coe_nonneg _) (hl m μ hμ) 2
  have hInt : ∀ m (τ : ∀ j, T j), Integrable (fun μ => (∏ j, (π j (τ j) : ℝ)) *
      (if Function.Injective (fun j => cls j (τ j)) then F m (fun j => cls j (τ j)) μ else 0))
      ((logMeasure p).restrict (admissibleInterval p)) := by
    intro m τ
    by_cases hinj : Function.Injective (fun j => cls j (τ j))
    · simp only [hinj, if_true]
      exact (hFIntegrable m _ hinj).const_mul _
    · simp only [hinj, if_false, mul_zero]
      exact integrable_zero _ _ _
  have hWeightedSum : ∑ τ : ∀ j, T j, (∏ j, (π j (τ j) : ℝ)) *
        (if Function.Injective (fun j => cls j (τ j)) then
          ZeroEstimates.Cone.integratedSquareDifference p n (imageSupport fun j => cls j (τ j)) (pushProfile A fun j => cls j (τ j))
            (pushProfile C fun j => cls j (τ j)) else 0) =
      (1 / 2) * ∑ m ∈ Finset.range n, ∫ μ in admissibleInterval p, (∑ τ : ∀ j, T j, (∏ j, (π j (τ j) : ℝ)) *
        (if Function.Injective (fun j => cls j (τ j)) then F m (fun j => cls j (τ j)) μ else 0)) ∂logMeasure p := by
    have e1 : ∀ m ∈ Finset.range n, (∫ μ in admissibleInterval p, (∑ τ : ∀ j, T j, (∏ j, (π j (τ j) : ℝ)) *
        (if Function.Injective (fun j => cls j (τ j)) then F m (fun j => cls j (τ j)) μ else 0)) ∂logMeasure p) =
        ∑ τ : ∀ j, T j, (∏ j, (π j (τ j) : ℝ)) * (if Function.Injective (fun j => cls j (τ j)) then
          (∫ μ in admissibleInterval p, F m (fun j => cls j (τ j)) μ ∂logMeasure p) else 0) := by
      intro m _
      rw [integral_finset_sum _ fun τ _ => hInt m τ]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [integral_const_mul]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl e1, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [hConeEq]
    split_ifs
    · rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ => by ring
    · simp
  have hK0 : 0 ≤ K := by positivity
  have hWindowMeasureLeLogP : (logMeasure p).real (admissibleInterval p) ≤ Real.log p :=
    (measureReal_mono (Set.subset_univ _)).trans_eq logMeasure_real_univ
  rw [hWeightedSum]
  calc
    _ ≤ (1 / 2) * ∑ m ∈ Finset.range n, (∫ _ in admissibleInterval p, K ∂logMeasure p) := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ => ?_) (by norm_num)
      refine integral_mono_ae (integrable_finset_sum _ fun τ _ => hInt m τ) (integrable_const K) ?_
      filter_upwards [ae_restrict_mem hWindowMeasurable] with μ hμ
      obtain ⟨h1, h2⟩ := hWindowBounds μ hμ
      refine le_of_eq_of_le ?_ (expected_defect_le cls π hπ hRhoNonneg5 hρ (fun i => A i m μ - C i m μ) h1 h2
        (fun i => hd i m μ hμ) (hl m μ hμ) hLLeTwoP)
      refine Finset.sum_congr rfl fun τ _ => ?_
      split_ifs with hinj
      · simp only [hFEq5]
        rw [hgs _ hinj, hgi _ hinj]
      · rfl
    _ = (1 / 2) * n * ((logMeasure p).real (admissibleInterval p) * K) := by
      simp only [setIntegral_const, smul_eq_mul, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring
    _ ≤ (1 / 2) * n * (Real.log p * K) := by gcongr
    _ = _ := by ring

end ZeroEstimates.WeightSum
