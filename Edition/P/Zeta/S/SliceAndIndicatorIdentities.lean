/- Reading edition
Collects elementary identities, including Gauss sums, clamped-sum telescoping, exponential
window membership, indicator integrals, slicing sums, and the expression of a step-profile
mass as a weighted count over logarithmic windows.
-/

module

public import P.Zeta.P.ProfileSlicingAndMass

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ZetaTheory.GridApproximation

open ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

section Preliminaries10

namespace SliceIdentities

theorem sum_range_mul_two (n : ℕ) :
    (∑ i ∈ Finset.range n, (i : ℝ)) * 2 = n * ((n : ℝ) - 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, add_mul, ih]; push_cast; ring

theorem sum_rho_eq_radius_add_first_moments (r : ℕ) : ∑ i : Fin (r + 1), ProjectiveLineShells.rho2 r i = 0 := by
  have h2 := sum_range_mul_two (r + 1)
  simp only [ProjectiveLineShells.rho2]
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => (r : ℝ) / 2 - (i : ℝ)) (r + 1),
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast at h2 ⊢
  linear_combination (-1 / 2 : ℝ) * h2

theorem sum_min_clamp_eq (D : ℕ) (x : ℝ) :
    ∑ α ∈ Finset.range D, min 1 (max (x - α) 0) = min (D : ℝ) (max x 0) := by
  induction D generalizing x with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero]
    exact (min_eq_left (le_max_right _ _)).symm
  | succ D ih =>
    have e : ∀ α ∈ Finset.range D,
        min 1 (max (x - ((α + 1 : ℕ) : ℝ)) 0) = min 1 (max (x - 1 - α) 0) := by
      intro α _
      congr 2
      push_cast
      ring
    rw [Finset.sum_range_succ', Finset.sum_congr rfl e, ih]
    have hD : (0 : ℝ) ≤ D := Nat.cast_nonneg D
    push_cast
    simp only [sub_zero, min_def, max_def]
    split_ifs <;> linarith

def schemeTensor (h η : ℝ) (k : ℤ) : Set ℝ := Set.Ioc (h * Real.exp (k * η)) (h * Real.exp ((k + 1) * η))

theorem mem_log_interval_iff_ceil_eq {h η μ : ℝ} (hh : 0 < h) (hη : 0 < η) (hμ : 0 < μ) (k : ℤ) :
    μ ∈ schemeTensor h η k ↔ ⌈Real.log (μ / h) / η⌉ = k + 1 := by
  have hq : 0 < μ / h := div_pos hμ hh
  rw [schemeTensor, Set.mem_Ioc, Int.ceil_eq_iff, lt_div_iff₀ hη, div_le_iff₀ hη, Real.lt_log_iff_exp_lt hq,
    Real.log_le_iff_le_exp hq, lt_div_iff₀ hh, div_le_iff₀ hh]
  push_cast
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by simpa [mul_comm] using h1, by simpa [mul_comm] using h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨by simpa [mul_comm] using h1, by simpa [mul_comm] using h2⟩

theorem toBoundedStep_div_eq_sum_indicator (P : WeightSystem) {h η β₀ μ : ℝ} (hh : 0 < h) (hη : 0 < η) (j : ℕ)
    (hμ : μ ∈ Set.Ioc h (h * Real.exp β₀)) :
    (WeightSystem.toBoundedStep P h η j μ : ℝ) / h =
      ∑ k ∈ Finset.Ico 0 ⌈β₀ / η⌉, (schemeTensor h η k).indicator (fun _ => (P j k : ℝ) / h) μ := by
  obtain ⟨hμ1, hMuUpper⟩ := hμ
  have hμ0 : 0 < μ := hh.trans hμ1
  have hq : 0 < μ / h := div_pos hμ0 hh
  have hLogMuDivHPos : 0 < Real.log (μ / h) := Real.log_pos ((one_lt_div hh).mpr hμ1)
  have hLogMuDivHLeBeta : Real.log (μ / h) ≤ β₀ := by
    rw [Real.log_le_iff_le_exp hq, div_le_iff₀ hh, mul_comm]; exact hMuUpper
  set k₀ : ℤ := ⌈Real.log (μ / h) / η⌉ - 1 with hk₀
  have hmem : μ ∈ schemeTensor h η k₀ := by rw [mem_log_interval_iff_ceil_eq hh hη hμ0]; ring
  have hK0Mem : k₀ ∈ Finset.Ico 0 ⌈β₀ / η⌉ := by
    rw [Finset.mem_Ico]
    constructor
    · have : 0 < ⌈Real.log (μ / h) / η⌉ := Int.ceil_pos.mpr (div_pos hLogMuDivHPos hη)
      omega
    · have : ⌈Real.log (μ / h) / η⌉ ≤ ⌈β₀ / η⌉ :=
        Int.ceil_le_ceil (div_le_div_of_nonneg_right hLogMuDivHLeBeta hη.le)
      omega
  rw [Finset.sum_eq_single k₀, Set.indicator_of_mem hmem]
  · simp only [WeightSystem.toBoundedStep, if_pos hμ0, hk₀]
  · intro k _ hk
    apply Set.indicator_of_notMem
    rw [mem_log_interval_iff_ceil_eq hh hη hμ0]
    omega
  · intro h'; exact absurd hK0Mem h'

theorem integral_log_interval_indicator_const {h η β₀ : ℝ} (hh : 0 < h) (hη : 0 < η) (k : ℤ) (hk : 0 ≤ k)
    (hStepLe13 : (k + 1) * η ≤ β₀) (c : ℝ) :
    ∫ μ in Set.Ioc h (h * Real.exp β₀), (schemeTensor h η k).indicator (fun _ => c) μ =
      c * (h * Real.exp ((k + 1) * η) - h * Real.exp (k * η)) := by
  have hsub : schemeTensor h η k ⊆ Set.Ioc h (h * Real.exp β₀) := by
    apply Set.Ioc_subset_Ioc
    · have : (1 : ℝ) ≤ Real.exp (k * η) :=
        Real.one_le_exp (mul_nonneg (by exact_mod_cast hk) hη.le)
      nlinarith
    · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hStepLe13) hh.le
  have hle : h * Real.exp (k * η) ≤ h * Real.exp ((k + 1) * η) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hh.le
  rw [integral_indicator (by exact measurableSet_Ioc), Measure.restrict_restrict (by exact measurableSet_Ioc),
    Set.inter_eq_left.mpr hsub, setIntegral_const, schemeTensor, Real.volume_real_Ioc,
    max_eq_left (sub_nonneg.mpr hle), smul_eq_mul, mul_comm]

end SliceIdentities

variable {N k M : ℕ} (f : Fin N → ℤ → ℕ) {β₀ h η : ℝ}

theorem sum_tiltedWeights_eq (r : ℕ) (hh : 0 < h) (β : Fin N × Fin k × Fin M)
    (hsupp : ∀ j μ, profile2 f h η β j μ ≠ 0 → μ ≤ 3 * h) (j : ℕ) (μ : ℝ) :
    ∑ i : Fin (r + 1), tiltedProfileWeights (n := k) f h η r h β i j μ = ∑ i : Fin (r + 1), profileMonomialTable (n := k) f h η r β i j μ := by
  by_cases hb : profile2 f h η β j μ = 0
  · simp [tiltedProfileWeights, profileMonomialTable, tiltedStageWeights, linearStageWeights, hb]
  have hμ0 : 0 < μ := by
    by_contra hμ
    exact hb (by simp [profile2, WeightSystem.toBoundedStep, hμ])
  have hMuSupport := hsupp j μ hb
  have hMuRatioNonneg : 0 ≤ 2 * μ / (3 * h) := by positivity
  have hMuRatioLeTwo : 2 * μ / (3 * h) ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  have hnn : ∀ i : Fin (r + 1), (((r : ℝ) / 2 + (1 - 2 * μ / (3 * h)) * ProjectiveLineShells.rho2 r i).toNNReal : ℝ) =
      (r : ℝ) / 2 + (1 - 2 * μ / (3 * h)) * ProjectiveLineShells.rho2 r i := by
    intro i
    have hi : (i : ℝ) ≤ r := by exact_mod_cast Nat.lt_succ_iff.mp i.isLt
    have hICastNonneg : (0 : ℝ) ≤ i := Nat.cast_nonneg _
    apply Real.coe_toNNReal
    simp only [ProjectiveLineShells.rho2]
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ 2 - 2 * μ / (3 * h) by linarith) (sub_nonneg.mpr hi),
      mul_nonneg hMuRatioNonneg hICastNonneg]
  have hsub : ∀ i : Fin (r + 1), (((r - (i : ℕ) : ℕ) : ℝ)) = (r : ℝ) - i := fun i => by
    rw [Nat.cast_sub (Nat.lt_succ_iff.mp i.isLt)]
  have e1 : ∀ i : Fin (r + 1), (r : ℝ) - i = (r : ℝ) / 2 + ProjectiveLineShells.rho2 r i := fun i => by
    simp only [ProjectiveLineShells.rho2]; ring
  apply NNReal.eq
  simp only [tiltedProfileWeights, profileMonomialTable, tiltedStageWeights, linearStageWeights, NNReal.coe_sum, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast, hnn,
    hsub, e1]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, add_comm]
  congr 1
  simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, SliceIdentities.sum_rho_eq_radius_add_first_moments,
    zero_mul, mul_zero]

theorem sum_slice_eq {D : ℕ} {Θ : ℝ} (hΘ : 0 < Θ) (a : ℕ → ℝ → ℝ≥0) (j : ℕ) (μ : ℝ) (ha : (a j μ : ℝ) ≤ Θ) :
    ∑ α ∈ Finset.range D, (slice D Θ a α j μ : ℝ) = D * a j μ / Θ := by
  have hx0 : 0 ≤ (D : ℝ) * a j μ / Θ := by positivity
  have hxD : (D : ℝ) * a j μ / Θ ≤ D := by
    rw [div_le_iff₀ hΘ]; exact mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg D)
  have e : ∀ α ∈ Finset.range D,
      ((slice D Θ a α j μ : ℝ≥0) : ℝ) = min 1 (max ((D : ℝ) * a j μ / Θ - α) 0) := by
    intro α _
    simp only [slice, NNReal.coe_min, NNReal.coe_one, Real.coe_toNNReal']
  rw [Finset.sum_congr rfl e, SliceIdentities.sum_min_clamp_eq, max_eq_left hx0, min_eq_right hxD]

theorem sliceMass_toBoundedStep_eq_wt (P : WeightSystem) (hh : 0 < h) (hη : 0 < η) (hβ₀ : 0 < β₀) (n : ℕ)
    (hP : ∀ j k', P j k' ≠ 0 → 0 ≤ k' ∧ (k' + 1) * η ≤ β₀) :
    integratedMass (WeightSystem.toBoundedStep P h η) h β₀ n = WeightSystem.wt P η n 0 (levelCount2 β₀ η) := by
  unfold integratedMass WeightSystem.wt levelCount2
  refine Finset.sum_congr rfl fun j _ => ?_
  have hint : ∀ k ∈ Finset.Ico (0 : ℤ) ⌈β₀ / η⌉,
      Integrable ((SliceIdentities.schemeTensor h η k).indicator fun _ => (P j k : ℝ) / h)
        (volume.restrict (Set.Ioc h (h * Real.exp β₀))) := fun k _ =>
    (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).indicator
      (by exact measurableSet_Ioc)
  rw [setIntegral_congr_fun (by exact measurableSet_Ioc) fun μ hμ =>
      SliceIdentities.toBoundedStep_div_eq_sum_indicator P hh hη j hμ, integral_finset_sum _ hint]
  refine Finset.sum_congr rfl fun k' _ => ?_
  by_cases hk : P j k' = 0
  · simp [hk]
  obtain ⟨hKPrimeAux, hStepLe13⟩ := hP j k' hk
  have hKSuccEtaLeBeta : ((k' : ℝ) + 1) * η ≤ β₀ := by exact_mod_cast hStepLe13
  rw [SliceIdentities.integral_log_interval_indicator_const hh hη k' hKPrimeAux hKSuccEtaLeBeta]
  field_simp

end Preliminaries10

end ZetaTheory.GridApproximation
