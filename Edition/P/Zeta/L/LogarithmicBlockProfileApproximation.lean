/- Reading edition
Defines threshold profiles and schemes obtained by flooring block infima, proves exactness
on constant integer blocks, and expresses profile discrepancy through weighted squared
differences.
-/

module

public import P.Zeta.F.FrobeniusShiftedPairingSum

@[expose] public section

noncomputable section

open MeasureTheory
open scoped BigOperators NNReal

namespace ZetaTheory.LogBlockApproximation

open ZeroDensityData2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def logThresholdProfile (a₀ : ℝ) (f : ℝ → ℝ) : ℕ → ℝ → ℝ≥0 := fun d μ =>
  if 0 < μ ∧ (d : ℝ) < f (Real.log (a₀ / μ)) then 1 else 0

def blockInfScheme (E : ZeroDensityData2 L) (a₀ : ℝ) (f : (L ≃ₐ[ℚ] L) → ℝ → ℝ) : ZeroDensityData2.DepthProfile L := fun τ j =>
  ⌊sInf ((fun μ => f τ (Real.log (a₀ / μ))) '' E.bandSet j)⌋₊

section Local

variable (E : ZeroDensityData2 L)

theorem right_endpoint_mem_block (j : ℕ) : E.bandScale j * Real.exp E.bandWidth ∈ E.bandSet j := by
  have hN := E.hFiberCondition
  have h2 : 2 ≤ (j + 1) * E.N₁ := le_trans hN (Nat.le_mul_of_pos_left _ (Nat.succ_pos j))
  have hmem : (j + 1) * E.N₁ - 2 ∈ E.gradedFamily j := by
    rw [gradedFamily, Finset.mem_Ico, add_mul, one_mul]
    rw [add_mul, one_mul] at h2
    generalize j * E.N₁ = a at *
    omega
  refine Set.mem_iUnion₂.2 ⟨_, hmem, ?_⟩
  have ht : (((j + 1) * E.N₁ - 2 : ℕ) : ℝ) = (j : ℝ) * E.N₁ + E.N₁ - 2 := by
    rw [Nat.cast_sub h2]; push_cast; ring
  have htop : E.bandScale j * Real.exp E.bandWidth =
      E.g.β * Real.exp (((j : ℝ) * E.N₁ + E.N₁ - 2 + 1) * E.g.η) := by
    simp only [bandScale, bandWidth]
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  show _ ∈ Set.Ioc _ _
  rw [htop, ht, Set.mem_Ioc]
  refine ⟨mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 ?_) E.g.betaPos, le_rfl⟩
  nlinarith [E.g.etaPos]

theorem log_div_block_right_endpoint {a₀ : ℝ} (ha : 0 < a₀) (j : ℕ) :
    Real.log (a₀ / (E.bandScale j * Real.exp E.bandWidth)) =
      Real.log a₀ - Real.log E.g.β - j * E.N₁ * E.g.η - E.bandWidth := by
  have hβ := E.g.betaPos
  have h1 : 0 < E.g.β * Real.exp (j * E.N₁ * E.g.η) := mul_pos hβ (Real.exp_pos _)
  simp only [bandScale]
  rw [Real.log_div ha.ne' (mul_pos h1 (Real.exp_pos _)).ne', Real.log_mul h1.ne' (Real.exp_pos _).ne',
    Real.log_mul hβ.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp]
  ring

theorem bounds_of_mem_block {j : ℕ} {μ : ℝ} (hμ : μ ∈ E.bandSet j) :
    E.bandScale j < μ ∧ μ ≤ E.bandScale j * Real.exp E.bandWidth := by
  obtain ⟨t, ht, hμt⟩ := Set.mem_iUnion₂.1 hμ
  rw [gradedFamily, Finset.mem_Ico] at ht
  have h2n : t + 2 ≤ (j + 1) * E.N₁ := by
    have := ht.2
    generalize (j + 1) * E.N₁ = a at this ⊢
    omega
  have h1 : ((j * E.N₁ : ℕ) : ℝ) ≤ t := by exact_mod_cast ht.1
  have h2 : ((t + 2 : ℕ) : ℝ) ≤ ((j + 1) * E.N₁ : ℕ) := by exact_mod_cast h2n
  push_cast at h1 h2
  have hl : E.g.β * Real.exp (t * E.g.η) < μ := hμt.1
  have hr : μ ≤ E.g.β * Real.exp ((t + 1) * E.g.η) := hμt.2
  have hη := E.g.etaPos
  have hβ := E.g.betaPos
  constructor
  · refine lt_of_le_of_lt ?_ hl
    simp only [bandScale]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) hβ.le
  · refine hr.trans ?_
    simp only [bandScale, bandWidth]
    rw [mul_assoc, ← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) hβ.le

theorem log_div_bounds_of_mem_block {a₀ : ℝ} (ha : 0 < a₀) {j : ℕ} {μ : ℝ} (hμ : μ ∈ E.bandSet j) :
    Real.log (a₀ / (E.bandScale j * Real.exp E.bandWidth)) ≤ Real.log (a₀ / μ) ∧
      Real.log (a₀ / μ) ≤ Real.log (a₀ / E.bandScale j) := by
  obtain ⟨h1, h2⟩ := LogBlockApproximation.bounds_of_mem_block E hμ
  have hl : 0 < E.bandScale j := mul_pos E.g.betaPos (Real.exp_pos _)
  have hμ0 : 0 < μ := hl.trans h1
  exact ⟨Real.log_le_log (div_pos ha (hμ0.trans_le h2)) (div_le_div_of_nonneg_left ha.le hμ0 h2),
    Real.log_le_log (div_pos ha hμ0) (div_le_div_of_nonneg_left ha.le hl h1.le)⟩


theorem block_index_unique (j : ℕ) : E.bandSet j = Set.Ioc (E.bandScale j) (E.bandScale j * Real.exp E.bandWidth) := by
  have hf : Monotone fun t : ℕ => E.g.β * Real.exp (t * E.g.η) := fun a b hab =>
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by exact_mod_cast hab)
      E.g.etaPos.le)) E.g.betaPos.le
  have key := hf.biUnion_Ico_Ioc_map_succ (j * E.N₁) ((j + 1) * E.N₁ - 1)
  have e1 : E.bandSet j = ⋃ i ∈ Set.Ico (j * E.N₁) ((j + 1) * E.N₁ - 1),
      Set.Ioc ((fun t : ℕ => E.g.β * Real.exp (t * E.g.η)) i)
        ((fun t : ℕ => E.g.β * Real.exp (t * E.g.η)) (Order.succ i)) := by
    ext μ
    simp [bandSet, gradedFamily, ZeroEstimates.ExtendedGridPoint.schemeTensor, Order.succ_eq_add_one]
  have h1 : 1 ≤ (j + 1) * E.N₁ :=
    le_trans (by norm_num) (le_trans E.hFiberCondition (Nat.le_mul_of_pos_left _ (Nat.succ_pos j)))
  have c2 : (((j + 1) * E.N₁ - 1 : ℕ) : ℝ) = (j : ℝ) * E.N₁ + E.N₁ - 1 := by
    rw [Nat.cast_sub h1]; push_cast; ring
  rw [e1, key]
  simp only [bandScale, bandWidth, c2, Nat.cast_mul]
  congr 1
  rw [mul_assoc E.g.β, ← Real.exp_add]
  congr 2
  ring

theorem measurable_set_block2 (j : ℕ) : MeasurableSet (E.bandSet j) := by
  rw [block_index_unique]; exact measurableSet_Ioc

theorem threshold_mono2 {i j : ℕ} (h : i ≤ j) : E.bandScale i ≤ E.bandScale j :=
  mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 h) (Nat.cast_nonneg _)) E.g.etaPos.le)) E.g.betaPos.le

theorem block_index_eq_of_mem {j j' : ℕ} {μ : ℝ} (h1 : μ ∈ E.bandSet j) (h2 : μ ∈ E.bandSet j') : j = j' := by
  rw [block_index_unique] at h1 h2
  have hη := E.g.etaPos
  have hβ := E.g.betaPos
  have hN : (0 : ℝ) ≤ E.N₁ := Nat.cast_nonneg _
  have key : ∀ i i', i < i' → E.bandScale i * Real.exp E.bandWidth < E.bandScale i' := by
    intro i i' hii
    have : ((i : ℝ) + 1) ≤ i' := by exact_mod_cast hii
    simp only [bandScale, bandWidth]
    rw [mul_assoc E.g.β, ← Real.exp_add]
    refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 ?_) hβ
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 this) hN) hη.le]
  rcases lt_trichotomy j j' with h | h | h
  · exact absurd (h2.1.trans_le h1.2) (not_lt.2 (key j j' h).le)
  · exact h
  · exact absurd (h1.1.trans_le h2.2) (not_lt.2 (key j' j h).le)

theorem block_subset_cover_interval {j : ℕ} (hj : j < E.index7) : E.bandSet j ⊆ Set.Ioc E.g.β (E.bandScale E.index7) := by
  rw [block_index_unique]
  intro μ hμ
  have hη := E.g.etaPos
  have hβ := E.g.betaPos
  have hN : (0 : ℝ) ≤ E.N₁ := Nat.cast_nonneg _
  have hJLe : (j : ℝ) + 1 ≤ E.index7 := by exact_mod_cast hj
  constructor
  · refine lt_of_le_of_lt ?_ hμ.1
    simp only [bandScale]
    exact le_mul_of_one_le_right hβ.le
      (Real.one_le_exp (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hN) hη.le))
  · refine hμ.2.trans ?_
    simp only [bandScale, bandWidth]
    rw [mul_assoc E.g.β, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hβ.le
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hJLe) hN) hη.le]

theorem log_div_block_start {a₀ : ℝ} (ha : 0 < a₀) (j : ℕ) :
    Real.log (a₀ / E.bandScale j) = Real.log a₀ - Real.log E.g.β - j * E.N₁ * E.g.η := by
  simp only [bandScale]
  rw [Real.log_div ha.ne' (mul_pos E.g.betaPos (Real.exp_pos _)).ne',
    Real.log_mul E.g.betaPos.ne' (Real.exp_pos _).ne', Real.log_exp]
  ring

theorem log_block_index_unique {a₀ : ℝ} (ha : 0 < a₀) {j j' : ℕ} {v : ℝ}
    (h1 : Real.log (a₀ / (E.bandScale j * Real.exp E.bandWidth)) ≤ v) (h2 : v ≤ Real.log (a₀ / E.bandScale j))
    (hDistConeLe : Real.log (a₀ / (E.bandScale j' * Real.exp E.bandWidth)) ≤ v) (h2' : v ≤ Real.log (a₀ / E.bandScale j')) :
    j = j' := by
  rw [LogBlockApproximation.log_div_block_right_endpoint E ha] at h1 hDistConeLe
  rw [LogBlockApproximation.log_div_block_start E ha] at h2 h2'
  have hη := E.g.etaPos
  have hN : (0 : ℝ) ≤ E.N₁ := Nat.cast_nonneg _
  have hL : E.bandWidth = ((E.N₁ : ℝ) - 1) * E.g.η := rfl
  rcases lt_trichotomy j j' with h | h | h
  · exfalso
    have : (j : ℝ) + 1 ≤ j' := by exact_mod_cast h
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 this) hN) hη.le]
  · exact h
  · exfalso
    have : (j' : ℝ) + 1 ≤ j := by exact_mod_cast h
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 this) hN) hη.le]

theorem constant_on_block_of_avoids_breaks {a₀ : ℝ} (ha : 0 < a₀) {s : Finset ℝ} {f : ℝ → ℝ}
    (hf : ∀ u u', (∀ v ∈ s, v < min u u' ∨ max u u' < v) → f u = f u') {j : ℕ}
    (hWitness : ∀ v ∈ s, v < Real.log (a₀ / (E.bandScale j * Real.exp E.bandWidth)) ∨ Real.log (a₀ / E.bandScale j) < v)
    {μ : ℝ} (hμ : μ ∈ E.bandSet j) :
    ∀ μ' ∈ E.bandSet j, f (Real.log (a₀ / μ')) = f (Real.log (a₀ / μ)) := by
  intro μ' hμ'
  have hScale := LogBlockApproximation.log_div_bounds_of_mem_block E ha hμ
  have hScalePrime := LogBlockApproximation.log_div_bounds_of_mem_block E ha hμ'
  apply hf
  intro v hvs
  rcases hWitness v hvs with h1 | h1
  · exact Or.inl (lt_min (by linarith [hScalePrime.1]) (by linarith [hScale.1]))
  · exact Or.inr (max_lt (by linarith [hScalePrime.2]) (by linarith [hScale.2]))

theorem weightLevelSet_on_block (f : DepthProfile L) (τ : L ≃ₐ[ℚ] L) (d : ℕ) {j₀ : ℕ} (hGridLowerBound : j₀ < E.index7) {μ : ℝ}
    (hμ : μ ∈ E.bandSet j₀) : (E.weightLevelSet f τ d μ : ℝ) = if d < f τ j₀ then 1 else 0 := by
  unfold weightLevelSet
  rw [Finset.sum_eq_single j₀]
  · by_cases hd : d < f τ j₀ <;> simp [hd, Set.indicator_apply, hμ]
  · intro j _ hNonzero
    have : μ ∉ E.bandSet j := fun h' => hNonzero (LogBlockApproximation.block_index_eq_of_mem E h' hμ)
    by_cases hd : d < f τ j <;> simp [hd, Set.indicator_apply, this]
  · intro h'
    exact absurd (Finset.mem_range.2 hGridLowerBound) h'

theorem weightLevelSet_zero_off_blocks (f : DepthProfile L) (τ : L ≃ₐ[ℚ] L) (d : ℕ) {μ : ℝ}
    (hμ : ∀ j < E.index7, μ ∉ E.bandSet j) : (E.weightLevelSet f τ d μ : ℝ) = 0 := by
  unfold weightLevelSet
  rw [Finset.sum_eq_zero fun j hj => by
    by_cases hd : d < f τ j <;> simp [hd, Set.indicator_apply, hμ j (Finset.mem_range.1 hj)]]
  simp

theorem sum_range_ite_lt_le (m M : ℕ) :
    ∑ d ∈ Finset.range m, (if (d : ℝ) < M then (1 : ℝ) else 0) ≤ M := by
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
  have : (Finset.range m).filter (fun d : ℕ => (d : ℝ) < M) ⊆ Finset.range M := by
    intro d hd
    exact Finset.mem_range.2 (by exact_mod_cast (Finset.mem_filter.1 hd).2)
  exact_mod_cast (Finset.card_le_card this).trans (Finset.card_range M).le

theorem integrable_on_mul_div_of_support_in_ioc {β X : ℝ} (hβ : 0 < β) {φ ψ : ℝ → ℝ}
    (hφ : AEStronglyMeasurable φ (volume.restrict (Set.Ioi 0)))
    (hψ : AEStronglyMeasurable ψ (volume.restrict (Set.Ioi 0)))
    (hφ1 : ∀ μ, |φ μ| ≤ 1) (hPsiAbsLeOne : ∀ μ, |ψ μ| ≤ 1) (hs : ∀ μ, φ μ ≠ 0 → β < μ ∧ μ ≤ X) :
    IntegrableOn (fun μ => φ μ * ψ μ / μ) (Set.Ioi 0) := by
  have hm : AEStronglyMeasurable (fun μ => φ μ * ψ μ / μ) (volume.restrict (Set.Ioi 0)) :=
    ((hφ.aemeasurable.mul hψ.aemeasurable).div aemeasurable_id).aestronglyMeasurable
  have hG : Integrable ((Set.Ioc β X).indicator fun _ => 1 / β) (volume.restrict (Set.Ioi 0)) := by
    rw [integrable_indicator_iff measurableSet_Ioc]
    exact integrableOn_const (lt_of_le_of_lt (Measure.restrict_apply_le _ _) measure_Ioc_lt_top).ne
  refine Integrable.mono' hG hm (ae_restrict_of_forall_mem measurableSet_Ioi fun μ (hμ : 0 < μ) => ?_)
  by_cases hz : φ μ = 0
  · rw [hz, zero_mul, zero_div, norm_zero]
    exact Set.indicator_nonneg (fun _ _ => (one_div_pos.2 hβ).le) _
  · obtain ⟨hl, hr⟩ := hs μ hz
    rw [Set.indicator_of_mem (Set.mem_Ioc.2 ⟨hl, hr⟩), Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hμ]
    calc |φ μ| * |ψ μ| / μ ≤ 1 / μ :=
          div_le_div_of_nonneg_right (by nlinarith [hφ1 μ, hPsiAbsLeOne μ, abs_nonneg (φ μ), abs_nonneg (ψ μ)]) hμ.le
      _ ≤ 1 / β := one_div_le_one_div_of_le hβ hl.le

theorem integral_indicator_div_eq_log_ratio {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ μ in Set.Ioi 0, (Set.Ioc a b).indicator (1 : ℝ → ℝ) μ * 1 / μ = Real.log (b / a) := by
  have e : (fun μ : ℝ => (Set.Ioc a b).indicator (1 : ℝ → ℝ) μ * 1 / μ) =
      (Set.Ioc a b).indicator (fun μ => μ⁻¹) := by
    ext μ
    by_cases hμ : μ ∈ Set.Ioc a b
    · rw [Set.indicator_of_mem hμ, Set.indicator_of_mem hμ, Pi.one_apply, one_mul, one_div]
    · rw [Set.indicator_apply, if_neg hμ, Set.indicator_apply, if_neg hμ, zero_mul, zero_div]
  have hsub : Set.Ioc a b ⊆ Set.Ioi 0 := by
    intro x hx
    exact ha.trans hx.1
  rw [e, setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.2 hsub,
    ← intervalIntegral.integral_of_le hab, integral_inv_of_pos ha (ha.trans_le hab)]

theorem integrable_indicator_div {a b : ℝ} (ha : 0 < a) :
    IntegrableOn (fun μ => (Set.Ioc a b).indicator (1 : ℝ → ℝ) μ * 1 / μ) (Set.Ioi 0) :=
  integrable_on_mul_div_of_support_in_ioc (X := b) ha (measurable_one.indicator measurableSet_Ioc).aestronglyMeasurable
    aestronglyMeasurable_const
    (fun μ => by by_cases hμ : μ ∈ Set.Ioc a b <;> simp [Set.indicator_apply, hμ])
    (fun μ => by simp)
    (fun μ hNonzero => by have := Set.mem_of_indicator_ne_zero hNonzero; exact this)

theorem profile_gap_eq_sum_integral_sq (m : ℕ) (a b : GaloisWeightFamily L)
    (haEq2 : ∀ τ d, IntegrableOn (fun μ => (a τ d μ : ℝ) * a τ d μ / μ) (Set.Ioi 0))
    (hImageEq9 : ∀ τ d, IntegrableOn (fun μ => (b τ d μ : ℝ) * b τ d μ / μ) (Set.Ioi 0))
    (hab : ∀ τ d, IntegrableOn (fun μ => (a τ d μ : ℝ) * b τ d μ / μ) (Set.Ioi 0)) :
    energyDistanceSq m a b = ∑ τ, ∑ d ∈ Finset.range m, ∫ μ in Set.Ioi 0, ((a τ d μ : ℝ) - b τ d μ) ^ 2 / μ := by
  unfold energyDistanceSq totalCrossEnergy ZeroEstimates.crossEnergy
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [show (fun μ => ((a τ d μ : ℝ) - b τ d μ) ^ 2 / μ) = fun μ =>
      ((a τ d μ : ℝ) * a τ d μ / μ + (b τ d μ : ℝ) * b τ d μ / μ) - 2 * ((a τ d μ : ℝ) * b τ d μ / μ) from
    funext fun μ => by ring]
  rw [integral_sub, integral_add, integral_const_mul]
  all_goals first
    | exact (haEq2 τ d).add (hImageEq9 τ d)
    | exact (hab τ d).const_mul 2
    | exact haEq2 τ d
    | exact hImageEq9 τ d

end Local

theorem logThresholdProfile_of_pos {a₀ : ℝ} {f : ℝ → ℝ} {d : ℕ} {μ : ℝ} (hμ : 0 < μ) :
    (logThresholdProfile a₀ f d μ : ℝ) = if (d : ℝ) < f (Real.log (a₀ / μ)) then 1 else 0 := by
  unfold logThresholdProfile
  by_cases hd : (d : ℝ) < f (Real.log (a₀ / μ))
  · rw [if_pos ⟨hμ, hd⟩, if_pos hd, NNReal.coe_one]
  · rw [if_neg (fun h => hd h.2), if_neg hd, NNReal.coe_zero]

theorem blockInfScheme_le_value {E : ZeroDensityData2 L} {a₀ : ℝ} {f : (L ≃ₐ[ℚ] L) → ℝ → ℝ} (hf : ∀ τ u, 0 ≤ f τ u) (τ : L ≃ₐ[ℚ] L) {j : ℕ}
    {μ : ℝ} (hμ : μ ∈ E.bandSet j) : (blockInfScheme E a₀ f τ j : ℝ) ≤ f τ (Real.log (a₀ / μ)) := by
  unfold blockInfScheme
  have h0 : 0 ≤ sInf ((fun μ => f τ (Real.log (a₀ / μ))) '' E.bandSet j) :=
    Real.sInf_nonneg (by rintro _ ⟨ν, _, rfl⟩; exact hf _ _)
  refine le_trans (Nat.floor_le h0) (csInf_le ⟨0, ?_⟩ ⟨μ, hμ, rfl⟩)
  rintro _ ⟨ν, _, rfl⟩
  exact hf _ _


theorem blockInfScheme_eq_of_constant {E : ZeroDensityData2 L} {a₀ : ℝ} {f : (L ≃ₐ[ℚ] L) → ℝ → ℝ} (hNatValued : ∀ τ u, ∃ m : ℕ, f τ u = m) {τ : L ≃ₐ[ℚ] L}
    {j : ℕ} {μ : ℝ} (hμ : μ ∈ E.bandSet j)
    (hc : ∀ μ' ∈ E.bandSet j, f τ (Real.log (a₀ / μ')) = f τ (Real.log (a₀ / μ))) :
    (blockInfScheme E a₀ f τ j : ℝ) = f τ (Real.log (a₀ / μ)) := by
  have hImageEq : (fun μ => f τ (Real.log (a₀ / μ))) '' E.bandSet j = {f τ (Real.log (a₀ / μ))} := by
    ext x
    constructor
    · rintro ⟨μ', hμ', rfl⟩
      exact hc μ' hμ'
    · rintro rfl
      exact ⟨μ, hμ, rfl⟩
  obtain ⟨m, hm⟩ := hNatValued τ (Real.log (a₀ / μ))
  unfold blockInfScheme
  rw [hImageEq, csInf_singleton, hm, Nat.floor_natCast]

end ZetaTheory.LogBlockApproximation
