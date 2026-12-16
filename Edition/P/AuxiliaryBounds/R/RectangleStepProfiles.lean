/- Reading edition
Studies step profiles attached to rectangle representations on exponential grid cells,
proving cellwise formulas, vanishing off cells, boundedness by one, decreasing structure
and band constancy.
-/

module

public import P.AuxiliaryBounds.U.UniformConstantFromBandApproximants

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone LocalModels

theorem grid_point_mono (g : ExtendedGridPoint) {i i' : ℕ} (h : i ≤ i') :
    g.β * Real.exp (i * g.η) ≤ g.β * Real.exp (i' * g.η) := by
  have : (i : ℝ) * g.η ≤ i' * g.η := mul_le_mul_of_nonneg_right (by exact_mod_cast h) g.eta_pos.le
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 this) g.beta_pos.le

theorem cells_disjoint2 (g : ExtendedGridPoint) {i i' : ℕ} (h : i ≠ i') : Disjoint (g.windowBand i) (g.windowBand i') := by
  rw [Set.disjoint_left]
  intro μ hμ hμ'
  simp only [ExtendedGridPoint.windowBand, Set.mem_Ioc] at hμ hμ'
  rcases Nat.lt_or_gt_of_ne h with hlt | hlt
  · have e := grid_point_mono g (Nat.succ_le_of_lt hlt)
    rw [Nat.cast_succ] at e
    linarith [hμ.2, hμ'.1]
  · have e := grid_point_mono g (Nat.succ_le_of_lt hlt)
    rw [Nat.cast_succ] at e
    linarith [hμ.1, hμ'.2]

theorem step_eq_on_cell {g : ExtendedGridPoint} (s : RectangleRepresentation g) {i : ℕ} (hi : i < g.K) {μ : ℝ} (hμ : μ ∈ g.windowBand i) (m : ℕ) :
    s.toBoundedStep m μ = if m < s.f i then s.φ i else 0 := by
  unfold RectangleRepresentation.toBoundedStep
  rw [Finset.sum_eq_single i]
  · simp [Set.indicator_apply, hμ]
  · intro i' _ hNonzero
    have hn : μ ∉ g.windowBand i' := fun h' => Set.disjoint_left.1 (cells_disjoint2 g hNonzero) h' hμ
    simp [Set.indicator_apply, hn]
  · intro h
    exact absurd (Finset.mem_range.2 hi) h

theorem step_eq_zero_off_cells {g : ExtendedGridPoint} (s : RectangleRepresentation g) {μ : ℝ} (hμ : ∀ i < g.K, μ ∉ g.windowBand i) (m : ℕ) :
    s.toBoundedStep m μ = 0 := by
  unfold RectangleRepresentation.toBoundedStep
  refine Finset.sum_eq_zero fun i hi => ?_
  simp [Set.indicator_apply, hμ i (Finset.mem_range.1 hi)]

theorem step_le_one {g : ExtendedGridPoint} (s : RectangleRepresentation g) (m : ℕ) (μ : ℝ) : s.toBoundedStep m μ ≤ 1 := by
  by_cases h : ∃ i < g.K, μ ∈ g.windowBand i
  · obtain ⟨i, hi, hμ⟩ := h
    rw [step_eq_on_cell s hi hμ]
    split_ifs
    · exact s.mono_le i
    · exact zero_le_one
  · push_neg at h
    rw [step_eq_zero_off_cells s h]
    exact zero_le_one

theorem step_isBounded {g : ExtendedGridPoint} (s : RectangleRepresentation g) {n : ℕ} (hf : ∀ i, s.f i ≤ n) : IsDecreasingProfile n s.toBoundedStep := by
  refine ⟨fun m => ?_, ⟨1, step_le_one s⟩, fun m μ => ?_, fun m hm => ?_⟩
  · change Measurable fun μ => ∑ i ∈ Finset.range g.K,
      (if m < s.f i then s.φ i * (g.windowBand i).indicator 1 μ else 0)
    refine Finset.measurable_sum _ fun i _ => ?_
    by_cases h : m < s.f i
    · simp only [h, if_true]
      exact (measurable_one.indicator (by unfold ExtendedGridPoint.windowBand; exact measurableSet_Ioc)).const_mul _
    · simp only [h, if_false]
      exact measurable_const
  · unfold RectangleRepresentation.toBoundedStep
    refine Finset.sum_le_sum fun i _ => ?_
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (by omega) h2
    · exact zero_le
    · exact le_rfl
  · funext μ
    simp only [RectangleRepresentation.toBoundedStep, Pi.zero_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hn : ¬ m < s.f i := by have := hf i; omega
    simp [hn]

theorem step_adapted {g : ExtendedGridPoint} (s : RectangleRepresentation g) : g.IsBandConstant s.toBoundedStep := by
  refine ⟨fun m i hi μ hμ μ' hμ' => ?_, fun m μ hμ => step_eq_zero_off_cells s hμ m⟩
  rw [step_eq_on_cell s hi hμ, step_eq_on_cell s hi hμ']

theorem indicator_lt_mono {m a b : ℕ} (h : a ≤ b) :
    (if m < a then (1 : ℝ≥0) else 0) ≤ if m < b then 1 else 0 := by
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (lt_of_lt_of_le h1 h) h2
  · exact zero_le_one
  · exact le_rfl

theorem indicator_succ_lt_le {m a b : ℕ} (h : a ≤ b + 1) :
    (if m + 1 < a then (1 : ℝ≥0) else 0) ≤ if m < b then 1 else 0 := by
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (by omega) h2
  · exact zero_le_one
  · exact le_rfl

theorem derived_from_shear (h : BandApproximantExists) : PerturbationDistanceBound := by
  obtain ⟨c, hc⟩ := profile_perturbation_bound_of_band_approximant h
  refine ⟨c, ?_⟩
  intro w sc g hR q₀ hq₀ σ₀ σ₁ _ _ _ _ j hcard S hφ hf l L hBounds hout hL N _ scaleBound idx _ _ _ _ X T₀ T₁ hHundred hFirstLower
    hJoint3 AlgNumbers _ U hU hU₀ hU₁ hQb hE hN hN' u u' hPDvdSub hu hu' V₀ V₀' hVLeft hVPrime3 hp hp' x x' hx hx'
  have hβ := g.beta_pos
  have hη := g.eta_pos
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hOneLeTSq : (1 : ℝ) ≤ sc.T ^ 2 := by nlinarith
  have hK : Real.exp (g.K * g.η) ≤ sc.T := hR.2.2.1
  have hCoordStepBounds : ∀ i, (S (some (.inr j))).f i ≤ (S none).f i ∧ (S none).f i ≤ (S (some (.inr j))).f i + 1 := by
    intro i
    by_cases hli : l ≤ i ∧ i < l + L
    · rw [hBounds i hli.1 hli.2]; omega
    · rw [hout i (by omega)]; omega
  have hlo : g.β ≤ g.β * Real.exp ((min l g.K : ℕ) * g.η) :=
    le_mul_of_one_le_right hβ.le (Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) hη.le))
  have hScaledExpMono : g.β * Real.exp ((min l g.K : ℕ) * g.η) ≤ g.β * Real.exp ((min (l + L) g.K : ℕ) * g.η) :=
    grid_point_mono g (by omega)
  have hhi : g.β * Real.exp ((min (l + L) g.K : ℕ) * g.η) ≤ g.β * sc.T ^ 2 := by
    have e1 := grid_point_mono g (show min (l + L) g.K ≤ g.K by omega)
    have e2 : g.β * Real.exp (g.K * g.η) ≤ g.β * sc.T := mul_le_mul_of_nonneg_left hK hβ.le
    have hExpEqPow2 : g.β * sc.T ≤ g.β * sc.T ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) hβ.le
    linarith
  have hScaledExpRatioLe : g.β * Real.exp ((min (l + L) g.K : ℕ) * g.η) / (g.β * Real.exp ((min l g.K : ℕ) * g.η)) ≤
      q₀ * (1 - 1 / sc.T) := by
    rw [mul_div_mul_left _ _ hβ.ne', ← Real.exp_sub, ← sub_mul]
    refine le_trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right ?_ hη.le)) hL
    have : ((min (l + L) g.K : ℕ) : ℝ) ≤ (min l g.K : ℕ) + L := by
      exact_mod_cast (show min (l + L) g.K ≤ min l g.K + L by omega)
    linarith
  have hPointwiseStepBounds : ∀ m μ, (S (some (.inr j))).toBoundedStep m μ ≤ (S none).toBoundedStep m μ ∧
      (S none).toBoundedStep (m + 1) μ ≤ (S (some (.inr j))).toBoundedStep m μ := by
    intro m μ
    by_cases hμ : ∃ i < g.K, μ ∈ g.windowBand i
    · obtain ⟨i, hi, hLt5⟩ := hμ
      have key : ∀ (s : RectangleRepresentation g) (m : ℕ), s.toBoundedStep m μ = if m < s.f i then s.φ i else 0 :=
        fun s m => step_eq_on_cell s hi hLt5 m
      simp only [key, hφ]
      exact ⟨indicator_lt_mono (hCoordStepBounds i).1, indicator_succ_lt_le (hCoordStepBounds i).2⟩
    · push_neg at hμ
      simp only [step_eq_zero_off_cells _ hμ, le_refl, and_self]
  have hdiff : ∀ m μ, ((S none).toBoundedStep m μ : ℝ) - (S (some (.inr j))).toBoundedStep m μ ≠ 0 →
      (g.β * Real.exp ((min l g.K : ℕ) * g.η) ≤ μ ∧ μ ≤ g.β * Real.exp ((min (l + L) g.K : ℕ) * g.η)) ∧
        g.β / sc.T ^ 2 ≤ g.β * (((S none).toBoundedStep m μ : ℝ) - (S (some (.inr j))).toBoundedStep m μ) ∧
        g.β * (((S none).toBoundedStep m μ : ℝ) - (S (some (.inr j))).toBoundedStep m μ) ≤ μ := by
    intro m μ hd
    by_cases hμ : ∃ i < g.K, μ ∈ g.windowBand i
    · obtain ⟨i, hi, hLt5⟩ := hμ
      have key : ∀ (s : RectangleRepresentation g) (m : ℕ), s.toBoundedStep m μ = if m < s.f i then s.φ i else 0 :=
        fun s m => step_eq_on_cell s hi hLt5 m
      simp only [key, hφ] at hd ⊢
      by_cases hli : l ≤ i ∧ i < l + L
      · have hfi := hBounds i hli.1 hli.2
        rw [hfi] at hd ⊢
        have hm : m = (S (some (.inr j))).f i := by
          by_contra hNonzero
          rcases Nat.lt_or_gt_of_ne hNonzero with h1 | h1
          · simp [h1, show m < (S (some (.inr j))).f i + 1 by omega] at hd
          · simp [show ¬ m < (S (some (.inr j))).f i + 1 by omega, show ¬ m < (S (some (.inr j))).f i by omega] at hd
        subst hm
        rw [if_pos (lt_add_one ((S (some (.inr j))).f i)), if_neg (lt_irrefl ((S (some (.inr j))).f i))]
        simp only [NNReal.coe_one, NNReal.coe_zero, sub_zero, mul_one]
        have hμ1 : g.β * Real.exp (i * g.η) < μ := hLt5.1
        have hMuLeBetaExp : μ ≤ g.β * Real.exp ((i + 1) * g.η) := hLt5.2
        have e1 := grid_point_mono g (show min l g.K ≤ i by omega)
        have e2 := grid_point_mono g (show i + 1 ≤ min (l + L) g.K by omega)
        rw [Nat.cast_succ] at e2
        have hExpEqPow2 : g.β ≤ g.β * Real.exp (i * g.η) :=
          le_mul_of_one_le_right hβ.le (Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) hη.le))
        refine ⟨⟨by linarith, by linarith⟩, div_le_self hβ.le hOneLeTSq, by linarith⟩
      · rw [hout i (by omega)] at hd
        exact absurd (sub_self _) hd
    · push_neg at hμ
      simp only [step_eq_zero_off_cells _ hμ, NNReal.coe_zero, sub_self, ne_eq, not_true_eq_false] at hd
  exact hc w sc g hR q₀ hq₀ σ₀ σ₁ j hcard (fun α => (S α).toBoundedStep) (fun α => step_isBounded (S α) (hf α))
    (fun α => step_adapted (S α)) (fun α => step_le_one (S α)) g.β _ _ le_rfl
    (le_mul_of_one_le_right hβ.le hOneLeTSq) hlo hScaledExpMono hhi hScaledExpRatioLe hPointwiseStepBounds hdiff N scaleBound idx X T₀ T₁ hHundred hFirstLower hJoint3 AlgNumbers U hU
    hU₀ hU₁ hQb hE hN hN' u u' hPDvdSub hu hu' V₀ V₀' hVLeft hVPrime3 hp hp' x x' hx hx'

end ZeroEstimates
