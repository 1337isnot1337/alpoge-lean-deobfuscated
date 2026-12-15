/- Reading edition
Approximates a band-constant decreasing profile by averaged threshold indicator profiles,
using a Riemann-sum sandwich to bound total mass up to an error of order 1/L.
-/

module

public import P.Zeta.P.ProfileFramesAndLiftedInputs
public import P.ZeroEstimates.R.RectangleStepFunctionsOnGrid
public import P.ZeroEstimates.L.LogarithmicEnergyOfGridProfiles

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.FamilySumApprox

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

private theorem upper_endpoint_mem_cell (g : ExtendedGridPoint) (i : ℕ) : g.β * Real.exp ((i + 1) * g.η) ∈ g.schemeTensor i := by
  refine ⟨?_, le_rfl⟩
  have hη := g.etaPos
  exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by nlinarith)) g.betaPos

private theorem lt_card_filter_iff_of_antitone {n : ℕ} {P : ℕ → Prop} [DecidablePred P]
    (hanti : ∀ m m', m ≤ m' → P m' → P m) (hn : ∀ m, n ≤ m → ¬ P m) (m : ℕ) :
    m < ((Finset.range n).filter P).card ↔ P m := by
  constructor
  · intro h
    by_contra hP
    have hsub : (Finset.range n).filter P ⊆ Finset.range m := by
      intro m' hm'
      simp only [Finset.mem_filter, Finset.mem_range] at hm' ⊢
      by_contra hc
      exact hP (hanti m m' (not_lt.mp hc) hm'.2)
    have := Finset.card_le_card hsub
    simp only [Finset.card_range] at this
    omega
  · intro hP
    have hmn : m < n := by
      by_contra hc
      exact hn m (not_lt.mp hc) hP
    have hsub : Finset.range (m + 1) ⊆ (Finset.range n).filter P := by
      intro m' hm'
      simp only [Finset.mem_filter, Finset.mem_range] at hm' ⊢
      exact ⟨by omega, hanti m' m (by omega) hP⟩
    have := Finset.card_le_card hsub
    simp only [Finset.card_range] at this
    omega

def thresholdRectangle (g : ExtendedGridPoint) (n : ℕ) (b : ℕ → ℝ → ℝ≥0) (θ : ℝ) : RectangleRepresentation g where
  φ := fun _ => 1
  f := fun i => ((Finset.range n).filter fun m => θ < (b m (g.β * Real.exp ((i + 1) * g.η)) : ℝ)).card
  mono_le := fun _ => le_rfl
  φ_one := fun _ _ => rfl

theorem thresholdRectangle_f_le (g : ExtendedGridPoint) (n : ℕ) (b : ℕ → ℝ → ℝ≥0) (θ : ℝ) (i : ℕ) :
    (thresholdRectangle g n b θ).f i ≤ n := by
  show ((Finset.range n).filter _).card ≤ n
  exact (Finset.card_filter_le _ _).trans (Finset.card_range n).le

theorem thresholdRectangle_step_eq {g : ExtendedGridPoint} {n : ℕ} {b : ℕ → ℝ → ℝ≥0} (hb : IsDecreasingProfile n b) (ht : g.IsBandConstant b) {θ : ℝ}
    (hθ : 0 ≤ θ) (m : ℕ) (μ : ℝ) :
    (thresholdRectangle g n b θ).toBoundedStep m μ = if θ < (b m μ : ℝ) then 1 else 0 := by
  have hmono : ∀ ν, Antitone fun k => b k ν := fun ν => antitone_nat_of_succ_le fun k => hb.2.2.1 k ν
  show (∑ i ∈ Finset.range g.K, if m < (thresholdRectangle g n b θ).f i then
      (thresholdRectangle g n b θ).φ i * (g.schemeTensor i).indicator 1 μ else 0) = _
  by_cases h : ∃ i < g.K, μ ∈ g.schemeTensor i
  · obtain ⟨i, hi, hμ⟩ := h
    rw [g.sum_indicator_eq_of_mem (fun i => m < (thresholdRectangle g n b θ).f i) (thresholdRectangle g n b θ).φ hi hμ]
    have hr := upper_endpoint_mem_cell g i
    have hMLtFIff : m < (thresholdRectangle g n b θ).f i ↔ θ < (b m μ : ℝ) := by
      show m < ((Finset.range n).filter _).card ↔ _
      rw [lt_card_filter_iff_of_antitone (P := fun k => θ < (b k (g.β * Real.exp ((i + 1) * g.η)) : ℝ))]
      · rw [ht.1 m i hi _ hr μ hμ]
      · intro k k' hkk' hP
        exact lt_of_lt_of_le hP (by exact_mod_cast hmono _ hkk')
      · intro k hk hP
        rw [hb.2.2.2 k hk] at hP
        simp only [Pi.zero_apply, NNReal.coe_zero] at hP
        exact absurd hP (not_lt.mpr hθ)
    simp only [hMLtFIff]
    split_ifs <;> rfl
  · push Not at h
    rw [g.sum_indicator_eq_zero_of_not_mem (fun i => m < (thresholdRectangle g n b θ).f i) (thresholdRectangle g n b θ).φ h,
      ht.2 m μ h, NNReal.coe_zero]
    simp only [not_lt.mpr hθ, ite_false]

theorem thresholdRectangle_step_props {g : ExtendedGridPoint} {n : ℕ} {b : ℕ → ℝ → ℝ≥0} (hb : IsDecreasingProfile n b) (ht : g.IsBandConstant b)
    {θ : ℝ} (hθ : 0 ≤ θ) :
    IsDecreasingProfile n (thresholdRectangle g n b θ).toBoundedStep ∧ g.IsBandConstant (thresholdRectangle g n b θ).toBoundedStep ∧
      ∀ m μ, (thresholdRectangle g n b θ).toBoundedStep m μ ≤ 1 :=
  ⟨RectangleRepresentation.toBoundedStep_isBounded _ (thresholdRectangle_f_le g n b θ), RectangleRepresentation.toBoundedStep_adapted _, RectangleRepresentation.toBoundedStep_le_one _⟩

theorem riemann_threshold_sandwich {L : ℕ} (hL : 1 ≤ L) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (L : ℝ)⁻¹ * ∑ l ∈ Finset.range L, (if ((l : ℝ) + 1) / L < x then (1 : ℝ) else 0) ≤ x ∧
      x ≤ (L : ℝ)⁻¹ * ∑ l ∈ Finset.range L, (if ((l : ℝ) + 1) / L < x then (1 : ℝ) else 0) + (L : ℝ)⁻¹ := by
  have hLPos5 : (0 : ℝ) < L := by exact_mod_cast hL
  set N := ⌈(L : ℝ) * x⌉₊ with hN
  have hNLeL : N ≤ L := Nat.ceil_le.mpr (by nlinarith)
  have hiff : ∀ l : ℕ, ((l : ℝ) + 1) / L < x ↔ l < N - 1 := by
    intro l
    rw [div_lt_iff₀ hLPos5, mul_comm x]
    have := (Nat.lt_ceil (a := (L : ℝ) * x) (n := l + 1))
    push_cast at this
    rw [← this]
    omega
  have hsum : ∑ l ∈ Finset.range L, (if ((l : ℝ) + 1) / L < x then (1 : ℝ) else 0) = ((N - 1 : ℕ) : ℝ) := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 1
    have : (Finset.range L).filter (fun l : ℕ => ((l : ℝ) + 1) / L < x) = Finset.range (N - 1) := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_range, hiff]
      omega
    rw [this, Finset.card_range]
  rw [hsum]
  have hLXLeN : (L : ℝ) * x ≤ N := Nat.le_ceil _
  have hlo : ((N - 1 : ℕ) : ℝ) ≤ (L : ℝ) * x := by
    rcases Nat.eq_zero_or_pos N with h0 | hpos
    · rw [h0]
      simp only [Nat.zero_sub, Nat.cast_zero]
      positivity
    · have : N - 1 < N := by omega
      exact (Nat.lt_ceil.mp this).le
  have hcast : ((N - 1 : ℕ) : ℝ) + 1 ≥ N := by
    rcases Nat.eq_zero_or_pos N with h0 | hpos
    · rw [h0]; simp
    · rw [Nat.cast_sub (by omega)]; simp
  constructor
  · rw [inv_mul_le_iff₀ hLPos5]
    linarith
  · rw [← mul_add_one, le_inv_mul_iff₀ hLPos5]
    linarith

theorem totalMass_le_threshold_average {g : ExtendedGridPoint} {n : ℕ} {b : ℕ → ℝ → ℝ≥0} (hb : IsDecreasingProfile n b) (ht : g.IsBandConstant b)
    (h1 : ∀ m μ, b m μ ≤ 1) {L : ℕ} (hL : 1 ≤ L) :
    totalProfileMass n b ≤ (L : ℝ)⁻¹ * ∑ l ∈ Finset.range L, totalProfileMass n (thresholdRectangle g n b (((l : ℝ) + 1) / L)).toBoundedStep +
      n * (g.β * Real.exp (g.K * g.η)) / L := by
  have hLPos5 : (0 : ℝ) < L := by exact_mod_cast hL
  set E := g.β * Real.exp (g.K * g.η) with hE
  set I := Set.Ioc g.β E with hI
  have hβ := g.betaPos
  have hISubsetPos : I ⊆ Set.Ioi (0 : ℝ) := fun μ hμ => lt_trans hβ hμ.1
  have hIfin : MeasureTheory.volume I ≠ ⊤ := measure_Ioc_lt_top.ne
  have hθ : ∀ l : ℕ, (0 : ℝ) ≤ ((l : ℝ) + 1) / L := fun l => by positivity
  set s : ℕ → ℕ → ℝ → ℝ≥0 := fun l => (thresholdRectangle g n b (((l : ℝ) + 1) / L)).toBoundedStep with hs
  have hsS : ∀ l, IsDecreasingProfile n (s l) ∧ g.IsBandConstant (s l) ∧ ∀ m μ, s l m μ ≤ 1 :=
    fun l => thresholdRectangle_step_props hb ht (hθ l)
  have hIntegrableOn : ∀ a : ℕ → ℝ → ℝ≥0, g.IsBandConstant a → ∀ m,
      ∫ μ in Set.Ioi (0 : ℝ), (a m μ : ℝ) = ∫ μ in I, (a m μ : ℝ) := by
    intro a ha m
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi hISubsetPos fun μ hμ => ?_
    rw [g.eq_zero_off_window ha m hμ.2, NNReal.coe_zero]
  have hint : ∀ a : ℕ → ℝ → ℝ≥0, (∀ m, Measurable (a m)) → (∀ m μ, a m μ ≤ 1) → ∀ m,
      MeasureTheory.IntegrableOn (fun μ => (a m μ : ℝ)) I := by
    intro a hm hABound m
    refine MeasureTheory.Measure.integrableOn_of_bounded (M := 1) hIfin
      (hm m).coe_nnreal_real.aestronglyMeasurable (Filter.Eventually.of_forall fun μ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (NNReal.coe_nonneg _)]
    exact_mod_cast hABound m μ
  have hBLeAverageAddInv : ∀ m, ∀ μ, (b m μ : ℝ) ≤
      (L : ℝ)⁻¹ * (∑ l ∈ Finset.range L, (s l m μ : ℝ)) + (L : ℝ)⁻¹ := by
    intro m μ
    have hDiscretizationUpper := (riemann_threshold_sandwich hL (NNReal.coe_nonneg (b m μ)) (by exact_mod_cast h1 m μ)).2
    convert hDiscretizationUpper using 4 with l _
    show (((thresholdRectangle g n b (((l : ℝ) + 1) / L)).toBoundedStep m μ : ℝ≥0) : ℝ) = _
    rw [thresholdRectangle_step_eq hb ht (hθ l)]
    split_ifs <;> simp
  have hm1 : ∀ m, ∫ μ in Set.Ioi (0 : ℝ), (b m μ : ℝ) ≤
      (L : ℝ)⁻¹ * (∑ l ∈ Finset.range L, ∫ μ in Set.Ioi (0 : ℝ), (s l m μ : ℝ)) + (L : ℝ)⁻¹ * E := by
    intro m
    rw [hIntegrableOn b ht m]
    simp_rw [hIntegrableOn _ (hsS _).2.1 m]
    have hsi : ∀ l, MeasureTheory.IntegrableOn (fun μ => (s l m μ : ℝ)) I :=
      fun l => hint (s l) (hsS l).1.1 (hsS l).2.2 m
    calc ∫ μ in I, (b m μ : ℝ)
        ≤ ∫ μ in I, ((L : ℝ)⁻¹ * (∑ l ∈ Finset.range L, (s l m μ : ℝ)) + (L : ℝ)⁻¹) := by
          refine MeasureTheory.setIntegral_mono_on (hint b hb.1 h1 m) ?_ measurableSet_Ioc fun μ _ => hBLeAverageAddInv m μ
          exact ((MeasureTheory.integrable_finsetSum _ fun l _ => hsi l).const_mul _).add
            (MeasureTheory.integrableOn_const hIfin)
      _ = (L : ℝ)⁻¹ * (∑ l ∈ Finset.range L, ∫ μ in I, (s l m μ : ℝ)) + (L : ℝ)⁻¹ * (E - g.β) := by
          rw [MeasureTheory.integral_add ((MeasureTheory.integrable_finsetSum _ fun l _ => hsi l).const_mul _)
            (MeasureTheory.integrableOn_const hIfin), MeasureTheory.integral_const_mul,
            MeasureTheory.integral_finsetSum _ fun l _ => hsi l, MeasureTheory.setIntegral_const, hI,
            MeasureTheory.Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (by
              have : (1 : ℝ) ≤ Real.exp (g.K * g.η) := Real.one_le_exp (by have := g.etaPos; positivity)
              nlinarith), smul_eq_mul, mul_comm (E - g.β)]
      _ ≤ _ := by
          gcongr
          linarith
  unfold totalProfileMass
  calc ∑ m ∈ Finset.range n, ∫ μ in Set.Ioi (0 : ℝ), (b m μ : ℝ)
      ≤ ∑ m ∈ Finset.range n, ((L : ℝ)⁻¹ * (∑ l ∈ Finset.range L, ∫ μ in Set.Ioi (0 : ℝ), (s l m μ : ℝ)) +
          (L : ℝ)⁻¹ * E) := Finset.sum_le_sum fun m _ => hm1 m
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul]
      ring

end ZetaTheory.FamilySumApprox

end
