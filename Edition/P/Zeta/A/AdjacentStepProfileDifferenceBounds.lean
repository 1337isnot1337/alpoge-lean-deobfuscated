/- Reading edition
Proves that a descent step profile lies on the grid, vanishes from the step length
on, interlaces between consecutive steps, and agrees at consecutive steps away from
the distinguished automorphism. A nonzero consecutive difference forces the point
into the band, with the scaled difference between `β / T ^ 2` and the point itself.
Band endpoints are also bounded when `Z ≤ T`. Warnings: `schemeTensor` is a shell
set, not a tensor; `hDataZ` binds `100 ≤ Z`; `hEndpointBound` binds two different
endpoint inequalities in two proofs.
-/

module

public import P.Zeta.A.AdjacentStepIndexDecomposition

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.Auxiliary28.AdjacentStep
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {E : ZeroDensityData2 L}

theorem profile_on_grid (F : E.DescentStepData) (j : ℕ) : GaloisWeightFamily.On2 E.g F.m' (F.e j) := by
  have hT : (100 : ℝ) ≤ E.sc.T := E.sc.hundred_le_T
  have hβ : 0 < E.g.β := E.g.betaPos
  have hη : 0 < E.g.η := E.g.etaPos
  have hDataZ : (100 : ℝ) ≤ E.Z := E.hundred_le
  have hA : ((E.A : ℝ≥0) : ℝ) = E.g.β * E.Z := Real.coe_toNNReal _ (by positivity)
  have hAPos : 0 < ((E.A : ℝ≥0) : ℝ) := by rw [hA]; positivity
  have hAlphaStepAntitone : ∀ n, F.α (n + 1) ≤ F.α n := fun n => by
    rcases F.hAlphaStep n with h | ⟨h1, _⟩
    · linarith
    · have : 0 ≤ E.g.β / E.sc.T := div_nonneg hβ.le (by linarith)
      linarith
  have hanti : Antitone F.α := antitone_nat_of_succ_le hAlphaStepAntitone
  have hAlphaLeA : ∀ n, F.α n ≤ ((E.A : ℝ≥0) : ℝ) := fun n => by
    rw [hA]; exact (F.hAlphaLeSigma2 n).trans (F.sigma_le n)
  have hShellTimeLe : ∀ (t t' : ℕ) (μ : ℝ), μ ∈ E.g.schemeTensor t → μ ∈ E.g.schemeTensor t' → t ≤ t' := by
    intro t t' μ h h'
    by_contra hlt
    push Not at hlt
    have hc : ((t' : ℝ) + 1) ≤ (t : ℝ) := by exact_mod_cast hlt
    have h1 : E.g.β * Real.exp (((t' : ℝ) + 1) * E.g.η) ≤ E.g.β * Real.exp ((t : ℝ) * E.g.η) := by
      gcongr
    simp only [ExtendedGridPoint.schemeTensor, Set.mem_Ioc] at h h'
    linarith [h.1, h'.2]
  have hMemIff : ∀ (t : ℕ) (μ : ℝ), μ ∈ E.g.schemeTensor t → (μ ∈ E.bandSet F.i ↔ t ∈ E.gradedFamily F.i) := by
    intro t μ hμ
    simp only [ZetaTheory.ZeroDensityData2.bandSet, Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨t', ht', hμ'⟩
      have : t' = t := le_antisymm (hShellTimeLe _ _ _ hμ' hμ) (hShellTimeLe _ _ _ hμ hμ')
      exact this ▸ ht'
    · intro ht; exact ⟨t, ht, hμ⟩
  have hK : (F.i + 1) * E.N₁ ≤ E.g.K := by
    rw [E.primeField, Nat.mul_comm E.N₁]; exact Nat.mul_le_mul_right _ F.hIndexLt4
  have hGradeLtK : ∀ t ∈ E.gradedFamily F.i, t < E.g.K := by
    intro t ht
    simp only [ZetaTheory.ZeroDensityData2.gradedFamily, Finset.mem_Ico] at ht
    exact lt_of_lt_of_le (lt_of_lt_of_le ht.2 (Nat.sub_le _ _)) hK
  have hmeas : MeasurableSet (E.bandSet F.i) := by
    unfold ZetaTheory.ZeroDensityData2.bandSet
    exact Finset.measurableSet_biUnion _ (fun t _ => measurableSet_Ioc)
  have hind : ∀ μ, (E.bandSet F.i).indicator (1 : ℝ → ℝ≥0) μ ≤ 1 := by
    intro μ; unfold Set.indicator; split_ifs <;> simp
  intro τ'
  unfold ZetaTheory.ZeroDensityData2.DescentStepData.e ZetaTheory.ZeroDensityData2.levelWeight5
  by_cases hτ : τ' = F.τ
  · simp only [hτ, ↓reduceIte]
    refine ⟨⟨?_, ⟨1, ?_⟩, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
    · intro k
      exact (measurable_one.indicator hmeas).const_mul _
    · intro k μ
      try dsimp only
      exact mul_le_one' (Real.toNNReal_le_one.mpr ((div_le_one hAPos).mpr (hAlphaLeA _))) (hind μ)
    · intro k μ
      have : F.α (k + 1 + j) ≤ F.α (k + j) := hanti (by omega)
      try dsimp only
      exact mul_le_mul_of_nonneg_right (Real.toNNReal_le_toNNReal (by gcongr)) zero_le
    · intro k hk
      funext μ
      have : F.α (k + j) = 0 := F.hAlphaZeroFrom _ (by have := F.r_le; omega)
      simp [this]
    · intro k t _ μ hμ μ' hμ'
      try dsimp only
      by_cases h1 : t ∈ E.gradedFamily F.i
      · rw [Set.indicator_of_mem ((hMemIff t μ hμ).mpr h1), Set.indicator_of_mem ((hMemIff t μ' hμ').mpr h1)]
        rfl
      · rw [Set.indicator_of_notMem (fun h => h1 ((hMemIff t μ hμ).mp h)),
          Set.indicator_of_notMem (fun h => h1 ((hMemIff t μ' hμ').mp h))]
    · intro k μ hμ
      have : μ ∉ E.bandSet F.i := by
        intro h
        simp only [ZetaTheory.ZeroDensityData2.bandSet, Set.mem_iUnion, exists_prop] at h
        obtain ⟨t, ht, hμt⟩ := h
        exact hμ t (hGradeLtK t ht) hμt
      try dsimp only
      simp [Set.indicator_of_notMem this]
    · intro k μ
      try dsimp only
      exact mul_le_one' (Real.toNNReal_le_one.mpr ((div_le_one hAPos).mpr (hAlphaLeA _))) (hind μ)
  · simp only [hτ, ↓reduceIte]
    refine ⟨⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩,
      ⟨fun _ _ _ _ _ _ _ => rfl, fun _ _ _ => rfl⟩, fun _ _ => zero_le_one⟩

theorem profile_eq_zero_of_r_le (F : E.DescentStepData) {j : ℕ} (hj : F.r ≤ j) : F.e j = 0 := by
  funext τ' k μ
  have : F.α (k + j) = 0 := F.hAlphaZeroFrom _ (by omega)
  simp [ZetaTheory.ZeroDensityData2.DescentStepData.e, ZetaTheory.ZeroDensityData2.levelWeight5, this]

theorem profile_step_interlacing (F : E.DescentStepData) (k m : ℕ) (μ : ℝ) :
    F.e (k + 1) F.τ m μ ≤ F.e k F.τ m μ ∧ F.e k F.τ (m + 1) μ ≤ F.e (k + 1) F.τ m μ := by
  have hT : (100 : ℝ) ≤ E.sc.T := E.sc.hundred_le_T
  have hβ : 0 < E.g.β := E.g.betaPos
  have hDataZ : (100 : ℝ) ≤ E.Z := E.hundred_le
  have hA : ((E.A : ℝ≥0) : ℝ) = E.g.β * E.Z := Real.coe_toNNReal _ (by positivity)
  have hAPos : 0 < ((E.A : ℝ≥0) : ℝ) := by rw [hA]; positivity
  have hAlphaStepAntitone : ∀ n, F.α (n + 1) ≤ F.α n := fun n => by
    rcases F.hAlphaStep n with h | ⟨h1, _⟩
    · linarith
    · have : 0 ≤ E.g.β / E.sc.T := div_nonneg hβ.le (by linarith)
      linarith
  have hanti : Antitone F.α := antitone_nat_of_succ_le hAlphaStepAntitone
  simp only [ZetaTheory.ZeroDensityData2.DescentStepData.e, ZetaTheory.ZeroDensityData2.levelWeight5, ↓reduceIte]
  refine ⟨mul_le_mul_of_nonneg_right (Real.toNNReal_le_toNNReal ?_) zero_le, le_of_eq ?_⟩
  · exact div_le_div_of_nonneg_right (hanti (by omega)) hAPos.le
  · rw [show m + 1 + k = m + (k + 1) by omega]

theorem profile_eq_succ_of_ne_tau (F : E.DescentStepData) (k : ℕ) {τ' : L ≃ₐ[ℚ] L} (h : τ' ≠ F.τ) : F.e k τ' = F.e (k + 1) τ' := by
  funext k' μ
  simp [ZetaTheory.ZeroDensityData2.DescentStepData.e, ZetaTheory.ZeroDensityData2.levelWeight5, h]

theorem profile_diff_bounds_of_ne_zero (F : E.DescentStepData) (k m : ℕ) (μ : ℝ) (hT : 1 ≤ E.sc.T)
    (h : (F.e k F.τ m μ : ℝ) - F.e (k + 1) F.τ m μ ≠ 0) :
    E.g.β / E.sc.T ^ 2 ≤ (E.A : ℝ) * ((F.e k F.τ m μ : ℝ) - F.e (k + 1) F.τ m μ) ∧
      (E.A : ℝ) * ((F.e k F.τ m μ : ℝ) - F.e (k + 1) F.τ m μ) ≤ μ ∧
      E.bandScale F.i ≤ μ ∧ μ ≤ bandUpper E F.i := by
  have hT : (100 : ℝ) ≤ E.sc.T := E.sc.hundred_le_T
  have hβ : 0 < E.g.β := E.g.betaPos
  have hDataZ : (100 : ℝ) ≤ E.Z := E.hundred_le
  have hA : ((E.A : ℝ≥0) : ℝ) = E.g.β * E.Z := Real.coe_toNNReal _ (by positivity)
  have hAPos : 0 < ((E.A : ℝ≥0) : ℝ) := by rw [hA]; positivity
  have hAlphaStepAntitone : ∀ n, F.α (n + 1) ≤ F.α n := fun n => by
    rcases F.hAlphaStep n with h | ⟨h1, _⟩
    · linarith
    · have : 0 ≤ E.g.β / E.sc.T := div_nonneg hβ.le (by linarith)
      linarith
  have hanti : Antitone F.α := antitone_nat_of_succ_le hAlphaStepAntitone
  have hα0 : ∀ n, 0 ≤ F.α n := fun n => by
    have h1 := hanti (Nat.le_add_right n F.r)
    rw [F.hAlphaZeroFrom (n + F.r) (by omega)] at h1
    exact h1
  simp only [ZetaTheory.ZeroDensityData2.DescentStepData.e, ZetaTheory.ZeroDensityData2.levelWeight5, ↓reduceIte,
    ← add_assoc] at h ⊢
  by_cases hμ : μ ∈ E.bandSet F.i
  · rw [Set.indicator_of_mem hμ] at h ⊢
    simp only [Pi.one_apply, mul_one] at h ⊢
    rw [Real.coe_toNNReal _ (div_nonneg (hα0 _) hAPos.le),
      Real.coe_toNNReal _ (div_nonneg (hα0 _) hAPos.le)] at h ⊢
    have heq : ((E.A : ℝ≥0) : ℝ) * (F.α (m + k) / ((E.A : ℝ≥0) : ℝ) - F.α (m + k + 1) / ((E.A : ℝ≥0) : ℝ)) =
        F.α (m + k) - F.α (m + k + 1) := by
      field_simp
    rw [heq]
    have hAlphaDiffNe : F.α (m + k) - F.α (m + k + 1) ≠ 0 := by
      intro h0; apply h; rw [div_sub_div_same, h0, zero_div]
    obtain ⟨h1, h2⟩ : E.g.β / E.sc.T ≤ F.α (m + k) - F.α (m + k + 1) ∧
        F.α (m + k) - F.α (m + k + 1) ≤ E.bandScale F.i := by
      rcases F.hAlphaStep (m + k) with h0 | h0
      · exact absurd h0 hAlphaDiffNe
      · exact h0
    simp only [ZetaTheory.ZeroDensityData2.bandSet, Set.mem_iUnion, exists_prop] at hμ
    obtain ⟨t, ht, hμt⟩ := hμ
    simp only [ZetaTheory.ZeroDensityData2.gradedFamily, Finset.mem_Ico] at ht
    simp only [ExtendedGridPoint.schemeTensor, Set.mem_Ioc] at hμt
    have hη : 0 < E.g.η := E.g.etaPos
    have hc1 : (F.i : ℝ) * E.N₁ ≤ t := by exact_mod_cast ht.1
    have hEndpointBound : (t : ℝ) + 1 ≤ (((F.i + 1) * E.N₁ - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_of_lt ht.2
    have hLowerLeMu : E.bandScale F.i ≤ μ := by
      have : E.bandScale F.i ≤ E.g.β * Real.exp ((t : ℝ) * E.g.η) := by
        unfold ZetaTheory.ZeroDensityData2.bandScale; gcongr
      linarith [hμt.1]
    have hhi : μ ≤ bandUpper E F.i := by
      have : E.g.β * Real.exp (((t : ℝ) + 1) * E.g.η) ≤ bandUpper E F.i := by
        unfold bandUpper; gcongr
      linarith [hμt.2]
    have hBetaDivSqLe : E.g.β / E.sc.T ^ 2 ≤ E.g.β / E.sc.T := by
      gcongr
      · nlinarith
    exact ⟨hBetaDivSqLe.trans h1, h2.trans hLowerLeMu, hLowerLeMu, hhi⟩
  · rw [Set.indicator_of_notMem hμ] at h
    simp at h

theorem parameter_bounds (F : E.DescentStepData) (hZT : E.Z ≤ E.sc.T) :
    E.g.β ≤ E.bandScale F.i ∧ E.bandScale F.i ≤ bandUpper E F.i ∧ bandUpper E F.i ≤ E.g.β * E.sc.T ^ 2 ∧
      bandUpper E F.i / E.bandScale F.i ≤ (E.P : ℝ) * (1 - 1 / E.sc.T) := by
  have hβ : 0 < E.g.β := E.g.betaPos
  have hη : 0 < E.g.η := E.g.etaPos
  have hT : (100 : ℝ) ≤ E.sc.T := E.sc.hundred_le_T
  have hN : 2 ≤ E.N₁ := E.hFiberCondition
  have hn1 : F.i * E.N₁ ≤ (F.i + 1) * E.N₁ - 1 := by
    apply Nat.le_sub_of_add_le
    rw [Nat.succ_mul]
    exact Nat.add_le_add_left (by omega) _
  have hn2 : (F.i + 1) * E.N₁ - 1 ≤ E.g.K := by
    have : (F.i + 1) * E.N₁ ≤ E.g.K := by
      rw [E.primeField, Nat.mul_comm E.N₁]; exact Nat.mul_le_mul_right _ F.hIndexLt4
    omega
  have hc1 : (F.i : ℝ) * E.N₁ ≤ (((F.i + 1) * E.N₁ - 1 : ℕ) : ℝ) := by exact_mod_cast hn1
  have hEndpointBound : (((F.i + 1) * E.N₁ - 1 : ℕ) : ℝ) ≤ (E.g.K : ℝ) := by exact_mod_cast hn2
  have hc3 : (((F.i + 1) * E.N₁ - 1 : ℕ) : ℝ) ≤ ((F.i : ℝ) + 1) * E.N₁ := by
    have : ((F.i + 1) * E.N₁ - 1 : ℕ) ≤ (F.i + 1) * E.N₁ := Nat.sub_le _ _
    exact_mod_cast this
  have hGradePos : 0 < E.bandScale F.i := by unfold ZetaTheory.ZeroDensityData2.bandScale; positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold ZetaTheory.ZeroDensityData2.bandScale
    exact le_mul_of_one_le_right hβ.le (Real.one_le_exp (by positivity))
  · unfold ZetaTheory.ZeroDensityData2.bandScale bandUpper
    gcongr
  · unfold bandUpper
    have h1 : Real.exp ((((F.i + 1) * E.N₁ - 1 : ℕ) : ℝ) * E.g.η) ≤ Real.exp ((E.g.K : ℝ) * E.g.η) :=
      Real.exp_le_exp.mpr (by gcongr)
    have h2 := E.scaled_bound_le
    have h3 : E.sc.T ≤ E.sc.T ^ 2 := by nlinarith
    gcongr
    linarith
  · rw [div_le_iff₀ hGradePos]
    have hExpLe : Real.exp (1 / 50) ≤ (E.P : ℝ) * (1 - 1 / E.sc.T) := by
      have h1 : Real.exp (1 / 50) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by norm_num)
      have h2 := Real.exp_one_lt_d9
      have h3 : 1 / E.sc.T ≤ 1 / 100 := by gcongr
      have h4 : (5 : ℝ) ≤ (E.P : ℝ) := by exact_mod_cast E.primeBound
      nlinarith
    have hN1 : (E.N₁ : ℝ) * E.g.η ≤ 1 / 50 := E.hFiberEstimate
    have ha : (((F.i + 1) * E.N₁ - 1 : ℕ) : ℝ) * E.g.η ≤ (F.i : ℝ) * E.N₁ * E.g.η + 1 / 50 := by
      have : (((F.i + 1) * E.N₁ - 1 : ℕ) : ℝ) * E.g.η ≤ ((F.i : ℝ) + 1) * E.N₁ * E.g.η := by gcongr
      nlinarith
    unfold ZetaTheory.ZeroDensityData2.bandScale bandUpper
    calc E.g.β * Real.exp ((((F.i + 1) * E.N₁ - 1 : ℕ) : ℝ) * E.g.η)
        ≤ E.g.β * Real.exp ((F.i : ℝ) * E.N₁ * E.g.η + 1 / 50) := by gcongr
      _ = E.g.β * Real.exp ((F.i : ℝ) * E.N₁ * E.g.η) * Real.exp (1 / 50) := by
        rw [Real.exp_add]; ring
      _ ≤ E.g.β * Real.exp ((F.i : ℝ) * E.N₁ * E.g.η) * ((E.P : ℝ) * (1 - 1 / E.sc.T)) := by gcongr
      _ = (E.P : ℝ) * (1 - 1 / E.sc.T) * (E.g.β * Real.exp ((F.i : ℝ) * E.N₁ * E.g.η)) := by ring

end ZetaTheory.ZeroDensityData2.Auxiliary28.AdjacentStep

end
