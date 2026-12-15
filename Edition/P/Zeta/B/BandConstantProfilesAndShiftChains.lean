/- Reading edition
Proves measurability, band-constancy, decreasing-profile, and support properties for
log-inverted level indicators of cell-constant step and complement-block functions, then
establishes the shift-chain condition for sufficiently large parameters.
-/

module

public import P.Zeta.R.RefinedSetupPiecesAndOutputs
public import P.Zeta.M.ModulusAdmissibilityAndProfiles

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ZetaTheory.RegimeChecks

open ZeroEstimates ZeroEstimates.Field AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem measurable_of_floor_const {η : ℝ} (hη : 0 < η) {f : ℝ → ℝ}
    (hf : ∀ u u', ⌊u / η⌋ = ⌊u' / η⌋ → f u = f u') : Measurable f := by
  have h : f = (fun j : ℤ => f (j * η)) ∘ (fun u => ⌊u / η⌋) := by
    funext u
    show f u = f (⌊u / η⌋ * η)
    exact hf _ _ (by simp [hη.ne'])
  rw [h]
  exact measurable_from_top.comp ((measurable_id.div_const η).floor)

theorem measurable_level_indicator_of_floor {a₀ η : ℝ} (hη : 0 < η) {f : ℝ → ℝ}
    (hf : ∀ u u', ⌊u / η⌋ = ⌊u' / η⌋ → f u = f u') (d : ℕ) : Measurable (levelIndicator2 a₀ f d) := by
  have hg : Measurable fun μ : ℝ => f (Real.log (a₀ / μ)) :=
    (measurable_of_floor_const hη hf).comp (Real.measurable_log.comp (measurable_const.div measurable_id))
  unfold levelIndicator2
  exact Measurable.ite ((measurableSet_lt measurable_const measurable_id).inter
    (measurableSet_lt measurable_const hg)) measurable_const measurable_const

theorem floor_log_div_eta_eq_of_mem_band (g : ExtendedGridPoint) {a₀ : ℝ} (ha : a₀ = g.β * Real.exp (g.K * g.η)) {i : ℕ}
    {μ : ℝ} (hμ : μ ∈ g.schemeTensor i) : ⌊Real.log (a₀ / μ) / g.η⌋ = (g.K : ℤ) - i - 1 := by
  obtain ⟨h1, h2⟩ := hμ
  have hβ := g.betaPos
  have hη := g.etaPos
  have hμ0 : 0 < μ := lt_trans (by positivity) h1
  have hl : Real.log (a₀ / μ) = Real.log g.β + g.K * g.η - Real.log μ := by
    rw [ha, Real.log_div (by positivity) hμ0.ne', Real.log_mul hβ.ne' (Real.exp_pos _).ne',
      Real.log_exp]
  have l1 : Real.log g.β + i * g.η < Real.log μ := by
    have := Real.log_lt_log (by positivity) h1
    rwa [Real.log_mul hβ.ne' (Real.exp_pos _).ne', Real.log_exp] at this
  have hLogMuUpper : Real.log μ ≤ Real.log g.β + (i + 1) * g.η := by
    have := Real.log_le_log hμ0 h2
    rwa [Real.log_mul hβ.ne' (Real.exp_pos _).ne', Real.log_exp] at this
  rw [Int.floor_eq_iff, hl]
  push_cast
  constructor
  · rw [le_div_iff₀ hη]; nlinarith
  · rw [div_lt_iff₀ hη]; nlinarith

theorem log_div_outside_of_not_mem_bands (g : ExtendedGridPoint) {a₀ : ℝ} (ha : a₀ = g.β * Real.exp (g.K * g.η)) {μ : ℝ} (hμ0 : 0 < μ)
    (hoff : ∀ i < g.K, μ ∉ g.schemeTensor i) : Real.log (a₀ / μ) < 0 ∨ g.K * g.η ≤ Real.log (a₀ / μ) := by
  by_contra hc
  push_neg at hc
  obtain ⟨hu0, hu1⟩ := hc
  have hβ := g.betaPos
  have hη := g.etaPos
  have ha0 : 0 < a₀ := by rw [ha]; positivity
  have hExpLogRatio : Real.exp (Real.log (a₀ / μ)) = a₀ / μ := Real.exp_log (div_pos ha0 hμ0)
  generalize hu : Real.log (a₀ / μ) = u at hu0 hu1 hExpLogRatio
  have hj1 : (⌊u / g.η⌋₊ : ℝ) ≤ u / g.η := Nat.floor_le (div_nonneg hu0 hη.le)
  have hj2 : u / g.η < ⌊u / g.η⌋₊ + 1 := Nat.lt_floor_add_one _
  have hFloorDivEtaLtK : ⌊u / g.η⌋₊ < g.K := by
    rw [Nat.floor_lt (div_nonneg hu0 hη.le), div_lt_iff₀ hη]; exact hu1
  apply hoff (g.K - 1 - ⌊u / g.η⌋₊) (by omega)
  have hμ : μ = g.β * Real.exp (g.K * g.η - u) := by
    rw [Real.exp_sub, ← mul_div_assoc, ← ha, hExpLogRatio]
    field_simp
  have hcast : ((g.K - 1 - ⌊u / g.η⌋₊ : ℕ) : ℝ) = g.K - 1 - ⌊u / g.η⌋₊ := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
  rw [le_div_iff₀ hη] at hj1
  rw [div_lt_iff₀ hη] at hj2
  unfold ExtendedGridPoint.schemeTensor
  rw [hμ, hcast]
  constructor
  · exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 (by nlinarith)) hβ
  · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) hβ.le

theorem level_indicator_profile_props (g : ExtendedGridPoint) {a₀ : ℝ} (ha : a₀ = g.β * Real.exp (g.K * g.η)) {m : ℕ} {f : ℝ → ℝ}
    (hcell : ∀ u u', ⌊u / g.η⌋ = ⌊u' / g.η⌋ → f u = f u') (hle : ∀ u, f u ≤ m)
    (hZeroTerm : ∀ u, u < 0 ∨ g.K * g.η ≤ u → f u ≤ 0) :
    IsDecreasingProfile m (levelIndicator2 a₀ f) ∧ g.IsBandConstant (levelIndicator2 a₀ f) ∧ ∀ d μ, levelIndicator2 a₀ f d μ ≤ 1 := by
  have h1 : ∀ d μ, levelIndicator2 a₀ f d μ ≤ 1 := by
    intro d μ; unfold levelIndicator2; split_ifs <;> simp
  refine ⟨⟨fun d => measurable_level_indicator_of_floor g.etaPos hcell d, ⟨1, h1⟩, ?_, ?_⟩, ⟨?_, ?_⟩, h1⟩
  · intro d μ
    unfold levelIndicator2
    by_cases h2 : 0 < μ ∧ (d : ℝ) < f (Real.log (a₀ / μ))
    · rw [if_pos h2]; split_ifs <;> simp
    · rw [if_neg h2, if_neg]
      rintro ⟨h3, h4⟩
      exact h2 ⟨h3, by push_cast at h4; linarith⟩
  · intro d hd
    funext μ
    unfold levelIndicator2
    rw [if_neg]
    · rfl
    rintro ⟨_, h⟩
    have e1 := hle (Real.log (a₀ / μ))
    have e2 : (m : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  · intro d i _ μ hμ μ' hμ'
    have hβ := g.betaPos
    have hp : 0 < μ := lt_trans (by positivity) hμ.1
    have hp' : 0 < μ' := lt_trans (by positivity) hμ'.1
    unfold levelIndicator2
    rw [hcell _ _ ((floor_log_div_eta_eq_of_mem_band g ha hμ).trans (floor_log_div_eta_eq_of_mem_band g ha hμ').symm)]
    simp [hp, hp']
  · intro d μ hoff
    unfold levelIndicator2
    rw [if_neg]
    rintro ⟨hp, h⟩
    have e1 := hZeroTerm _ (log_div_outside_of_not_mem_bands g ha hp hoff)
    have e2 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    linarith

theorem step_eq_of_subgrid_floor_eq {η : ℝ} (hη : 0 < η) {M : ℕ} (hM : 0 < M) (ψ : ℕ → ℝ) (s : ℕ) {u u' : ℝ}
    (h : ⌊u / (η / M)⌋ = ⌊u' / (η / M)⌋) : shiftedStepFunction η ψ s u = shiftedStepFunction η ψ s u' := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have e1 : ∀ v : ℝ, v / (η / M) = v / η * M := fun v => by field_simp
  have key : ∀ v : ℝ, ((s * M : ℕ) : ℤ) ≤ ⌊v / (η / M)⌋ ↔ (s : ℝ) * η ≤ v := by
    intro v
    rw [Int.le_floor, e1]
    push_cast
    constructor
    · intro hh
      have : (s : ℝ) ≤ v / η := le_of_mul_le_mul_right hh hM'
      rwa [le_div_iff₀ hη] at this
    · intro hh
      have : (s : ℝ) ≤ v / η := by rwa [le_div_iff₀ hη]
      exact mul_le_mul_of_nonneg_right this hM'.le
  have f1 : ∀ v : ℝ, (s : ℝ) * η ≤ v → ⌊(v - s * η) / η⌋₊ = ⌊v / (η / M)⌋.toNat / M - s := by
    intro v hSMulEtaLeV
    have hSLeVDivEta : (s : ℝ) ≤ v / η := by rwa [le_div_iff₀ hη]
    have e2 : (v - s * η) / η = v / η - s := by rw [sub_div, mul_div_cancel_right₀ _ hη.ne']
    have hEq28 : ⌊v / (η / M)⌋.toNat / M = ⌊v / η⌋₊ := by
      rw [Int.floor_toNat, e1, ← Nat.floor_div_natCast, mul_div_cancel_right₀ _ hM'.ne']
    have hFloorAddS := Nat.floor_add_natCast (sub_nonneg.2 hSLeVDivEta) s
    rw [sub_add_cancel] at hFloorAddS
    rw [e2, hEq28]
    omega
  unfold shiftedStepFunction
  by_cases hs : (s : ℝ) * η ≤ u
  · have hs' : (s : ℝ) * η ≤ u' := (key u').1 (by rw [← h]; exact (key u).2 hs)
    rw [if_pos hs, if_pos hs', f1 u hs, f1 u' hs', h]
  · have hs' : ¬ (s : ℝ) * η ≤ u' := fun hh => hs ((key u).1 (by rw [h]; exact (key u').2 hh))
    rw [if_neg hs, if_neg hs']

theorem step_nat_nonneg (η : ℝ) (ψ : ℕ → ℕ) (s : ℕ) (u : ℝ) : 0 ≤ shiftedStepFunction η (fun j => (ψ j : ℝ)) s u := by
  unfold shiftedStepFunction; split_ifs <;> positivity

theorem complement_block_eq_of_floor_eq {G : Type*} [Group G] [Fintype G] (η' l : ℝ) (n : ℕ) (F : G → ℝ → ℝ) (i : ℕ)
    (τ : G) {u u' : ℝ} (h : ⌊u / η'⌋ = ⌊u' / η'⌋) : complementBlock η' l n F i τ u = complementBlock η' l n F i τ u' := by
  simp only [complementBlock, gridWindowComplement, h]

theorem complement_block_eq_zero_outside {G : Type*} [Group G] [Fintype G] {η' l : ℝ} (n : ℕ) (F : G → ℝ → ℝ) (i : ℕ)
    (τ : G) (hη : 0 < η') (hl : 0 ≤ l) {u : ℝ} (hu : u < 0 ∨ 2 * l ≤ u) : complementBlock η' l n F i τ u = 0 := by
  unfold complementBlock
  rcases hu with hu | hu
  · rw [if_neg]
    rintro ⟨h1, -⟩
    have a1 : ⌊u / η'⌋ < 0 := Int.floor_lt.2 (by push_cast; exact div_neg_of_neg_of_pos hu hη)
    have a2 : 0 ≤ ⌈l / η'⌉ := Int.ceil_nonneg (div_nonneg hl hη.le)
    omega
  · split_ifs
    · unfold gridWindowComplement
      rw [if_neg]
      rintro ⟨-, h2⟩
      have e1 := Int.lt_floor_add_one (u / η')
      rw [div_lt_iff₀ hη] at e1
      linarith
    · rfl

theorem complement_block_le_n {G : Type*} [Group G] [Fintype G] (η' l : ℝ) (n : ℕ) {F : G → ℝ → ℝ} (i : ℕ) (τ : G)
    (hF : ∀ τ u, 0 ≤ F τ u) (u : ℝ) : complementBlock η' l n F i τ u ≤ n := by
  unfold complementBlock gridWindowComplement
  split_ifs
  all_goals first
    | positivity
    | linarith [hF τ (⌊u / η'⌋ * η' - l), le_max_left (F τ (⌊u / η'⌋ * η' - l)) (F τ ((⌊u / η'⌋ + 1) * η' - l))]

theorem pairModel_property :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ bound5 : ℕ, c₀ ≤ bound5 → ∀ (windowProfileFamily2 upperExponent c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (Support2 : ZeroDensityData L β₀ A a c B) (R : RefinedSetup Support2 K₀ Q cH windowProfileFamily2 bound5 upperExponent), x₀ ≤ Support2.x →
      (∀ k, ShiftChainCondition Support2.w R.sc' R.depth6 R.B' Support2.exponentBound (indicatorProfile2 Support2.a₀ (R.S k))) := by
  intro β₀ A a K₀ Q cH
  refine ⟨0, fun bound5 _ windowProfileFamily2 upperExponent c B => ⟨3, fun Support2 R hx k => ?_⟩⟩
  have hx0 : 0 < Support2.x := by linarith
  have hOneLeLogX : 1 ≤ Real.log Support2.x := by
    rw [Real.le_log_iff_exp_le hx0]
    have := Real.exp_one_lt_d9
    linarith
  have hEtaPos : 0 < Support2.η := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) Support2.hEtaLower4
  have hM : (0 : ℝ) < R.M₀ := by exact_mod_cast R.hMZeroPos
  have hEtaDivMZeroPos : 0 < Support2.η / R.M₀ := div_pos hEtaPos hM
  have hZPos : 0 < R.Z := by linarith [R.hundred_le]
  have hh : 0 < Support2.h := lt_of_lt_of_le (pow_pos hZPos _) R.hZPowLeH
  have hEtaGrid : R.gridPoint.η = Support2.η / R.M₀ := R.hGridEtaEq
  have hK : (R.gridPoint.K : ℝ) * R.gridPoint.η = R.gridOffset * (Support2.η / R.M₀) + Real.log Support2.x := by
    rw [R.hGridKEq, hEtaGrid, ← Support2.primeField]; push_cast; field_simp
  have ha : Support2.a₀ = R.gridPoint.β * Real.exp (R.gridPoint.K * R.gridPoint.η) := by
    show Support2.h * Support2.x = _
    rw [hK, R.hGridBetaEq, mul_assoc, ← Real.exp_add,
      show -(↑R.gridOffset * (Support2.η / ↑R.M₀)) + (↑R.gridOffset * (Support2.η / ↑R.M₀) + Real.log Support2.x) = Real.log Support2.x by ring,
      Real.exp_log hx0]
  have hOneLeQ : (1 : ℝ) ≤ R.q₀ := by exact_mod_cast R.hqZeroPrime.one_lt.le
  have hTwoLogQZeroLeKEta : 2 * Real.log R.q₀ ≤ R.gridPoint.K * R.gridPoint.η := by
    have hβ := R.gridPoint.betaPos
    have e1 : R.gridPoint.β * (R.q₀ : ℝ) ^ 2 ≤ Support2.h * Support2.x := by
      have := R.hGridBetaUpper; rwa [le_div_iff₀ (by positivity)] at this
    have e2 : (R.q₀ : ℝ) ^ 2 ≤ Real.exp (R.gridPoint.K * R.gridPoint.η) := by
      have hEq28 : Support2.h * Support2.x = R.gridPoint.β * Real.exp (R.gridPoint.K * R.gridPoint.η) := ha
      rw [hEq28] at e1
      exact le_of_mul_le_mul_left e1 hβ
    have := Real.log_le_log (by positivity) e2
    rw [Real.log_pow, Real.log_exp] at this
    push_cast at this
    linarith
  have hKs : 0 ≤ (R.gridOffset : ℝ) * (Support2.η / R.M₀) := by positivity
  have hXLeXLogSq : Support2.x ≤ Support2.x * Real.log Support2.x ^ 2 := by
    have hOneLeLogXSq : 1 ≤ Real.log Support2.x ^ 2 := one_le_pow₀ hOneLeLogX
    have := mul_le_mul_of_nonneg_left hOneLeLogXSq hx0.le
    linarith
  have hxLogSqLeCeil : Support2.x * Real.log Support2.x ^ 2 ≤ (Support2.exponentBound : ℝ) := Nat.le_ceil _
  have hOneLeCeil : 1 ≤ Support2.exponentBound := Nat.ceil_pos.2 (lt_of_lt_of_le hx0 hXLeXLogSq)
  have hXLogSqLeXCube : Support2.x * Real.log Support2.x ^ 2 ≤ Support2.x ^ (3 : ℝ) := by
    have hl : Real.log Support2.x ≤ Support2.x := (Real.log_le_sub_one_of_pos hx0).trans (by linarith)
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have h0 : 0 ≤ Real.log Support2.x := by linarith
    nlinarith [mul_le_mul hl hl h0 hx0.le]
  have hXCubeLeZ : Support2.x ^ (3 : ℝ) ≤ R.Z := by
    have e1 : Support2.x ^ (3 : ℝ) ≤ Support2.x ^ (4 * (a + 30)) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [R.ha0_2])
    have e2 : (1 : ℝ) ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) := one_le_pow₀ hOneLeQ
    have hEq28 : 0 ≤ Support2.x ^ (4 * (a + 30)) := by positivity
    nlinarith [R.hZLower]
  have hCeilLeN : Support2.exponentBound ≤ R.sc'.n := by
    rw [R.n'_eq]; exact Nat.ceil_mono (by linarith)
  have hn : (Support2.sc.n : ℝ) ≤ Support2.exponentBound := by
    rw [Support2.hSieve2.n_eq]
    exact_mod_cast Nat.ceil_mono hXLeXLogSq
  have hψ : ∀ ν τ j, ((Support2.ψ ν τ j : ℕ) : ℝ) ≤ Support2.exponentBound := fun ν τ j => by
    have e1 : ((Support2.ψ ν τ j : ℕ) : ℝ) ≤ Support2.num ν := by exact_mod_cast Support2.psi_le_num ν τ j
    linarith [Support2.num_le ν]
  have hValueNonneg : ∀ b τ u, 0 ≤ Support2.stepFiber b τ u := fun b τ u => by
    unfold ZeroDensityData.stepFiber bucketWeight
    exact Finset.sum_nonneg fun _ _ => step_nat_nonneg _ _ _ _
  refine ⟨hOneLeCeil, hCeilLeN, R.gridPoint, R.hGridAdmissible, R.hBetaTLeBPrime, fun τ => ?_⟩
  refine level_indicator_profile_props (f := R.S k τ) R.gridPoint ha ?_ ?_ ?_
  · intro u u' h
    rw [hEtaGrid] at h
    cases k with
    | inl ν =>
      show shiftedStepFunction Support2.η (fun j => (Support2.ψ ν τ j : ℝ)) (Support2.start ν) u =
        shiftedStepFunction Support2.η (fun j => (Support2.ψ ν τ j : ℝ)) (Support2.start ν) u'
      exact step_eq_of_subgrid_floor_eq hEtaPos R.hMZeroPos _ _ h
    | inr bi =>
      show complementBlock R.agreeOn R.logBaseModulus Support2.sc.n (Support2.stepFiber bi.1) bi.2 τ u = complementBlock R.agreeOn R.logBaseModulus Support2.sc.n (Support2.stepFiber bi.1) bi.2 τ u'
      unfold RefinedSetup.agreeOn
      exact complement_block_eq_of_floor_eq _ _ _ _ _ _ h
  · intro u
    cases k with
    | inl ν =>
      show shiftedStepFunction Support2.η (fun j => (Support2.ψ ν τ j : ℝ)) (Support2.start ν) u ≤ Support2.exponentBound
      unfold shiftedStepFunction
      split_ifs
      · exact hψ _ _ _
      · positivity
    | inr bi =>
      show complementBlock R.agreeOn R.logBaseModulus Support2.sc.n (Support2.stepFiber bi.1) bi.2 τ u ≤ Support2.exponentBound
      exact (complement_block_le_n _ _ _ _ _ (fun τ u => hValueNonneg _ τ u) u).trans hn
  · intro u hu
    rw [hK] at hu
    cases k with
    | inl ν =>
      show shiftedStepFunction Support2.η (fun j => (Support2.ψ ν τ j : ℝ)) (Support2.start ν) u ≤ 0
      unfold shiftedStepFunction
      split_ifs with hs
      · rcases hu with hu | hu
        · have : 0 ≤ (Support2.start ν : ℝ) * Support2.η := by positivity
          linarith
        · have e1 := Nat.lt_floor_add_one ((u - Support2.start ν * Support2.η) / Support2.η)
          rw [div_lt_iff₀ hEtaPos] at e1
          have e2 := Support2.hStartLe ν
          have hz := Support2.ψ_zero ν τ ⌊(u - Support2.start ν * Support2.η) / Support2.η⌋₊ (by linarith)
          simp [hz]
      · exact le_rfl
    | inr bi =>
      show complementBlock R.agreeOn R.logBaseModulus Support2.sc.n (Support2.stepFiber bi.1) bi.2 τ u ≤ 0
      unfold RefinedSetup.agreeOn RefinedSetup.logBaseModulus
      rw [complement_block_eq_zero_outside _ _ _ _ hEtaDivMZeroPos (Real.log_nonneg hOneLeQ)]
      rcases hu with hu | hu
      · exact Or.inl hu
      · right
        show 2 * Real.log R.q₀ ≤ u
        linarith

end ZetaTheory.RegimeChecks
