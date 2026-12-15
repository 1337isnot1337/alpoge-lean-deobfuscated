/- Reading edition
Shows grid pieces are disjoint, computes band indicator profiles, verifies zero is
admissible, and constructs perturbation data from swap hypotheses with ordered window
endpoints.
-/

module
public import P.AuxiliaryBounds.S.SphereCapSwapSetup
public import P.AuxiliaryBounds.R.ResidueRepresentativesAndFrobenius
public import P.AuxiliaryBounds.R.ResidueDegreeLowerBound
public import P.AuxiliaryBounds.I.IndicatorProfileValues

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ZeroEstimates.Field.Quantitative2.LowerBound.PrimePowerSetupBounds.SwapConstruction

open ZeroEstimates

theorem pieces_disjoint (g : ExtendedGridPoint) {i j : ℕ} (hij : i < j) {μ : ℝ} (hi : μ ∈ g.windowBand i) (hj : μ ∈ g.windowBand j) :
    False := by
  have h1 := hi.2
  have h2 := hj.1
  have hij' : i + 1 ≤ j := hij
  have hc : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij'
  have hle : ((i : ℝ) + 1) * g.η ≤ (j : ℝ) * g.η := mul_le_mul_of_nonneg_right hc g.eta_pos.le
  have he := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle) g.beta_pos.le
  linarith

theorem indicator_piece_eq_ite (g : ExtendedGridPoint) {j : ℕ} {μ : ℝ} (hμ : μ ∈ g.windowBand j) (i : ℕ) :
    (g.windowBand i).indicator (1 : ℝ → ℝ≥0) μ = if i = j then 1 else 0 := by
  split_ifs with h
  · subst h
    simp [hμ]
  · rw [Set.indicator_of_notMem]
    intro hi
    rcases lt_or_gt_of_ne h with h' | h'
    · exact pieces_disjoint g h' hi hμ
    · exact pieces_disjoint g h' hμ hi

theorem band_indicator_apply_of_mem (g : ExtendedGridPoint) (i₀ i₁ m : ℕ) {j : ℕ} {μ : ℝ} (hμ : μ ∈ g.windowBand j) :
    g.bandIndicatorProfile i₀ i₁ m μ = if m = 0 ∧ j ∈ Finset.Ico i₀ i₁ then 1 else 0 := by
  unfold ExtendedGridPoint.bandIndicatorProfile
  by_cases hm : m = 0
  · simp [hm, indicator_piece_eq_ite g hμ]
  · simp [hm]

theorem is_band_constant_band_indicator_profile2 (g : ExtendedGridPoint) {i₀ i₁ : ℕ} (h : i₁ ≤ g.K) : g.IsBandConstant (g.bandIndicatorProfile i₀ i₁) := by
  refine ⟨fun m i _ μ hμ μ' hμ' => ?_, fun m μ hμ => ?_⟩
  · rw [band_indicator_apply_of_mem g i₀ i₁ m hμ, band_indicator_apply_of_mem g i₀ i₁ m hμ']
  · unfold ExtendedGridPoint.bandIndicatorProfile
    split_ifs
    · apply Finset.sum_eq_zero
      intro i hi
      rw [Finset.mem_Ico] at hi
      exact Set.indicator_of_notMem (hμ i (by omega)) _
    · rfl

theorem zero_profile_admissible (g : ExtendedGridPoint) (n : ℕ) :
    IsDecreasingProfile n (0 : ℕ → ℝ → ℝ≥0) ∧ g.IsBandConstant (0 : ℕ → ℝ → ℝ≥0) ∧ ∀ m μ, (0 : ℕ → ℝ → ℝ≥0) m μ ≤ 1 :=
  ⟨⟨fun _ => measurable_zero, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩,
    ⟨fun _ _ _ _ _ _ _ => rfl, fun _ _ _ => rfl⟩, fun _ _ => zero_le_one⟩

end ZeroEstimates.Field.Quantitative2.LowerBound.PrimePowerSetupBounds.SwapConstruction

namespace ZeroEstimates.Field.Quantitative2.LowerBound.PrimePowerSetupBounds

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone LocalModels ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 ZeroEstimates.Field.Quantitative2.LowerBound ZeroEstimates.Field.Quantitative2.LowerBound.TwoCoordinateReindexing

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : Setup2 L} {c cF : ℕ} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {cardBound : ℝ} {σ : L ≃ₐ[ℚ] L} {p : Place2 L} {κ : Type}
  [Fintype κ] [DecidableEq κ]

variable {ν : Type} [Fintype ν] [DecidableEq ν] {AlgNumbers : ν → ℕ} [∀ γ, NeZero (AlgNumbers γ)]
  {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {tolerance2 : ℝ} {Λ : w.StructuralData sc ν AlgNumbers a tolerance2} {X : ∀ γ, SampleDomain → ResidueVector w.D (AlgNumbers γ)}
  {x y : ν} {lo hi : ℝ} {pos : κ → ν} {α₀ : κ} {lo' hi' : ℝ}

theorem exists_perturbation_data_of_swap (K : PrimePowerSetup w c cF sc g cardBound σ p κ) (hc : c ≤ cF) (hc₂ : 2 ≤ c)
    (I : SwapHypotheses K AlgNumbers a tolerance2 Λ X x y lo hi pos α₀ lo' hi') (hlo : lo ≤ lo') :
    ∃ frame4 : ProfilePerturbationData w sc g c (OtherIndices2 x y) Unit (RemainingCoordinates w AlgNumbers x y) (ResidueVector w.D (AlgNumbers y)) (AlgNumbers x) (remainingModuli AlgNumbers x y),
      MatchesReindexedFamily x y I.hxy X (Setup2.extendProfile pos σ (slotProfiles K)) σ lo frame4 ∧ frame4.IntervalBounds2 lo' hi' := by
  classical
  have hx : ∀ m μ, Setup2.extendProfile pos σ (slotProfiles K) (x, σ) m μ = interiorBandProfile g (K.iA α₀) (residuePrimePower p) m μ := by
    intro m μ
    simp only [Setup2.extendProfile]
    rw [if_pos trivial, ← I.hPosEqX, I.hPosInjective.extend_apply]
  have hy : ∀ τ m μ, Setup2.extendProfile pos σ (slotProfiles K) (y, τ) m μ = 0 := by
    intro τ m μ
    simp only [Setup2.extendProfile]
    split_ifs
    · rw [Function.extend_apply' _ _ _ (fun ⟨α, hα⟩ => I.hYNotInRange ⟨α, hα⟩)]
      rfl
    · rfl
  have hoff : ∀ γ τ, τ ≠ σ → Setup2.extendProfile pos σ (slotProfiles K) (γ, τ) = 0 := by
    intro γ τ h
    simp only [Setup2.extendProfile]
    rw [if_neg h]
  have hx1 : ∀ m μ, 1 ≤ m → interiorBandProfile g (K.iA α₀) (residuePrimePower p) m μ = 0 := by
    intro m μ hm
    simp [interiorBandProfile, ExtendedGridPoint.bandIndicatorProfile, show m ≠ 0 by omega]
  have hOneLeBound : 1 ≤ cardBound := by linarith [K.cardBound_ge_hundred]
  have hOneLeT : 1 ≤ sc.T := by rw [K.T_eq]; exact one_le_pow₀ hOneLeBound
  have hTPowLeBeta : sc.T ^ c ≤ g.β := K.hGood14.1.2.2.2.1
  have hOneLeBeta : 1 ≤ g.β := (one_le_pow₀ hOneLeT).trans hTPowLeBeta
  have hΓ : sc.T ^ c ≤ (K.Γ : ℝ) := by
    have h1 : g.β ≤ g.β * cardBound := le_mul_of_one_le_right (by linarith) hOneLeBound
    have h2 : 1 ≤ g.β * cardBound := hOneLeBeta.trans h1
    have h3 : g.β * cardBound ≤ (g.β * cardBound) ^ 3 := le_self_pow₀ h2 (by norm_num)
    linarith [K.cube_le_gamma]
  have hQ : (AlgNumbers y : ℝ) * sc.T ^ c ≤ AlgNumbers x :=
    (mul_le_mul_of_nonneg_left hΓ (Nat.cast_nonneg _)).trans I.ratio
  have hLoLe : lo ≤ g.β * sc.T ^ 2 := by
    have hBoundLeT : cardBound ≤ sc.T := by rw [K.T_eq]; exact le_self_pow₀ hOneLeBound (by norm_num)
    have h2 : cardBound ^ 2 ≤ sc.T ^ 2 := pow_le_pow_left₀ (by linarith) hBoundLeT 2
    calc lo ≤ hi := I.lo_le
      _ ≤ g.β * cardBound ^ 2 := I.upperScaleNN_le_two_mul2
      _ ≤ g.β * sc.T ^ 2 := mul_le_mul_of_nonneg_left h2 (by linarith)
  have hν : (Fintype.card ν : ℝ) ≤ cardBound ^ 4 + 2 := by linarith [I.card]
  have hN : K.U.IsAdmissibleExtension (fun α => AlgNumbers (pos α)) := K.extension_of_admissible_moduli fun α => K.admissible_of_strong_modulus (I.pos_mem α)
  have hAlphaProp : ∀ α, IsDecreasingProfile sc.n (interiorBandProfile g (K.iA α) (residuePrimePower p)) ∧ g.IsBandConstant (interiorBandProfile g (K.iA α) (residuePrimePower p)) ∧
      ∀ m μ, interiorBandProfile g (K.iA α) (residuePrimePower p) m μ ≤ 1 := by
    intro α
    have J := K.U.familyOfModulus α (AlgNumbers (pos α)) (hN α).2.1 (hN α).2.2
    refine ⟨?_, SwapConstruction.is_band_constant_band_indicator_profile2 g (K.hIndexLeK α), J.le_one⟩
    have hs := J.toBoundedStep
    rw [K.scaleAgreement.2.1] at hs
    exact hs
  have hZeroOr : ∀ γ τ, Setup2.extendProfile pos σ (slotProfiles K) (γ, τ) = 0 ∨
      ∃ α, Setup2.extendProfile pos σ (slotProfiles K) (γ, τ) = interiorBandProfile g (K.iA α) (residuePrimePower p) := by
    intro γ τ
    by_cases hτ : τ = σ
    · by_cases hγ : ∃ α, pos α = γ
      · obtain ⟨α, rfl⟩ := hγ
        refine Or.inr ⟨α, ?_⟩
        simp only [Setup2.extendProfile]
        rw [if_pos hτ, I.hPosInjective.extend_apply]
      · refine Or.inl ?_
        simp only [Setup2.extendProfile]
        rw [if_pos hτ, Function.extend_apply' _ _ _ hγ]
        rfl
    · exact Or.inl (hoff γ τ hτ)
  have hKProp : K.IsAdmissibleProfileFamily AlgNumbers (Setup2.extendProfile pos σ (slotProfiles K)) := by
    refine ⟨fun i => ?_, I.ok.2⟩
    obtain ⟨γ, τ⟩ := i
    rcases hZeroOr γ τ with h | ⟨α, h⟩
    · rw [h]
      exact SwapConstruction.zero_profile_admissible g sc.n
    · rw [h]
      exact hAlphaProp α
  have hint : ∀ m μ, Setup2.extendProfile pos σ (slotProfiles K) (y, σ) m μ ≤ Setup2.extendProfile pos σ (slotProfiles K) (x, σ) m μ ∧
      Setup2.extendProfile pos σ (slotProfiles K) (x, σ) (m + 1) μ ≤ Setup2.extendProfile pos σ (slotProfiles K) (y, σ) m μ := by
    intro m μ
    simp only [hy, hx]
    rw [hx1 (m + 1) μ (by omega)]
    exact ⟨bot_le, le_rfl⟩
  have hDiffNeImp : ∀ m μ, (Setup2.extendProfile pos σ (slotProfiles K) (x, σ) m μ : ℝ) - Setup2.extendProfile pos σ (slotProfiles K) (y, σ) m μ ≠ 0 →
      g.β / sc.T ^ 2 ≤ lo * ((Setup2.extendProfile pos σ (slotProfiles K) (x, σ) m μ : ℝ) -
        Setup2.extendProfile pos σ (slotProfiles K) (y, σ) m μ) ∧
      lo * ((Setup2.extendProfile pos σ (slotProfiles K) (x, σ) m μ : ℝ) - Setup2.extendProfile pos σ (slotProfiles K) (y, σ) m μ) ≤ μ := by
    intro m μ h
    simp only [hy, hx, NNReal.coe_zero, sub_zero] at h ⊢
    rcases SwapMoments.profile_eq_zero_or_one g (K.iA α₀) (residuePrimePower p) m μ with h0 | h1
    · exact absurd (by rw [h0]; rfl) h
    · have hw := I.support_mem m μ h
      rw [h1, NNReal.coe_one, mul_one]
      refine ⟨?_, hlo.trans hw.1⟩
      have hd : g.β / sc.T ^ 2 ≤ g.β := div_le_self (by linarith) (one_le_pow₀ hOneLeT)
      linarith [I.halfLeLo]
  have heq : ∀ τ', τ' ≠ σ → Setup2.extendProfile pos σ (slotProfiles K) (x, τ') = Setup2.extendProfile pos σ (slotProfiles K) (y, τ') :=
    fun τ' h => by rw [hoff x τ' h, hoff y τ' h]
  obtain ⟨frame4, hSpec⟩ := TwoCoordinateReindexing.exists_merge_witness K hc hc₂ hKProp hν I.exists_uniform_multiplier_of_lifts I.hxy hQ σ I.halfLeLo hLoLe hint hDiffNeImp heq
  refine ⟨frame4, hSpec, ?_⟩
  intro m μ h
  obtain ⟨hτ, -, -, -, -, -, -, ha⟩ := hSpec
  rw [ha, ha] at h
  have e1 : optionOtherIndicesEquiv x y I.hxy none = x := rfl
  have e2 : optionOtherIndicesEquiv x y I.hxy (some (.inr frame4.j)) = y := rfl
  rw [e1, e2, hτ, hy, hx, NNReal.coe_zero, sub_zero] at h
  exact I.support_mem m μ h

theorem swap_lo_le_hi (K : PrimePowerSetup w c cF sc g cardBound σ p κ) (I : SwapHypotheses K AlgNumbers a tolerance2 Λ X x y lo hi pos α₀ lo' hi') :
    lo' ≤ hi' := by
  have hf1 : residueDegree3 p ≠ 1 := fun h => I.hσ ((residueDegree_eq_one_iff_frob_eq_one p K.frob).1 h)
  have hf2 : 2 ≤ residueDegree3 p := by
    have := ResidueDegreeBounds.one_le_residue_degree p
    omega
  have hP2 : (2 : ℝ) ≤ underlyingPrime p := by exact_mod_cast p.1.P.2.two_le
  have hQ : (underlyingPrime p : ℝ) ≤ residuePrimePower p := by
    unfold residuePrimePower
    exact le_self_pow₀ (by linarith) (by omega)
  obtain ⟨hm, -, -, -⟩ := interior_band_profile_bounds g (K.iA α₀) (show 1 ≤ residuePrimePower p by linarith)
  have hpos : 0 < totalWeight5 1 (interiorBandProfile g (K.iA α₀) (residuePrimePower p)) := by
    have hl : Real.log 2 ≤ Real.log (residuePrimePower p) := Real.log_le_log (by norm_num) (by linarith)
    have h2 := Real.log_two_gt_d9
    have h3 := g.etaLe2
    linarith
  obtain ⟨μ, hμ⟩ : ∃ μ, (interiorBandProfile g (K.iA α₀) (residuePrimePower p) 0 μ : ℝ) ≠ 0 := by
    by_contra h0
    push_neg at h0
    have hZeroAt : totalWeight5 1 (interiorBandProfile g (K.iA α₀) (residuePrimePower p)) = 0 := by simp [totalWeight5, h0]
    linarith
  exact (I.support_mem 0 μ hμ).1.trans (I.support_mem 0 μ hμ).2

end ZeroEstimates.Field.Quantitative2.LowerBound.PrimePowerSetupBounds
