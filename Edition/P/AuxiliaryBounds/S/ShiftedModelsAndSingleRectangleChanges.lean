/- Reading edition
Constructs comparison data from a shifted model and an order bound at infinity, and
derives single rectangle change results assuming existence of band approximants.
-/

module
public import P.AuxiliaryBounds.S.SphereCapPrimePowerModulusConditions
public import P.AuxiliaryBounds.S.SphereCapRectangleAndRowUpdates
public import P.AuxiliaryBounds.P.PairedSphereCapFiltrationConstraints
public import P.AuxiliaryBounds.C.CombinedEstimateHypotheses
public import P.AuxiliaryBounds.S.SphereCapSwapSetup
public import P.AuxiliaryBounds.S.SwapRectangleChangeLemmas
public import P.AuxiliaryBounds.S.ShiftedModelReductionInvariants
public import P.AuxiliaryBounds.S.SwapMomentBounds
public import P.AuxiliaryBounds.S.SignedDigitCancellationAndGramBounds
public import P.AuxiliaryBounds.S.SphereCapOrderBoundAtInfinity

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ZeroEstimates.Field.Quantitative2.LowerBound

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone LocalModels ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 ZeroEstimates.Field.Quantitative2.LowerBound.TwoCoordinateReindexing

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {w : Setup2 L} {c cF : ℕ} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {cardBound : ℝ} {σ : L ≃ₐ[ℚ] L} {p : Place2 L} {κ : Type}
  [Fintype κ] [DecidableEq κ] {K : PrimePowerSetup w c cF sc g cardBound σ p κ} {ν : Type} [Fintype ν] [DecidableEq ν]
  {AlgNumbers : ν → ℕ} [∀ γ, NeZero (AlgNumbers γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {tolerance2 : ℝ} {Λ : w.StructuralData sc ν AlgNumbers a tolerance2}
  {X : ∀ γ, SampleDomain → ResidueVector w.D (AlgNumbers γ)} {x y : ν} {lo hi : ℝ} {pos : κ → ν} {α₀ : κ} {lo' hi' : ℝ}
  {I : SwapHypotheses K AlgNumbers a tolerance2 Λ X x y lo hi pos α₀ lo' hi'} {automorphism : L ≃ₐ[ℚ] L} in
theorem ShiftedModelComparison.exists_comparison_of_infty_order_bound (construction3 : ShiftedModelComparison I automorphism)
    (exists_threshold_order_infty_le : ∀ q, 2 * betaScaleIndex sc g ≤ q →
      (w.res p).filtrationDefect construction3.E.cur.D.supportFiltration OnePoint.infty q ≤ construction3.E.thetaError (6 * construction3.E.hThirdOpposite * √sc.T)) :
    ∃ S : PairedCapData w sc g c (OtherIndices2 x y) (RemainingCoordinates w AlgNumbers x y) (ResidueVector w.D (AlgNumbers y)) (AlgNumbers x) (remainingModuli AlgNumbers x y) construction3.C p,
      S.D = construction3.D ∧ S.E = construction3.E ∧ S.cardBound = cardBound ∧ S.xs = construction3.shiftedPointToModel ∧ S.us = construction3.shiftedModelPoint ∧ S.u' = construction3.u' := by
  obtain ⟨B, boxBound, hBoxAux, hB, hBX, hBDef, negLower, negY, hOppB, hOppA, hOppC, hYBox, hXBox⟩ := construction3.exists_digit_expansions_with_cancellation
  obtain ⟨-, hDomain, hXD, hDegree, -, hDegreeAux, -, -⟩ := construction3.hD
  obtain ⟨-, -, hXE, hDegreeE, -, hYE, -, -⟩ := construction3.hE
  have hT : (0 : ℝ) < cardBound := lt_of_lt_of_le (by norm_num) K.cardBound_ge_hundred
  refine ⟨{
      D := construction3.D
      E := construction3.E
      X_eq := hXE.trans hXD.symm
      hYEq10 := hYE.trans hDegreeAux.symm
      hTZeroEq := hDegreeE.trans hDegree.symm
      hCoeffEq23 := construction3.hCoeffEq23
      hAuxEq5 := construction3.hAuxEq5
      hBetaEq7 := hDomain
      cardBound := cardBound
      cardBound_ge_hundred := K.cardBound_ge_hundred
      T_eq := K.T_eq
      B := B
      hB := hB
      expansion4 := boxBound
      hBX := hBX
      expansionY := hBoxAux
      matrixIs := hBDef
      xs := construction3.shiftedPointToModel
      hRel13 := construction3.controlled_approx_first_model
      us := construction3.shiftedModelPoint
      update_spec := construction3.controlled_approx_second_model
      u' := construction3.u'
      hEval23 := construction3.updated_model_satisfies_condition
      reduced_first_norm_eq_base := construction3.reduced_first_norm_eq_base
      reduced_second_norm_eq_base := construction3.reduced_second_norm_eq_base
      inner_eq_integral_mul := construction3.inner_eq_integral_mul
      norm_sq_pulled_le := construction3.norm_sq_pulled_le
      norm_sq_scaled_le := construction3.norm_sq_scaled_le
      norm_sq_updated_le := construction3.norm_sq_updated_le
      tolerance2 := cardBound ^ (-145 : ℤ)
      hErrorNonneg20 := by positivity
      hErrorBound14 := le_rfl
      abs_norm_sq_updated_sub_scaled_le := construction3.abs_norm_sq_updated_sub_scaled_le
      mass_le_one := construction3.mass_le_one
      moments_le_norm_sq_scaled := construction3.moments_le_norm_sq_scaled
      gram_pulled_le_baseMoment := construction3.gram_pulled_le_baseMoment
      gram_updated_le_baseMoment := construction3.gram_updated_le_baseMoment
      hGramLower5 := negLower
      negY := negY
      hFiltrationLe := hOppB
      hReducedOpposite := hOppA
      topOpposite := hOppC
      topNegRel := hYBox
      hReducedCancels := hXBox
      baseMoment_le := construction3.baseMoment_le
      norm_sq_partition_X_le := construction3.norm_sq_partition_X_le
      norm_sq_partition_Y_le := construction3.norm_sq_partition_Y_le
      exists_threshold_order_infty_le := exists_threshold_order_infty_le }, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem single_rectangle_change_of_band_aux (hH : BandApproximantExists L) :
    ∃ c₀ : ℕ, 1000 ≤ c₀ ∧ ∀ c : ℕ, c₀ ≤ c → ∀ cF : ℕ, c ≤ cF →
    ∀ (w : Setup2 L) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint) (cardBound : ℝ) (σ : L ≃ₐ[ℚ] L) (p : Place2 L) (κ : Type) [Fintype κ]
      [DecidableEq κ] (K : PrimePowerSetup w c cF sc g cardBound σ p κ),
    ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (AlgNumbers : ν → ℕ) [∀ γ, NeZero (AlgNumbers γ)]
      (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (tolerance2 : ℝ) (Λ : w.StructuralData sc ν AlgNumbers a tolerance2), tolerance2 ≤ (sc.T ^ 5)⁻¹ →
      ∀ hPosSpec : K.IsAdmissibleProfileFamily AlgNumbers a, (Fintype.card ν : ℝ) ≤ cardBound ^ 4 →
    ∀ X : ∀ γ, SampleDomain → ResidueVector w.D (AlgNumbers γ), Uniform2 (fun o γ => X γ o) → norm2 (Λ.point2 X) ^ 2 ≤ cardBound ^ 6 →
    ∀ (x y : ν) (lo hi : ℝ), x ≠ y → σ ≠ 1 → g.β ≤ lo → lo ≤ hi → hi ≤ g.β * cardBound ^ 2 →
      K.IsAdmissibleModulus4 (AlgNumbers x) → K.IsAdmissibleModulus4 (AlgNumbers y) → (AlgNumbers y : ℝ) * K.Γ ≤ AlgNumbers x →
    ∀ (pos : κ → ν), Function.Injective pos → (∀ α, K.IsAdmissibleModulus4 (AlgNumbers (pos α))) → ∀ α₀ : κ, pos α₀ = x →
      y ∉ Set.range pos →
    ∀ (lo' hi' : ℝ), (∀ m μ, (interiorBandProfile g (K.iA α₀) (residuePrimePower p) m μ : ℝ) ≠ 0 → lo' ≤ μ ∧ μ ≤ hi') →
      singleRectangleChange (g := g) a x y σ lo hi → hi ≤ Real.exp (-g.η) * lo' → hi' ≤ hi * residuePrimePower p →
      hi * residuePrimePower p ≤ (underlyingPrime p : ℝ) ^ residueDegree3 p * lo / 2 →
    ∃ (σ₀ : Type) (_ : Fintype σ₀) (_ : DecidableEq σ₀) (Nodes : Type) (_ : Fintype Nodes) (_ : DecidableEq Nodes)
      (Grid : Type) (_ : Fintype Grid) (_ : DecidableEq Grid) (N : ℕ) (_ : NeZero N) (moduli3 : σ₀ ⊕ Unit → ℕ)
      (_ : ∀ γ, NeZero (moduli3 γ)) (C : Type) (_ : Fintype C) (_ : DecidableEq C)
      (S : PairedCapData w sc g c σ₀ Nodes Grid N moduli3 C p),
      S.cardBound = cardBound ∧ Fintype.card C = (underlyingPrime p) ^ residueDegree3 p ∧
      S.Φ S.D.c₀ = w.restrictValue p (Λ.point2 X) ∧
      S.u S.D.c₀ = w.restrictValue p (K.U.sumAdmissibleExtensions (fun α => AlgNumbers (pos α)) (K.extension_of_admissible_moduli fun α => hPosSpec.2 (pos α))
        fun α => X (pos α)) ∧
      w.restrictValue p S.u' = w.restrictValue p (K.U.sumAdmissibleExtensions (fun α => AlgNumbers (Function.update pos α₀ y α))
        (K.extension_of_admissible_moduli fun α => hPosSpec.2 _) fun α => X (Function.update pos α₀ y α)) ∧
      S.D.frame4.τ = σ ∧ S.E.frame4.τ = σ ∧ S.D.lo = lo ∧ S.D.hi = hi ∧ S.E.frame4.betaScale2 = lo ∧
      S.E.lo = Real.exp g.η * hi ∧ S.E.hi = hi' := by
  obtain ⟨c₁, hc₁, hC⟩ := rectangle_change_of_swap hH
  obtain ⟨c₂, -, hO⟩ := ShiftedModelComparison.exists_threshold_order_infty_le hH
  refine ⟨max c₁ c₂, le_max_of_le_left hc₁, ?_⟩
  intro c hc cF hcF w sc g cardBound σ p κ _ _ K ν _ _ AlgNumbers _ a tolerance2 Λ hDecayBound hPosSpec hcard X hX hCoeffBound15 x y lo hi hxy hσ hlo hLoLeHi3 hhi
    hSx hSum7 hQ pos hpos hNValid α₀ hα₀ hy lo' hi' hSubset36 hInputCondition h1 h2 h3
  have I : SwapHypotheses K AlgNumbers a tolerance2 Λ X x y lo hi pos α₀ lo' hi' :=
    ⟨hDecayBound, hPosSpec, hcard, hX, hCoeffBound15, hxy, hσ, hlo, hLoLeHi3, hhi, hSx, hSum7, hQ, hpos, hNValid, hα₀, hy, hSubset36⟩
  obtain ⟨construction3, hSigmaEq9, hDEq9, hELoLe, hLoEq3⟩ :=
    hC c (le_of_max_le_left hc) cF hcF w sc g cardBound σ p κ K ν AlgNumbers a tolerance2 Λ X x y lo hi pos α₀ lo' hi' I hInputCondition h1 h2 h3
  obtain ⟨S, hSumHeightLe, hSE, hST, hPhiEq16, hUEq7, hTEq9⟩ := construction3.exists_comparison_of_infty_order_bound
    (hO c (le_of_max_le_right hc) cF hcF w sc g cardBound σ p κ K ν AlgNumbers a tolerance2 Λ X x y lo hi pos α₀ lo' hi' I _ construction3)
  refine ⟨_, inferInstance, inferInstance, _, inferInstance, inferInstance, _, inferInstance, inferInstance, _,
    inferInstance, _, inferInstance, construction3.C, inferInstance, inferInstance, S, hST, construction3.hCardC3, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ⟩
  · simp only [PairedCapData.Φ, hPhiEq16, hSumHeightLe, construction3.first_model_base_eq_pointToModel]
  · simp only [PairedCapData.u, hUEq7, hSumHeightLe, construction3.second_model_base_eq_selected]
  · rw [hTEq9, construction3.updated_model_eq_reselected]
  · rw [hSumHeightLe]; exact construction3.hD.1
  · rw [hSE]; exact construction3.hE.1
  · rw [hSumHeightLe]; exact hSigmaEq9
  · rw [hSumHeightLe]; exact hDEq9
  · rw [hSE]; exact construction3.hE.2.1
  · rw [hSE]; exact hELoLe
  · rw [hSE]; exact hLoEq3

theorem single_rectangle_change_of_band (hH : BandApproximantExists L) :
    ∃ c₀ : ℕ, 1000 ≤ c₀ ∧ ∀ c : ℕ, c₀ ≤ c → ∀ cF : ℕ, c ≤ cF →
    ∀ (w : Setup2 L) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint) (cardBound : ℝ) (σ : L ≃ₐ[ℚ] L) (p : Place2 L) (κ : Type) [Fintype κ]
      [DecidableEq κ] (K : PrimePowerSetup w c cF sc g cardBound σ p κ),
    ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (AlgNumbers : ν → ℕ) [∀ γ, NeZero (AlgNumbers γ)]
      (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (tolerance2 : ℝ) (Λ : w.StructuralData sc ν AlgNumbers a tolerance2), tolerance2 ≤ (sc.T ^ 5)⁻¹ →
      ∀ hPosSpec : K.IsAdmissibleProfileFamily AlgNumbers a, (Fintype.card ν : ℝ) ≤ cardBound ^ 4 →
    ∀ X : ∀ γ, SampleDomain → ResidueVector w.D (AlgNumbers γ), Uniform2 (fun o γ => X γ o) → norm2 (Λ.point2 X) ^ 2 ≤ cardBound ^ 6 →
    ∀ (x y : ν) (lo hi : ℝ), x ≠ y → σ ≠ 1 → g.β ≤ lo → lo ≤ hi → hi ≤ g.β * cardBound ^ 2 →
      K.IsAdmissibleModulus4 (AlgNumbers x) → K.IsAdmissibleModulus4 (AlgNumbers y) → (AlgNumbers y : ℝ) * K.Γ ≤ AlgNumbers x →
    ∀ (pos : κ → ν), Function.Injective pos → (∀ α, K.IsAdmissibleModulus4 (AlgNumbers (pos α))) → ∀ α₀ : κ, pos α₀ = x →
      y ∉ Set.range pos →
    ∀ (lo' hi' : ℝ), (∀ m μ, (interiorBandProfile g (K.iA α₀) (residuePrimePower p) m μ : ℝ) ≠ 0 → lo' ≤ μ ∧ μ ≤ hi') →
      singleRectangleChange (g := g) a x y 1 lo hi → lo ≤ lo' → residuePrimePower p * hi ≤ (underlyingPrime p : ℝ) ^ residueDegree3 p * lo / 2 →
      hi' ≤ Real.exp (-g.η) * lo * residuePrimePower p →
    ∃ (σ₀ : Type) (_ : Fintype σ₀) (_ : DecidableEq σ₀) (Nodes : Type) (_ : Fintype Nodes) (_ : DecidableEq Nodes)
      (Grid : Type) (_ : Fintype Grid) (_ : DecidableEq Grid) (N : ℕ) (_ : NeZero N) (moduli3 : σ₀ ⊕ Unit → ℕ)
      (_ : ∀ γ, NeZero (moduli3 γ)) (C : Type) (_ : Fintype C) (_ : DecidableEq C)
      (S : PairedCapData w sc g c σ₀ Nodes Grid N moduli3 C p),
      S.cardBound = cardBound ∧ Fintype.card C = (underlyingPrime p) ^ residueDegree3 p ∧
      S.Φ S.D.c₀ = w.restrictValue p (Λ.point2 X) ∧
      S.u S.D.c₀ = w.restrictValue p (K.U.sumAdmissibleExtensions (fun α => AlgNumbers (pos α)) (K.extension_of_admissible_moduli fun α => hPosSpec.2 (pos α))
        fun α => X (pos α)) ∧
      w.restrictValue p S.u' = w.restrictValue p (K.U.sumAdmissibleExtensions (fun α => AlgNumbers (Function.update pos α₀ y α))
        (K.extension_of_admissible_moduli fun α => hPosSpec.2 _) fun α => X (Function.update pos α₀ y α)) ∧
      S.D.frame4.τ = 1 ∧ S.E.frame4.τ = σ ∧ S.D.lo = lo ∧ S.D.hi = hi ∧ S.E.frame4.betaScale2 = lo ∧ S.E.lo = lo' ∧
      S.E.hi = hi' ∧ ∀ a : 𝓞 L, p.1.ι (S.E.frame4.τ • a) ^ ((p.1.P : ℕ) ^ (residueDegree3 p - 1)) = p.1.ι a := by
  obtain ⟨c₁, hc₁, hC⟩ := rectangle_change_of_swap_variant hH
  obtain ⟨c₂, -, hO⟩ := ShiftedModelComparison.exists_threshold_order_infty_le hH
  refine ⟨max c₁ c₂, le_max_of_le_left hc₁, ?_⟩
  intro c hc cF hcF w sc g cardBound σ p κ _ _ K ν _ _ AlgNumbers _ a tolerance2 Λ hDecayBound hPosSpec hcard X hX hCoeffBound15 x y lo hi hxy hσ hlo hLoLeHi3 hhi
    hSx hSum7 hQ pos hpos hNValid α₀ hα₀ hy lo' hi' hSubset36 hInputCondition h1 h2 h3
  have I : SwapHypotheses K AlgNumbers a tolerance2 Λ X x y lo hi pos α₀ lo' hi' :=
    ⟨hDecayBound, hPosSpec, hcard, hX, hCoeffBound15, hxy, hσ, hlo, hLoLeHi3, hhi, hSx, hSum7, hQ, hpos, hNValid, hα₀, hy, hSubset36⟩
  obtain ⟨construction3, hSigmaEq9, hDEq9, hELoLe, hLoEq3⟩ :=
    hC c (le_of_max_le_left hc) cF hcF w sc g cardBound σ p κ K ν AlgNumbers a tolerance2 Λ X x y lo hi pos α₀ lo' hi' I hInputCondition h1 h2 h3
  obtain ⟨S, hSumHeightLe, hSE, hST, hPhiEq16, hUEq7, hTEq9⟩ := construction3.exists_comparison_of_infty_order_bound
    (hO c (le_of_max_le_right hc) cF hcF w sc g cardBound σ p κ K ν AlgNumbers a tolerance2 Λ X x y lo hi pos α₀ lo' hi' I _ construction3)
  refine ⟨_, inferInstance, inferInstance, _, inferInstance, inferInstance, _, inferInstance, inferInstance, _,
    inferInstance, _, inferInstance, construction3.C, inferInstance, inferInstance, S, hST, construction3.hCardC3, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · simp only [PairedCapData.Φ, hPhiEq16, hSumHeightLe, construction3.first_model_base_eq_pointToModel]
  · simp only [PairedCapData.u, hUEq7, hSumHeightLe, construction3.second_model_base_eq_selected]
  · rw [hTEq9, construction3.updated_model_eq_reselected]
  · rw [hSumHeightLe]; exact construction3.hD.1
  · rw [hSE]; exact construction3.hE.1
  · rw [hSumHeightLe]; exact hSigmaEq9
  · rw [hSumHeightLe]; exact hDEq9
  · rw [hSE]; exact construction3.hE.2.1
  · rw [hSE]; exact hELoLe
  · rw [hSE]; exact hLoEq3
  · intro b
    rw [hSE, construction3.hE.1]
    exact (residue_eq_frobenius_pow_pred p K.frob b).symm

end ZeroEstimates.Field.Quantitative2.LowerBound
