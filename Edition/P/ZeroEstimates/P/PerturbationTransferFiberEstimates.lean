/- Reading edition
Combines quantitative transfer hypotheses and growth bounds to approximate normalized
centered fibers at admissible finite points and infinity by scaled good combined points.
-/

module
public import P.ZeroEstimates.I.IntegerShiftApproximationWitness
public import P.ZeroEstimates.P.ProfileTransferCostAndHypotheses
public import P.ZeroEstimates.C.CenteredGenericFiberDistanceBound
public import P.ZeroEstimates.S.ScaledCenteredFiberApproximation
public import P.ZeroEstimates.G.GoodPointScalingAndResidueExistence
public import P.ZeroEstimates.A.AvoidingIntegersAndNonzeroReductions
public import P.ZeroEstimates.G.GaloisInvarianceOfHouse
public import P.ZeroEstimates.L.LocalToGlobalApproximationDistance
public import P.ZeroEstimates.L.LocalExpansionHeightLemmas
public import P.ZeroEstimates.C.CenteredGenericFiberApproximation
public import P.ZeroEstimates.P.PrimeWeightingSelectionAndConstruction

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ZeroEstimates.Field.Quantitative2.StepBounds6
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone LocalModels ZeroEstimates.Field ZeroEstimates.Field.Quantitative2

theorem mass_le_one {X Y Λ G M : ℝ} (hXLower2 : 0 ≤ X) (hYNonneg : 0 ≤ Y) (hX : X ^ 90 ≤ Λ) (h4 : (4 : ℝ) ^ 10 ≤ Λ)
    (hG : G ^ 20 ≤ Λ) (hM : M ^ 1280 ≤ Λ) (hTwoYLe : 2 * Y ≤ G * M ^ 64) :
    (X + Y) ^ 10 ≤ Λ := by
  have hLambdaLower3 : 0 ≤ Λ := le_trans (by positivity) h4
  rcases le_total X Y with hXY | hXY
  · have h1 : (X + Y) ^ 10 ≤ (G * M ^ 64) ^ 10 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 10
    have h2 : ((G * M ^ 64) ^ 10) ^ 2 ≤ Λ ^ 2 := by
      calc ((G * M ^ 64) ^ 10) ^ 2 = G ^ 20 * M ^ 1280 := by ring
        _ ≤ Λ * Λ := mul_le_mul hG hM (by positivity) hLambdaLower3
        _ = Λ ^ 2 := by ring
    exact h1.trans (le_of_pow_le_pow_left₀ two_ne_zero hLambdaLower3 h2)
  · have h1 : (X + Y) ^ 10 ≤ (2 * X) ^ 10 := pow_le_pow_left₀ (by positivity) (by linarith) 10
    refine h1.trans ?_
    rcases le_total X 2 with hX2 | hX2
    · exact le_trans (pow_le_pow_left₀ (by positivity) (by linarith) 10) h4
    · have h80 : (2 : ℝ) ^ 10 ≤ X ^ 80 := by
        calc (2 : ℝ) ^ 10 ≤ 2 ^ 80 := pow_le_pow_right₀ (by norm_num) (by norm_num)
          _ ≤ X ^ 80 := pow_le_pow_left₀ (by norm_num) hX2 80
      calc (2 * X) ^ 10 = 2 ^ 10 * X ^ 10 := by ring
        _ ≤ X ^ 80 * X ^ 10 := mul_le_mul_of_nonneg_right h80 (by positivity)
        _ = X ^ 90 := by ring
        _ ≤ Λ := hX

theorem error_sum_le_beta_div {T β betaScale2 e : ℝ} {c k : ℕ} (hc : 200 ≤ c) (hT : 100 ≤ T) (hβ : T ^ c ≤ β) (hScaleNonneg6 : 0 ≤ betaScale2)
    (hScaleLeBetaTSq : betaScale2 ≤ β * T ^ 2) (he0 : 0 < e) (he : e ≤ (T ^ c)⁻¹) (hk : T ^ 60 ≤ k) :
    3 * (β * (T ^ 190)⁻¹ + betaScale2 * e) + 2 * (β * T ^ 2) * T ^ 2 / k + 10 ≤ β / T ^ 9 := by
  obtain ⟨-, -, hTBound, -, hε, -, -, h1, -⟩ :=
    _root_.ZeroEstimates.ApproximationBounds5.integer_step_scale_bounds (hi := β * T ^ 2) hc hT hβ hScaleNonneg6 hScaleLeBetaTSq he0 he le_rfl hk
  have hTPos4 : (0 : ℝ) < T := by linarith
  have hOneLeT5 : (1 : ℝ) ≤ T := by linarith
  have hBetaPos : 0 < β := lt_of_lt_of_le (by positivity) hβ
  have hCardNe2 : (0 : ℝ) < k := lt_of_lt_of_le (by positivity) hk
  have hq : 2 * (β * T ^ 2) * T ^ 2 / k ≤ β / T ^ 10 := by
    rw [div_le_div_iff₀ hCardNe2 (by positivity)]
    have hTwoTPowLe : 2 * T ^ 14 ≤ T ^ 60 := by
      have : (2 : ℝ) ≤ T ^ 46 := le_trans (by linarith) (le_self_pow₀ hOneLeT5 (by norm_num))
      calc 2 * T ^ 14 ≤ T ^ 46 * T ^ 14 := mul_le_mul_of_nonneg_right this (by positivity)
        _ = T ^ 60 := by ring
    calc 2 * (β * T ^ 2) * T ^ 2 * T ^ 10 = β * (2 * T ^ 14) := by ring
      _ ≤ β * k := mul_le_mul_of_nonneg_left (hTwoTPowLe.trans hk) hBetaPos.le
  have hsplit : β / T ^ 9 = T * (β / T ^ 10) := by field_simp
  rw [hsplit]
  nlinarith [mul_le_mul_of_nonneg_right hT (by linarith : (0 : ℝ) ≤ β / T ^ 10)]

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
  {w : Setup2 L} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {c : ℕ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀]
  [Fintype σ₁] [DecidableEq σ₁] {bound12 indexType2 : Type} [Fintype bound12] [DecidableEq bound12] [Fintype indexType2] [DecidableEq indexType2]
  {N : ℕ} [NeZero N] {AlgNumbers : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (AlgNumbers γ)]

open Classical in
theorem parameter_bounds4 {c' : ℕ} (hc : 2000 * (c' + 100) ≤ c) (hBalance6 : w.HasBalancedWitness c sc g)
    (transfer16 : ProfilePerturbationData w sc g c σ₀ σ₁ bound12 indexType2 N AlgNumbers) {k : ℕ} (hk : k = ⌈sc.T ^ 60⌉₊) {cN : Fin k → ℤ}
    {D : LocalModels.Data2 w.W.M k} {R B : ℝ}
    (hI : TransferHypotheses w sc.ω sc.n sc.T (g.β * sc.T ^ 2) sc.lo (sc.τ / 4) (sc.T ^ 900)⁻¹ (sc.T ^ 190)⁻¹
      (g.β * (sc.T ^ 190)⁻¹) R B transfer16.j transfer16.τ transfer16.b k transfer16.V cN D) :
    0 ≤ transfer16.betaScale2 ∧ 0 ≤ transfer16.betaScale2 * sc.G ∧ 0 ≤ R ∧ 0 ≤ B ∧ sc.T ^ 60 ≤ (k : ℝ) ∧
    1 / 10 + ((k : ℝ) + 1) * ((sc.T ^ 190)⁻¹ + 4 * ((k : ℝ) + 1) ^ 2 * (sc.T ^ 2 + 1) / sc.ω.Λ) ≤ 1 / 2 ∧
    (((k : ℝ) + 2) * (R + transfer16.betaScale2 * sc.G + (B + transfer16.betaScale2 * sc.G) + sc.T ^ 2 + 100)) ^ 10 ≤ sc.ω.Λ ∧
    3 * (g.β * (sc.T ^ 190)⁻¹ + transfer16.betaScale2 * sc.e) + 2 * (g.β * sc.T ^ 2) * sc.T ^ 2 / k + 10 ≤
      g.β / sc.T ^ 9 := by
  obtain ⟨⟨⟨he, -⟩, -, -, hTPowLeBeta, -, hBetaUpper2, -⟩, -⟩ := hBalance6
  have hT := hI.hT
  have hTPos4 : (0 : ℝ) < sc.T := by linarith
  have hOneLeT5 : (1 : ℝ) ≤ sc.T := by linarith
  have hCGe : 200 ≤ c := by omega
  have hOneLeBeta : 1 ≤ g.β := (one_le_pow₀ hOneLeT5).trans hTPowLeBeta
  have hScaleNonneg6 : 0 ≤ transfer16.betaScale2 := g.betaPos.le.trans transfer16.betaLower
  have hG : sc.T ≤ sc.G := sc.threshold_le_half
  have hGNonneg : 0 ≤ sc.G := by linarith
  have hProdNonneg17 : 0 ≤ transfer16.betaScale2 * sc.G := mul_nonneg hScaleNonneg6 hGNonneg
  have hSizePos2 : 0 ≤ R := le_trans (by positivity) hI.hScaledSqLeR
  have hKSpec := hI.hk
  have hB0 : 0 ≤ B := (w.height_nonneg30 (hI.hfin ⟨0, by omega⟩)).trans (hI.hD _)
  have hTPowLeK : sc.T ^ 60 ≤ (k : ℝ) := by rw [hk]; exact Nat.le_ceil _
  have hKLeTPow : (k : ℝ) ≤ sc.T ^ 61 := by
    have h1 : (k : ℝ) < sc.T ^ 60 + 1 := by rw [hk]; exact Nat.ceil_lt_add_one (by positivity)
    have h2 : sc.T ^ 60 + 1 ≤ sc.T ^ 61 := by
      have : (1 : ℝ) ≤ sc.T ^ 60 := one_le_pow₀ hOneLeT5
      rw [pow_succ]; nlinarith
    linarith
  have hM1 : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le hOneLeBeta hOneLeT5
  have hBetaTPowLe : ∀ m : ℕ, m ≤ c → (g.β * sc.T) ^ m ≤ sc.ω.Λ := fun m hm =>
    (pow_le_pow_right₀ hM1 hm).trans hBetaUpper2
  have hTLeBetaT : sc.T ≤ g.β * sc.T := le_mul_of_one_le_left hTPos4.le hOneLeBeta
  have hTPowLeLambda : sc.T ^ 187 ≤ sc.ω.Λ :=
    (pow_le_pow_left₀ hTPos4.le hTLeBetaT 187).trans (hBetaTPowLe 187 (by omega))
  have he0 := sc.tPowInvPos
  have he1 : sc.e ≤ 1 := sc.power_bound.trans ((div_le_one hTPos4).mpr hOneLeT5)
  refine ⟨hScaleNonneg6, hProdNonneg17, hSizePos2, hB0, hTPowLeK, _root_.ZeroEstimates.ApproximationBounds5.accumulated_scale_error_le_half hT (Nat.cast_nonneg k) hKLeTPow hTPowLeLambda, ?_,
    error_sum_le_beta_div hCGe hT hTPowLeBeta hScaleNonneg6 transfer16.betaUpper he0 he hTPowLeK⟩
  have hTLeTSq : sc.T ≤ sc.T ^ 2 := by nlinarith
  have hXLower2 : 0 ≤ ((k : ℝ) + 2) * (R + B + sc.T + 100) := mul_nonneg (by positivity) (by linarith)
  have hSumNonneg : 0 ≤ 2 * (transfer16.betaScale2 * sc.G) + (sc.T ^ 2 - sc.T) := by linarith
  have hYNonneg : 0 ≤ ((k : ℝ) + 2) * (2 * (transfer16.betaScale2 * sc.G) + (sc.T ^ 2 - sc.T)) := mul_nonneg (by positivity) hSumNonneg
  have h4 : (4 : ℝ) ^ 10 ≤ sc.ω.Λ :=
    le_trans (pow_le_pow_left₀ (by norm_num) (by linarith) 10) (hBetaTPowLe 10 (by omega))
  have hGPowLeLambda : sc.G ^ 20 ≤ sc.ω.Λ :=
    (pow_le_pow_left₀ hGNonneg (le_div_self hGNonneg he0 he1) 20).trans sc.lambdaLe
  have hTwoYLe : 2 * (((k : ℝ) + 2) * (2 * (transfer16.betaScale2 * sc.G) + (sc.T ^ 2 - sc.T))) ≤ sc.G * (g.β * sc.T) ^ 64 := by
    have hKAddLe : (k : ℝ) + 2 ≤ 3 * sc.T ^ 61 := by
      have : (1 : ℝ) ≤ sc.T ^ 61 := one_le_pow₀ hOneLeT5
      linarith
    have hSumLeBound : 2 * (transfer16.betaScale2 * sc.G) + (sc.T ^ 2 - sc.T) ≤ 3 * g.β * sc.T ^ 2 * sc.G := by
      have h1 : transfer16.betaScale2 * sc.G ≤ g.β * sc.T ^ 2 * sc.G := mul_le_mul_of_nonneg_right transfer16.betaUpper hGNonneg
      have h2 : sc.T ^ 2 ≤ g.β * sc.T ^ 2 * sc.G := by
        have : 1 ≤ g.β * sc.G := one_le_mul_of_one_le_of_one_le hOneLeBeta (by linarith)
        nlinarith [sq_nonneg sc.T]
      nlinarith
    have hBetaTPowStep : 18 * g.β * sc.T ^ 63 ≤ (g.β * sc.T) ^ 64 := by
      have hb : g.β ≤ g.β ^ 64 := le_self_pow₀ hOneLeBeta (by norm_num)
      have ht : 18 * sc.T ^ 63 ≤ sc.T ^ 64 := by
        rw [pow_succ]; nlinarith [pow_pos hTPos4 63]
      calc 18 * g.β * sc.T ^ 63 = g.β * (18 * sc.T ^ 63) := by ring
        _ ≤ g.β ^ 64 * sc.T ^ 64 := mul_le_mul hb ht (by positivity) (by positivity)
        _ = (g.β * sc.T) ^ 64 := by ring
    calc 2 * (((k : ℝ) + 2) * (2 * (transfer16.betaScale2 * sc.G) + (sc.T ^ 2 - sc.T)))
        ≤ 2 * ((3 * sc.T ^ 61) * (3 * g.β * sc.T ^ 2 * sc.G)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hKAddLe hSumLeBound hSumNonneg (by positivity)) (by norm_num)
      _ = sc.G * (18 * g.β * sc.T ^ 63) := by ring
      _ ≤ sc.G * (g.β * sc.T) ^ 64 := mul_le_mul_of_nonneg_left hBetaTPowStep hGNonneg
  have hApplied := mass_le_one hXLower2 hYNonneg hI.hΛ h4 hGPowLeLambda (hBetaTPowLe 1280 (by omega)) hTwoYLe
  have hsum : ((k : ℝ) + 2) * (R + transfer16.betaScale2 * sc.G + (B + transfer16.betaScale2 * sc.G) + sc.T ^ 2 + 100) =
      ((k : ℝ) + 2) * (R + B + sc.T + 100) + ((k : ℝ) + 2) * (2 * (transfer16.betaScale2 * sc.G) + (sc.T ^ 2 - sc.T)) := by
    ring
  rw [hsum]
  exact hApplied

end ZeroEstimates.Field.Quantitative2.StepBounds6

namespace ZeroEstimates.Field.Quantitative2.SupportEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone LocalModels ZeroEstimates.Field ZeroEstimates.Field.Quantitative2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
  {w : Setup2 L} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {c : ℕ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀]
  [Fintype σ₁] [DecidableEq σ₁] {bound12 indexType2 : Type} [Fintype bound12] [DecidableEq bound12] [Fintype indexType2] [DecidableEq indexType2]
  {N : ℕ} [NeZero N] {AlgNumbers : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (AlgNumbers γ)]

open Classical in
theorem dist_centered_generic_le {c' : ℕ} (hc' : 1 ≤ c') (hc : 2000 * (c' + 100) ≤ c) (hBalance6 : w.HasBalancedWitness c sc g)
    (transfer16 : ProfilePerturbationData w sc g c σ₀ σ₁ bound12 indexType2 N AlgNumbers) {k : ℕ} (hk : k = ⌈sc.T ^ 60⌉₊) {cN : Fin k → ℤ}
    {D : LocalModels.Data2 w.W.M k} {R B : ℝ}
    (hI : TransferHypotheses w sc.ω sc.n sc.T (g.β * sc.T ^ 2) sc.lo (sc.τ / 4) (sc.T ^ 900)⁻¹ (sc.T ^ 190)⁻¹
      (g.β * (sc.T ^ 190)⁻¹) R B transfer16.j transfer16.τ transfer16.b k transfer16.V cN D) :
    ∀ u : 𝓞 L, (∀ v, transfer16.τ • u ≠ (cN v : 𝓞 L)) → Real.log (1 + NumberField.house (u : L)) ≤ sc.T ^ 2 →
    ∀ V₀ : SampleDomain → 𝓞 L, Loc V₀ → prob (fun o => V₀ o ≠ transfer16.V none o + u * transfer16.V (some (.inr transfer16.j)) o) ≤ sc.τ / 4 →
    ∀ x : w.W.M.F, w.IsGoodCombinedPoint sc transfer16.a (fun α => α.elim V₀ fun γ => w.galoisIntegerLift 1 (transfer16.U γ)) x →
      dist (((k : ℝ≥0))⁻¹ • (D.supportFiltration.eval2 ((((transfer16.τ • u : 𝓞 L)) : L), 1)).center2) (transfer16.betaScale2.toNNReal • x) ≤
        g.β / sc.T ^ 9 := by
  intro u hu hLogLower V₀ hVAux hFiberAux x hx
  obtain ⟨hScaleNonneg6, hProdNonneg17, hSizePos2, hB0, hTPowLeK, hScaleEstimate12, hΛ, hnum⟩ := StepBounds6.parameter_bounds4 hc hBalance6 transfer16 hk hI
  have hT := hI.hT
  have hOneLeT5 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) hT
  have hTLeTSq : sc.T ≤ sc.T ^ 2 := le_self_pow₀ hOneLeT5 (by norm_num)
  have hLambdaLower3 : 0 < sc.ω.Λ := sc.ω.lambda_pos2
  obtain ⟨hx0, hxA, hXBound18⟩ := Setup2.scaled_good_point_properties w sc transfer16.toBoundedStep hx hScaleNonneg6
  have hScaleEq : (transfer16.betaScale2.toNNReal • transfer16.a) = transfer16.b := by
    funext i m μ
    rfl
  have hMostPrimes4 : sc.ω.ForMostGoodPrimes (1 / 10) fun P => ∀ E' : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → SampleDomain → ZMod ((P : ℕ) ^ sc.n),
      w.conjugatesNearResidues P sc.n sc.τ E' (fun α => Option.elim α V₀ fun γ => transfer16.V (some γ)) →
      dist (w.reduce2 P (transfer16.betaScale2.toNNReal • x)) (w.toBase5.coneSum2 P sc.n transfer16.b E') ≤ transfer16.betaScale2 * sc.e := by
    rw [← hScaleEq]
    exact hXBound18
  have hd : (Fintype.card w.D : ℝ) ≤ k := by
    have h1 : (1 : ℝ) ≤ Fintype.card (Option (σ₀ ⊕ σ₁)) := by exact_mod_cast Fintype.card_pos
    have h2 := hI.hcard
    have h3 : sc.T ≤ sc.T ^ 60 := le_self_pow₀ hOneLeT5 (by norm_num)
    have hCardDNonneg : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
    have h4 := mul_le_mul_of_nonneg_left h1 hCardDNonneg
    linarith only [h2, h3, h4, hTPowLeK]
  have hForMostGood : ∀ v ∈ (Finset.univ : Finset (Fin k)),
      sc.ω.ForMostGoodPrimes (2 * (Fintype.card w.D : ℝ) * (2 * sc.T ^ 2 + 1) / sc.ω.Λ)
        (fun P => w.evalOrZero P 1 (transfer16.τ • u) ≠ ((cN v : ℤ) : ZMod ((P : ℕ) ^ 1))) := by
    intro v _
    have hSubNeZero : transfer16.τ • u - ((cN v : ℤ) : 𝓞 L) ≠ 0 := sub_ne_zero.mpr (hu v)
    have hH : Real.log (1 + NumberField.house (((transfer16.τ • u - ((cN v : ℤ) : 𝓞 L) : 𝓞 L)) : L)) ≤
        2 * sc.T ^ 2 := by
      have hcast : (((transfer16.τ • u - ((cN v : ℤ) : 𝓞 L) : 𝓞 L)) : L) =
          ((transfer16.τ • u : 𝓞 L) : L) + (((-cN v : ℤ)) : L) := by
        simp [sub_eq_add_neg]
      have h1 := NumberField.house_add_le (((transfer16.τ • u : 𝓞 L)) : L) (((-cN v : ℤ)) : L)
      rw [NumberField.house_intCast, HouseBounds3.house_galois_smul_integer_eq, ← hcast] at h1
      have habs : (((|-cN v| : ℤ)) : ℝ) = |(cN v : ℝ)| := by push_cast; exact abs_neg _
      rw [habs] at h1
      have hHouseNonneg := NumberField.house_nonneg (u : L)
      have hpos : 0 < 1 + NumberField.house (((transfer16.τ • u - ((cN v : ℤ) : 𝓞 L) : 𝓞 L)) : L) :=
        add_pos_of_pos_of_nonneg one_pos (NumberField.house_nonneg _)
      have ha0 := abs_nonneg (cN v : ℝ)
      calc Real.log (1 + NumberField.house (((transfer16.τ • u - ((cN v : ℤ) : 𝓞 L) : 𝓞 L)) : L))
          ≤ Real.log ((1 + NumberField.house (u : L)) * (1 + |(cN v : ℝ)|)) :=
            Real.log_le_log hpos (by nlinarith only [h1, hHouseNonneg, ha0, mul_nonneg hHouseNonneg ha0])
        _ = Real.log (1 + NumberField.house (u : L)) + Real.log (1 + |(cN v : ℝ)|) :=
            Real.log_mul (by linarith only [hHouseNonneg] : (0 : ℝ) < 1 + NumberField.house (u : L)).ne'
              (by linarith only [ha0] : (0 : ℝ) < 1 + |(cN v : ℝ)|).ne'
        _ ≤ sc.T ^ 2 + sc.T ^ 2 := add_le_add hLogLower (hI.hLogBound28 v)
        _ = 2 * sc.T ^ 2 := by ring
    refine PrimeWeights2.ForMostGoodPrimes.mono _ (gatherAt_ne_zero_for_most_primes w hI.hω hSubNeZero (by positivity) hH) le_rfl fun P hP h => ?_
    intro heq
    apply h
    rw [map_sub, heq, w.gatherAt_intCast (hI.hω (Finset.mem_coe.mpr hP)) 1 (cN v), sub_self]
  have hUnionBound := PrimeWeights2.forMostGoodPrimes_finset_conj sc.ω Finset.univ
    (fun _ => 2 * (Fintype.card w.D : ℝ) * (2 * sc.T ^ 2 + 1) / sc.ω.Λ)
    (fun v P => w.evalOrZero P 1 (transfer16.τ • u) ≠ ((cN v : ℤ) : ZMod ((P : ℕ) ^ 1))) hForMostGood
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hUnionBound
  have hSumBound : (k : ℝ) * (2 * (Fintype.card w.D : ℝ) * (2 * sc.T ^ 2 + 1) / sc.ω.Λ) ≤
      4 * ((k : ℝ) + 1) ^ 2 * (sc.T ^ 2 + 1) / sc.ω.Λ := by
    rw [mul_div_assoc']
    apply div_le_div_of_nonneg_right _ hLambdaLower3.le
    have hCardNe2 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hdk := mul_le_mul_of_nonneg_left hd (by positivity : (0 : ℝ) ≤ k * (2 * sc.T ^ 2 + 1))
    nlinarith only [hdk, hCardNe2, mul_nonneg hCardNe2 (sq_nonneg sc.T), sq_nonneg sc.T]
  have hInvLe11 : (sc.T ^ 190)⁻¹ ≤ (sc.T ^ 190)⁻¹ + 4 * ((k : ℝ) + 1) ^ 2 * (sc.T ^ 2 + 1) / sc.ω.Λ :=
    le_add_of_nonneg_right (div_nonneg (by positivity) hLambdaLower3.le)
  have hMostPrimes3 : sc.ω.ForMostGoodPrimes ((sc.T ^ 190)⁻¹ + 4 * ((k : ℝ) + 1) ^ 2 * (sc.T ^ 2 + 1) / sc.ω.Λ) fun P =>
      Function.Injective (fun v => (cN v : ZMod P)) ∧
        ∀ v, w.evalOrZero P 1 (transfer16.τ • u) ≠ ((cN v : ℤ) : ZMod ((P : ℕ) ^ 1)) :=
    PrimeWeights2.ForMostGoodPrimes.mono _ (PrimeWeights2.ForMostGoodPrimes.conj2 _ hI.hMostPrimes3 hUnionBound) (by linarith only [hSumBound]) fun P _ hP =>
      ⟨hP.1, fun v => hP.2 v (Finset.mem_univ v)⟩
  have hCover18 := fun v => PrimeWeights2.ForMostGoodPrimes.mono _ (hI.hCover18 v) hInvLe11 fun P _ hP => hP
  have hNormConst3 := dist_avg_section_le w (T := sc.T ^ 2) (scale12 := g.β * sc.T ^ 2)
    (e := transfer16.betaScale2 * sc.e) (e₁ := g.β * (sc.T ^ 190)⁻¹) (R := R + transfer16.betaScale2 * sc.G) (B := B + transfer16.betaScale2 * sc.G)
    (τ₀ := sc.τ / 4) (τ' := sc.τ) (density2 := 1 / 10) (one_le_pow₀ hOneLeT5) (fun P hP => (hI.hn P hP).trans hTLeTSq)
    transfer16.j transfer16.τ (hI.hcard.trans hTLeTSq) transfer16.b hI.hb (le_trans (by norm_num) hI.hScaleLarge) hI.hLowerBound17 hI.hsupp hI.hPrimeCondition3 hI.hint
    hI.hk hI.hEval13 hI.heq transfer16.V hI.hV hI.hω (hI.hExpNonneg3.trans hTLeTSq) hI.hExistsApproximation cN hI.hc hI.hLogBound28 u hu hLogLower hMostPrimes3 D
    hI.hg (fun v => le_add_of_le_of_nonneg (hI.hR v) hProdNonneg17) hI.hfin
    (fun v => le_add_of_le_of_nonneg (hI.hD v) hProdNonneg17) hCover18 hVAux hFiberAux (by linarith only [sc.tauPos]) hx0
    (Setup2.PathApproximation.mono w hxA (le_add_of_nonneg_left hSizePos2) (le_add_of_nonneg_left hB0) le_rfl) hMostPrimes4 hScaleEstimate12
    (by linarith only [sc.tauPos]) (le_trans (mul_le_mul_of_nonneg_left hI.hTauLeErr (by positivity)) hI.hCardErrLeHalf) hΛ
  exact hNormConst3.trans hnum

open Classical in
theorem dist_centered_one_le {c' : ℕ} (hc' : 1 ≤ c') (hc : 2000 * (c' + 100) ≤ c) (hBalance6 : w.HasBalancedWitness c sc g)
    (transfer16 : ProfilePerturbationData w sc g c σ₀ σ₁ bound12 indexType2 N AlgNumbers) {k : ℕ} (hk : k = ⌈sc.T ^ 60⌉₊) {cN : Fin k → ℤ}
    {D : LocalModels.Data2 w.W.M k} {R B : ℝ}
    (hI : TransferHypotheses w sc.ω sc.n sc.T (g.β * sc.T ^ 2) sc.lo (sc.τ / 4) (sc.T ^ 900)⁻¹ (sc.T ^ 190)⁻¹
      (g.β * (sc.T ^ 190)⁻¹) R B transfer16.j transfer16.τ transfer16.b k transfer16.V cN D) :
    ∀ x : w.W.M.F,
    w.IsGoodCombinedPoint sc (transfer16.a ∘ @Equiv.swap _ (Classical.decEq _) (none, transfer16.τ) (some (.inr transfer16.j), transfer16.τ)) transfer16.V x →
      dist (((k : ℝ≥0))⁻¹ • (D.supportFiltration.eval2 (1, 0)).center2) (transfer16.betaScale2.toNNReal • x) ≤ g.β / sc.T ^ 9 := by
  intro x hx
  obtain ⟨hScaleNonneg6, hProdNonneg17, hSizePos2, hB0, -, hScaleEstimate12, hΛ, hnum⟩ := StepBounds6.parameter_bounds4 hc hBalance6 transfer16 hk hI
  have hT := hI.hT
  have hOneLeT5 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) hT
  have hTLeTSq : sc.T ≤ sc.T ^ 2 := le_self_pow₀ hOneLeT5 (by norm_num)
  have hLambdaLower3 : 0 < sc.ω.Λ := sc.ω.lambda_pos2
  obtain ⟨hx0, hxA, hXBound18⟩ := Setup2.scaled_good_point_properties w sc (fun i => transfer16.toBoundedStep _) hx hScaleNonneg6
  have hScaleEq : (transfer16.betaScale2.toNNReal •
      (transfer16.a ∘ @Equiv.swap _ (Classical.decEq _) (none, transfer16.τ) (some (.inr transfer16.j), transfer16.τ))) =
      transfer16.b ∘ Equiv.swap (none, transfer16.τ) (some (.inr transfer16.j), transfer16.τ) := by
    have hSwapEq : @Equiv.swap (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) (Classical.decEq _) (none, transfer16.τ)
        (some (Sum.inr transfer16.j), transfer16.τ) = Equiv.swap (none, transfer16.τ) (some (Sum.inr transfer16.j), transfer16.τ) := by
      convert rfl
    rw [hSwapEq]
    funext i m μ
    rfl
  have hMostPrimes4 : sc.ω.ForMostGoodPrimes (1 / 10) fun P => ∀ E' : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → SampleDomain → ZMod ((P : ℕ) ^ sc.n),
      w.conjugatesNearResidues P sc.n (sc.τ / 4) E' transfer16.V →
      dist (w.reduce2 P (transfer16.betaScale2.toNNReal • x))
        (w.toBase5.coneSum2 P sc.n (transfer16.b ∘ Equiv.swap (none, transfer16.τ) (some (.inr transfer16.j), transfer16.τ)) E') ≤ transfer16.betaScale2 * sc.e := by
    rw [← hScaleEq]
    refine PrimeWeights2.ForMostGoodPrimes.mono _ hXBound18 le_rfl fun P _ hP E' hEMem => hP E' ⟨hEMem.1, fun α τ' => ?_⟩
    exact (hEMem.2 α τ').trans (by linarith only [sc.tauPos])
  have hInvLe11 : (sc.T ^ 190)⁻¹ ≤ (sc.T ^ 190)⁻¹ + 4 * ((k : ℝ) + 1) ^ 2 * (sc.T ^ 2 + 1) / sc.ω.Λ :=
    le_add_of_nonneg_right (div_nonneg (by positivity) hLambdaLower3.le)
  have hMostPrimes3 := PrimeWeights2.ForMostGoodPrimes.mono _ hI.hMostPrimes3 hInvLe11 fun P _ hP => hP
  have hCover18 := fun v => PrimeWeights2.ForMostGoodPrimes.mono _ (hI.hCover18 v) hInvLe11 fun P _ hP => hP
  have hNormConst3 := dist_scaled_centered_le w (T := sc.T ^ 2) (scale12 := g.β * sc.T ^ 2)
    (e := transfer16.betaScale2 * sc.e) (e₁ := g.β * (sc.T ^ 190)⁻¹) (R := R + transfer16.betaScale2 * sc.G) (B := B + transfer16.betaScale2 * sc.G)
    (density2 := 1 / 10) (one_le_pow₀ hOneLeT5) (fun P hP => (hI.hn P hP).trans hTLeTSq)
    transfer16.j transfer16.τ (hI.hcard.trans hTLeTSq) transfer16.b hI.hb (le_trans (by norm_num) hI.hScaleLarge) hI.hLowerBound17 hI.hsupp hI.hPrimeCondition3 hI.hint
    hI.hk hI.hEval13 hI.heq transfer16.V hI.hV hI.hω (hI.hExpNonneg3.trans hTLeTSq) hI.hExistsApproximation cN hI.hc hI.hLogBound28 hMostPrimes3 D
    hI.hg (fun v => le_add_of_le_of_nonneg (hI.hR v) hProdNonneg17) hI.hfin
    (fun v => le_add_of_le_of_nonneg (hI.hD v) hProdNonneg17) hCover18 hx0
    (Setup2.PathApproximation.mono w hxA (le_add_of_nonneg_left hSizePos2) (le_add_of_nonneg_left hB0) le_rfl) hMostPrimes4 hScaleEstimate12
    (by linarith only [sc.tauPos]) (le_trans (mul_le_mul_of_nonneg_left hI.hTauLeErr (by positivity)) hI.hCardErrLeHalf) hΛ
  exact hNormConst3.trans hnum

end ZeroEstimates.Field.Quantitative2.SupportEstimates
