/- Reading edition
Shows how approximation parameters add when finitely many graded families are stacked, how
reweighting and pullback along a balanced map affect them, and derives parameters for a
place-indexed family.
-/

module

public import P.Zeta.F.FilterModuliAndGradedFamilies
public import P.Zeta.P.ProjectiveNodeLevels
public import P.Zeta.P.PathApproximationStability
public import P.ZeroEstimates.R.RationalApproximationOfBoxSums
public import P.ZeroEstimates.M.ModularCouplingsAndConeDistanceFormula
public import P.PrimeCoordinates.B.BoxAverageEnergyTransfer
public import P.PrimeCoordinates.F.FiltrationBoundsAndGaussianTruncation
public import P.PrimeCoordinates.R.RepresentsWithOppositeAlgebra

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Filter.StackedFamilies

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.Filter

private theorem stack_approx_params {w : ZeroEstimates.Setup2} {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type}
    [∀ α, Fintype (Γ α)] {S δ : ℝ} (hS : 100 ≤ S) (hInvSLeDelta : 1 / S ≤ δ) (hδ₁ : δ ≤ 1) (ω : PrimeWeights2)
    (hΛ : S ^ 70 ≤ ω.Λ) (hN : (Fintype.card σ : ℝ) ≤ S) {F : ∀ α, StructuralData w (Γ α)} {R D o : ℝ}
    (hRS : R ≤ S) (hDLeS3 : D ≤ S) (h : ∀ α, TransferCertificate.HasUniformPathApproximation (F α) R D o) :
    TransferCertificate.HasUniformPathApproximation (StructuralData.stack F) (Fintype.card σ * R + δ)
      (Fintype.card σ * D + 2 * 10 ^ 5 * Fintype.card σ * (Fintype.card σ * R + 1) * Real.log S)
      (Fintype.card σ * o + δ) := by
  intro X hX
  have hColNondeg : ∀ α, Uniform2 fun o => X o α := fun α =>
    ((nondegenerate_family_iff (E := fun α o => X o α)).1 hX).1 α
  have h' : ∀ α, ∃ v, IsRat w.d v R D ∧ dist v ((F α).Y fun o => X o α) ≤ o := fun α => h α _ (hColNondeg α)
  choose u hu hdu using h'
  obtain ⟨v, hVSpec, hVDist, -⟩ := exists_rational_finset_sum w.additionLawsExistIff ω hS hInvSLeDelta hδ₁ Finset.univ
    (by rw [Finset.card_univ]; exact hN) (u := u) (R := fun _ => R) (B := fun _ => D)
    (fun i _ => hu i) (fun _ _ => hRS) (fun _ _ => hDLeS3) hΛ
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hVSpec hVDist
  refine ⟨v, hVSpec, ?_⟩
  have hsum : dist (coneSum Finset.univ u) (coneSum Finset.univ fun α => (F α).Y fun o => X o α) ≤
      Fintype.card σ * o := by
    refine (dist_finset_box_sum_le_sum_dist _ _ _).trans ?_
    calc ∑ α, dist (u α) ((F α).Y fun o => X o α) ≤ ∑ _α : σ, o := Finset.sum_le_sum fun α _ => hdu α
      _ = Fintype.card σ * o := by simp
  have hTriangle := dist_triangle v (coneSum Finset.univ u) (coneSum Finset.univ fun α => (F α).Y fun o => X o α)
  show dist v (coneSum Finset.univ fun α => (F α).Y fun o => X o α) ≤ Fintype.card σ * o + δ
  linarith

private theorem smul_comap_stack_params {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {σ Γ : Type} [Fintype σ] [DecidableEq σ]
    [Fintype Γ] {Q : σ → ℕ} [∀ α, NeZero (Q α)] {st : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.VanishingWeights sc (Q α) (st α))
    (wt : σ → ℝ≥0) (K : ℝ) (hK : 1 ≤ K) (hN : (Fintype.card σ : ℝ) ≤ K) (hwt : ∀ α, (wt α : ℝ) ≤ K)
    (c : ℝ≥0) (hc : (c : ℝ) ≤ 4) (g : Γ → ∀ α, ZMod (Q α)) (hg : isBalancedMap g)
    (hG : 10 ^ 12 ≤ sc.G) (hKG : 100 * K ^ 3 ≤ sc.G) (hΛ : sc.G ^ 2240 ≤ sc.ω.Λ) :
    TransferCertificate.HasUniformPathApproximation (StructuralData.smul c (TransferCertificate.comap2 g hg (StructuralData.stack fun α => StructuralData.smul (wt α) (J α).toRationalApproximantFamily.toStructuralData)))
      (sc.G ^ 2) (sc.G ^ 20) (9 * K ^ 2 * (sc.e + (sc.G ^ 2)⁻¹)) := by
  set G := sc.G with hGEq2
  set δ : ℝ := (G ^ 2)⁻¹ with hDeltaDef
  have hOneLeG5 : 1 ≤ G := by linarith
  have hGPos : 0 < G := by linarith
  have hCardNonneg : 0 ≤ (Fintype.card σ : ℝ) := Nat.cast_nonneg _
  have he0 : 0 < sc.e := sc.tPowInvPos
  have hDeltaPos : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hOneLeG5)
  have hLogG16Nonneg : 0 ≤ Real.log (G ^ 16) := Real.log_nonneg (one_le_pow₀ hOneLeG5)
  have hL : Real.log (G ^ 16) ≤ 16 * G := by
    rw [Real.log_pow]; push_cast; linarith [Real.log_le_sub_one_of_pos hGPos]
  have hKSqLeCube : K ^ 2 ≤ K ^ 3 := by nlinarith
  have hK2 : 100 * K ^ 2 ≤ G := by linarith
  have hKLeG : K ≤ G := by nlinarith
  have hGPowMono : ∀ a b : ℕ, a ≤ b → G ^ a ≤ G ^ b := fun a b h => pow_le_pow_right₀ hOneLeG5 h
  have hGPowStep : ∀ a b : ℕ, a < b → 10 ^ 12 * G ^ a ≤ G ^ b := fun a b h =>
    calc 10 ^ 12 * G ^ a ≤ G * G ^ a := mul_le_mul_of_nonneg_right hG (by positivity)
      _ = G ^ (a + 1) := by ring
      _ ≤ G ^ b := hGPowMono _ _ h
  have hGLeGSq : G ≤ G ^ 2 := by simpa using hGPowMono 1 2 (by norm_num)
  have hOneLeGSq2 : 1 ≤ G ^ 2 := one_le_pow₀ hOneLeG5
  have hGLeGPow16 : G ≤ G ^ 16 := by simpa using hGPowMono 1 16 (by norm_num)
  have hr : TransferCertificate.ApproxRegime (G ^ 16) (G ^ 2) δ :=
    { hHundredLe7 := by linarith
      hBase3 := (by linarith : (10 : ℝ) ^ 9 ≤ G).trans hGLeGSq
      hScaleLe10 := hGPowMono 2 16 (by norm_num)
      hPowMulLe2 := by  rw [← pow_mul]
      lo_le2 := le_of_eq (one_div _)
      hInvLeOne := hδ1
      output := ⟨sc.ω, by rw [← pow_mul]; exact (hGPowMono _ _ (by norm_num)).trans hΛ⟩ }
  have hGLeGPow16Div : G ≤ G ^ 16 / 10 ^ 9 := by
    rw [le_div_iff₀ (by norm_num)]
    have := hGPowStep 1 16 (by norm_num)
    simp only [pow_one] at this
    linarith
  have h1 : ∀ α, TransferCertificate.HasUniformPathApproximation (StructuralData.smul (wt α) (J α).toRationalApproximantFamily.toStructuralData) (K * G + 1)
      (K * G + (G ^ 2) ^ 6 * Real.log (G ^ 16)) (K * sc.e + δ) := by
    intro α
    have hw := hwt α
    refine TransferCertificate.pathApprox_mono (TransferCertificate.smul_compatibility hr (wt α) (by linarith) hGLeGSq hGLeGPow16Div
      (fun X hX => (J α).toRationalApproximantFamily.approx X hX)) ?_ ?_ ?_
    · have := mul_le_mul_of_nonneg_right hw hGPos.le; linarith
    · have := mul_le_mul_of_nonneg_right hw hGPos.le; linarith
    · have := mul_le_mul_of_nonneg_right hw he0.le; linarith
  have hGPowLogLe : (G ^ 2) ^ 6 * Real.log (G ^ 16) ≤ 16 * G ^ 13 :=
    calc (G ^ 2) ^ 6 * Real.log (G ^ 16) ≤ (G ^ 2) ^ 6 * (16 * G) := mul_le_mul_of_nonneg_left hL (by positivity)
      _ = 16 * G ^ 13 := by ring
  have hKGLeGSq : K * G ≤ G ^ 2 := by nlinarith
  have hR1 : K * G + 1 ≤ G ^ 16 := by linarith [hGPowStep 2 16 (by norm_num)]
  have hD1 : K * G + (G ^ 2) ^ 6 * Real.log (G ^ 16) ≤ G ^ 16 := by
    linarith [hGPowStep 2 16 (by norm_num), hGPowStep 13 16 (by norm_num)]
  have h2 := stack_approx_params (S := G ^ 16) (δ := δ) hr.hHundredLe7
    (by rw [one_div]; exact inv_anti₀ (by positivity) (hGPowMono 2 16 (by norm_num))) hδ1 sc.ω
    (by rw [← pow_mul]; exact (hGPowMono _ _ (by norm_num)).trans hΛ) (by linarith) hR1 hD1 h1
  have h3 := TransferCertificate.pathApprox_comap hg h2

  have hK0 : 0 ≤ K := by linarith
  have hKGNonneg : 0 ≤ K * G := mul_nonneg hK0 hGPos.le
  have hMulGLeGSq : 10 ^ 12 * G ≤ G ^ 2 := by simpa using hGPowStep 1 2 (by norm_num)
  have hLargeGSq : (10 : ℝ) ^ 12 ≤ G ^ 2 := by simpa using hGPowStep 0 2 (by norm_num)
  have hKSqGLeGSq : 100 * (K ^ 2 * G) ≤ G ^ 2 := by nlinarith [mul_le_mul_of_nonneg_right hK2 hGPos.le]
  have hCardKGLe : (Fintype.card σ : ℝ) * (K * G + 1) ≤ K * (K * G + 1) := mul_le_mul_of_nonneg_right hN (by linarith)
  have hCardKGDeltaLe : (Fintype.card σ : ℝ) * (K * G + 1) + δ ≤ G ^ 2 / 100 + G + 1 := by linarith
  have hCardTermLeGSq : (Fintype.card σ : ℝ) * (K * G + 1) + δ ≤ G ^ 2 := by linarith
  have hGPowLogNonneg : 0 ≤ (G ^ 2) ^ 6 * Real.log (G ^ 16) := mul_nonneg (by positivity) hLogG16Nonneg
  have hA : (Fintype.card σ : ℝ) * (K * G + (G ^ 2) ^ 6 * Real.log (G ^ 16)) ≤ K * (K * G + 16 * G ^ 13) :=
    mul_le_mul hN (by linarith) (by linarith) hK0
  have hCardKGPlusNonneg : 0 ≤ (Fintype.card σ : ℝ) * (K * G + 1) + 1 := by
    have := mul_nonneg hCardNonneg (by linarith : (0 : ℝ) ≤ K * G + 1); linarith
  have hB0 : (Fintype.card σ : ℝ) * (K * G + 1) + 1 ≤ G ^ 2 := by linarith
  have hB : 2 * 10 ^ 5 * (Fintype.card σ : ℝ) * ((Fintype.card σ : ℝ) * (K * G + 1) + 1) * Real.log (G ^ 16) ≤ 2 * 10 ^ 5 * K * G ^ 2 * (16 * G) :=
    mul_le_mul (mul_le_mul (by linarith) hB0 hCardKGPlusNonneg (mul_nonneg (by norm_num) hK0)) hL hLogG16Nonneg
      (mul_nonneg (mul_nonneg (by norm_num) hK0) (by positivity))
  have hKGPowThirteen : K * G ^ 13 ≤ G ^ 14 := by
    have := mul_le_mul_of_nonneg_right hKLeG (by positivity : (0 : ℝ) ≤ G ^ 13); linarith
  have hKGCube : K * G ^ 3 ≤ G ^ 4 := by
    have := mul_le_mul_of_nonneg_right hKLeG (by positivity : (0 : ℝ) ≤ G ^ 3); linarith
  have hTotalBound : (Fintype.card σ : ℝ) * (K * G + (G ^ 2) ^ 6 * Real.log (G ^ 16)) + 2 * 10 ^ 5 * (Fintype.card σ : ℝ) * ((Fintype.card σ : ℝ) * (K * G + 1) + 1) * Real.log (G ^ 16) ≤
      G ^ 16 / 10 ^ 9 := by
    rw [le_div_iff₀ (by norm_num)]
    linarith [hGPowStep 14 16 (by norm_num), hGPowStep 4 14 (by norm_num), hGPowStep 2 14 (by norm_num)]
  have hLogSumNonneg2 : 0 ≤ (Fintype.card σ : ℝ) * (K * G + (G ^ 2) ^ 6 * Real.log (G ^ 16)) + 2 * 10 ^ 5 * (Fintype.card σ : ℝ) * ((Fintype.card σ : ℝ) * (K * G + 1) + 1) * Real.log (G ^ 16) := by
    have := mul_nonneg hCardNonneg (by linarith : (0 : ℝ) ≤ K * G + (G ^ 2) ^ 6 * Real.log (G ^ 16))
    have := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2 * 10 ^ 5) hCardNonneg) hCardKGPlusNonneg) hLogG16Nonneg
    linarith
  have h4 := TransferCertificate.smul_compatibility hr c (by linarith) hCardTermLeGSq hTotalBound h3
  refine TransferCertificate.pathApprox_mono h4 ?_ ?_ ?_
  · have := mul_nonneg hCardNonneg (by linarith : (0 : ℝ) ≤ K * G + 1)
    have := mul_le_mul_of_nonneg_right hc (by linarith : (0 : ℝ) ≤ (Fintype.card σ : ℝ) * (K * G + 1) + δ)
    linarith
  · have := mul_le_mul_of_nonneg_right hc hLogSumNonneg2
    linarith [hGPowStep 16 20 (by norm_num), hGPowStep 13 20 (by norm_num)]
  · have hKeDeltaNonneg : 0 ≤ K * sc.e + δ := by have := mul_nonneg hK0 he0.le; linarith
    have hO : (Fintype.card σ : ℝ) * (K    * sc.e + δ) ≤ K * (K * sc.e + δ) := mul_le_mul_of_nonneg_right hN hKeDeltaNonneg
    have hCardKeDeltaNonneg : 0 ≤ (Fintype.card σ : ℝ) * (K * sc.e + δ) + δ := by have := mul_nonneg hCardNonneg hKeDeltaNonneg; linarith
    have := mul_le_mul_of_nonneg_right     hc hCardKeDeltaNonneg
    have hKLeKSq : K ≤ K ^ 2 := by nlinarith
    have h1K : 1 ≤ K ^ 2 := by nlinarith
    have := mul_le_mul_of_nonneg_right     hKLeKSq hDeltaPos.le
    have := mul_le_mul_of_nonneg_right     h1K hDeltaPos.le
    have := mul_nonneg (by positivity :    (0 : ℝ) ≤ K ^ 2) he0.le
    linarith

theorem exists_const_place_family_params : ∃ c : ℕ, ∀ (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), ScaleBounds7 c sc g →
    ∀ Θ : ℝ, 100 ≤ Θ → Θ ^ c ≤ sc.T →
    ∀ κ m : ℕ, 1 ≤ m → (m : ℝ) ≤ Θ → (κ : ℝ) ≤ Θ →
    ∀ (ϖ : ℝ≥0) (R : ℕ), sc.T ≤ ϖ → (ϖ : ℝ) ≤ g.β * sc.T → (ϖ : ℝ) * sc.G ^ 2 ≤ R →
      (R : ℝ) ≤ sc.G ^ 4 →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], isModuliDominated ((g.β * sc.T) ^ c) Q →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ (a : ℕ → ℝ → ℝ≥0) (J : ∀ i, w.VanishingWeights sc (Q i) a) (v : IntegralProjectivePoint),
      TransferCertificate.HasUniformPathApproximation (StructuralData.smul (nodeWeight v) (placeModFamily (κ := κ) J v)) (R / ϖ) (sc.G ^ 20) (PrimePowerApproximation.lowDigitSum sc 2) := by
  refine ⟨3000, ?_⟩
  intro w sc g hE Θ hΘ hThetaLeT κ m hm hmLeTheta hKappaLe ϖ R hTLeWeight _ hR _ Q _ _ _ a J v
  have hT : 100 ≤ sc.T := sc.hundred_le_T
  have hTLeG : sc.T ≤ sc.G := sc.threshold_le_half
  have hTPos : 0 < sc.T := by linarith
  have hOneLeTheta : 1 ≤ Θ := by linarith
  have hThetaPowLeG : ∀ k : ℕ, k ≤ 3000 → Θ ^ k ≤ sc.G := fun k hk =>
    ((pow_le_pow_right₀ hOneLeTheta hk).trans hThetaLeT).trans hTLeG
  set K : ℝ := 2 * Θ ^ 2 with hKEq
  have hK1 : 1 ≤ K := by nlinarith
  have hG : 10 ^ 12 ≤ sc.G := by
    have hHundredPow6Le : (100 : ℝ) ^ 6 ≤ Θ ^ 6 := pow_le_pow_left₀ (by norm_num) hΘ 6
    have := hThetaPowLeG 6 (by norm_num)
    norm_num at hHundredPow6Le ⊢
    linarith
  have hKG : 100 * K ^ 3 ≤ sc.G := by
    have hThetaSqGe800 : 800 ≤ Θ ^ 2 := by nlinarith
    calc 100 * K ^ 3 = 800 * Θ ^ 6 := by rw [hKEq]; ring
      _ ≤ Θ ^ 2 * Θ ^ 6 := mul_le_mul_of_nonneg_right hThetaSqGe800 (by positivity)
      _ = Θ ^ 8 := by ring
      _ ≤ sc.G := hThetaPowLeG 8 (by norm_num)
  have hOneLeG5 : 1 ≤ sc.G := by linarith
  have hΛ : sc.G ^ 2240 ≤ sc.ω.Λ := (pow_le_pow_right₀ hOneLeG5 (by norm_num)).trans hE.lambdaLe
  have hcard : (Fintype.card (CoordIndex2 κ m) : ℝ) ≤ K := by
    have e : (Fintype.card (CoordIndex2 κ m) : ℝ) = (κ : ℝ) * ((m : ℝ) + 1) := by
      simp [CoordIndex2, Fintype.card_prod, Fintype.card_fin]
    rw [e, hKEq]
    have := mul_le_mul hKappaLe (by linarith : (m : ℝ) + 1 ≤ Θ + 1) (by positivity) (by linarith)
    nlinarith
  have hwt : ∀ α : CoordIndex2 κ m, ((((m : ℝ≥0) - (α.2 : ℕ)) : ℝ≥0) : ℝ) ≤ K := by
    intro α
    have h1 : ((m : ℝ≥0) - (α.2 : ℕ)) ≤ (m : ℝ≥0) := tsub_le_self
    have h2 : ((((m : ℝ≥0) - (α.2 : ℕ)) : ℝ≥0) : ℝ) ≤ (m : ℝ) := by exact_mod_cast h1
    nlinarith
  have hValLeFour : (nodeWeight v : ℝ) ≤ 4 := by cases v <;> norm_num [nodeWeight]
  have key : TransferCertificate.HasUniformPathApproximation (StructuralData.smul (nodeWeight v) (placeModFamily (κ := κ) J v)) (sc.G ^ 2) (sc.G ^ 20)
      (9 * K ^ 2 * (sc.e + (sc.G ^ 2)⁻¹)) := by
    cases v with
    | none =>
      exact smul_comap_stack_params (Γ := ResidueBox (κ := κ) Q) (fun α : CoordIndex2 κ m => J (Fin.rev α.2)) _ K hK1 hcard hwt _
        hValLeFour revModVector (is_balanced_map_of_bijective revModVector_bijective) hG hKG hΛ
    | some b =>
      exact smul_comap_stack_params (Γ := ResidueBox (κ := κ) Q) (fun α : CoordIndex2 κ m => J α.2) _ K hK1 hcard hwt _
        hValLeFour (binomialShift b) (is_balanced_map_of_bijective (binomial_shear_bijective b)) hG hKG hΛ
  have hVarpiPos : (0 : ℝ) < ϖ := by linarith
  have hGSqLeRDiv : sc.G ^ 2 ≤ (R : ℝ) / ϖ := by
    rw [le_div_iff₀ hVarpiPos]; linarith
  have he : sc.e ≤ 1 / sc.T := sc.power_bound
  have hInvGSqLeInvT : (sc.G ^ 2)⁻¹ ≤ 1 / sc.T := by
    rw [one_div]; exact inv_anti₀ hTPos (by nlinarith)
  have hsum : 9 * K ^ 2 * (sc.e + (sc.G ^ 2)⁻¹) ≤ 72 * Θ ^ 4 / sc.T := by
    have h1 : sc.e + (sc.G ^ 2)⁻¹ ≤ 2 / sc.T := by
      rw [show (2 : ℝ) / sc.T = 1 / sc.T + 1 / sc.T by ring]; linarith
    calc 9 * K ^ 2 * (sc.e + (sc.G ^ 2)⁻¹) ≤ 9 * K ^ 2 * (2 / sc.T) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 72 * Θ ^ 4 / sc.T := by rw [hKEq]; ring
  have hTheta4DivTLe : 72 * Θ ^ 4 / sc.T ≤ PrimePowerApproximation.lowDigitSum sc 2 := by
    unfold PrimePowerApproximation.lowDigitSum
    set y : ℝ := sc.T ^ ((1 / 3 : ℝ) ^ 2) with hy
    have hy0 : 0 < y := Real.rpow_pos_of_pos hTPos _
    have hYPow9EqT : y ^ 9 = sc.T := by
      rw [hy, ← Real.rpow_mul_natCast hTPos.le]; norm_num
    have hThetaLeY : Θ ≤ y := by
      have hThetaPow9LeYPow9 : Θ ^ 9 ≤ y ^ 9 := by rw [hYPow9EqT]; exact (pow_le_pow_right₀ hOneLeTheta (by norm_num)).trans hThetaLeT
      exact (pow_le_pow_iff_left₀ (by linarith) hy0.le (by norm_num)).1 hThetaPow9LeYPow9
    rw [Real.rpow_neg hTPos.le, ← hy, div_le_iff₀ hTPos, ← hYPow9EqT]
    have hThetaPow8LeYPow8 : Θ ^ 8 ≤ y ^ 8 := pow_le_pow_left₀ (by linarith) hThetaLeY 8
    have h4 : 72 * Θ ^ 4 ≤ Θ ^ 8 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hΘ 4]
    calc 72 * Θ ^ 4 ≤ y ^ 8 := h4.trans hThetaPow8LeYPow8
      _ = y⁻¹ * y ^ 9 := by rw [show y ^ 9 = y * y ^ 8 by ring, ← mul_assoc, inv_mul_cancel₀ hy0.ne', one_mul]
  exact TransferCertificate.pathApprox_mono key hGSqLeRDiv le_rfl (hsum.trans hTheta4DivTLe)

end ZetaTheory.Filter.StackedFamilies
