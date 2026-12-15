/- Reading edition
Verifies a large list of numeric inequalities for parameters chosen as powers of G. It
then asserts a universal constant making a stacked Witt polynomial construction meet its
quantitative requirements.
-/

module
public import P.Zeta.H.HarmonicBalanceParameterBundle
public import P.Zeta.P.PushedFamilyProperties
public import P.Zeta.S.ShearCarryApproximationEstimates
public import P.ZeroEstimates.R.RationalApproximationOfBoxSums

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.StackingParameterChoice

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.ProjectiveLineShells ZetaTheory.SieveParams
open AuxiliaryTheory.PrimeCoordinates.Locality

private theorem dist_finset_box_sum_le_sum_dist11 {X : Type} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] {ι : Type}
    (s : Finset ι) (u v : ι → X) : dist (coneSum s u) (coneSum s v) ≤ ∑ i ∈ s, dist (u i) (v i) := by
  unfold coneSum
  rw [← Finset.sum_map_toList]
  induction s.toList with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (dist_box_eq_of_compatible _ _ _ _).trans (add_le_add le_rfl ih)

private theorem combined_family_parameter_bounds {w : ZeroEstimates.Setup2} {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type}
    [∀ α, Fintype (Γ α)] {S δ : ℝ} (hS : 100 ≤ S) (hInvSLeDelta : 1 / S ≤ δ) (hδ₁ : δ ≤ 1) (ω : PrimeWeights2)
    (hΛ : S ^ 70 ≤ ω.Λ) (hN : (Fintype.card σ : ℝ) ≤ S) {F : ∀ α, StructuralData w (Γ α)} {R D o : ℝ}
    (hRS : R ≤ S) (hDLeS2 : D ≤ S) (h : ∀ α, HasUniformPathApproximation (F α) R D o) :
    HasUniformPathApproximation (StructuralData.stack F) (Fintype.card σ * R + δ)
      (Fintype.card σ * D + 2 * 10 ^ 5 * Fintype.card σ * (Fintype.card σ * R + 1) * Real.log S)
      (Fintype.card σ * o + δ) := by
  intro X hX
  have hColNondeg : ∀ α, Uniform2 fun o => X o α := fun α =>
    ((nondegenerate_family_iff (E := fun α o => X o α)).1 hX).1 α
  have h' : ∀ α, ∃ v, IsRat w.d v R D ∧ dist v ((F α).Y fun o => X o α) ≤ o := fun α => h α _ (hColNondeg α)
  choose u hu hdu using h'
  obtain ⟨v, hVSpec, hVDist, -⟩ := exists_rational_finset_sum w.additionLawsExistIff ω hS hInvSLeDelta hδ₁ Finset.univ
    (by rw [Finset.card_univ]; exact hN) (u := u) (R := fun _ => R) (B := fun _ => D)
    (fun i _ => hu i) (fun _ _ => hRS) (fun _ _ => hDLeS2) hΛ
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hVSpec hVDist
  refine ⟨v, hVSpec, ?_⟩
  have hsum : dist (coneSum Finset.univ u) (coneSum Finset.univ fun α => (F α).Y fun o => X o α) ≤
      Fintype.card σ * o := by
    refine (dist_finset_box_sum_le_sum_dist11 _ _ _).trans ?_
    calc ∑ α, dist (u α) ((F α).Y fun o => X o α) ≤ ∑ _α : σ, o := Finset.sum_le_sum fun α _ => hdu α
      _ = Fintype.card σ * o := by simp
  have hTriangle := dist_triangle v (coneSum Finset.univ u) (coneSum Finset.univ fun α => (F α).Y fun o => X o α)
  show dist v (coneSum Finset.univ fun α => (F α).Y fun o => X o α) ≤ Fintype.card σ * o + δ
  linarith

private theorem parameter_choice_inequalities {T G m ρ a p : ℝ} (hT : 10 ^ 6 ≤ T) (hG : T ^ 3 ≤ G) (hm0 : 0 ≤ m)
    (hm : m ≤ T ^ (1 / 1000 : ℝ)) (hOneLeRho5 : 1 ≤ ρ) (hρ : ρ ≤ 2 * T) (ha0 : 0 ≤ a) (hp0 : 0 ≤ p)
    (hap : a + p ≤ 2 * T) :
    ρ ≤ G ^ 2 ∧ m * G + (G ^ 2)⁻¹ ≤ G ^ 2 ∧
    m * G + 2 * 10 ^ 5 * m * (m * G + 1) * Real.log (G ^ 16) ≤ G ^ 16 / 10 ^ 9 ∧
    a + p ≤ G ^ 2 ∧ T ≤ G ^ 2 ∧
    ρ * (m * G + (G ^ 2)⁻¹) + (G ^ 2)⁻¹ + 20 * (a + p + 1) * T * (1 + Real.log (T / (G ^ 2)⁻¹)) + a + 2 ≤
      G ^ 2 / 4 ∧
    ρ * (m * G + 2 * 10 ^ 5 * m * (m * G + 1) * Real.log (G ^ 16)) + (G ^ 2) ^ 6 * Real.log (G ^ 16) +
      (a + 2) * (G ^ 2) ^ 6 * Real.log (G ^ 16) ≤ G ^ 16 / 10 ^ 9 ∧
    ρ⁻¹ ≤ G ^ 2 ∧
    ρ⁻¹ * (ρ * (m * G + (G ^ 2)⁻¹) + (G ^ 2)⁻¹ + 20 * (a + p + 1) * T * (1 + Real.log (T / (G ^ 2)⁻¹)) + a + 2) +
      (G ^ 2)⁻¹ ≤ G ^ 2 ∧
    ρ⁻¹ * (ρ * (m * (1 / T) + (G ^ 2)⁻¹) + (G ^ 2)⁻¹ + (2 * (a + p) + a + 3) * (G ^ 2)⁻¹) + (G ^ 2)⁻¹ ≤
      T ^ (-((1 / 3 : ℝ) ^ 6)) := by
  have hOneLeT5 : (1 : ℝ) ≤ T := by linarith
  have hTPos4 : (0 : ℝ) < T := by linarith
  have hTLeSq : T ≤ T ^ 2 := le_self_pow₀ hOneLeT5 (by norm_num)
  have hCube3 : T ^ 3 = T * T ^ 2 := by ring
  have hTSqLeG : 1000 * T ^ 2 ≤ G :=
    calc 1000 * T ^ 2 ≤ T * T ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = T ^ 3 := by ring
      _ ≤ G := hG
  have hTBoundByG : T ≤ G := by linarith [pow_two_nonneg T]
  have hTwoTLeG : 2 * T ≤ G := by linarith [pow_two_nonneg T]
  have hOneLeG7 : (1 : ℝ) ≤ G := by linarith
  have hGPos7 : (0 : ℝ) < G := by linarith
  have hGLeSq : G ≤ G ^ 2 := le_self_pow₀ hOneLeG7 (by norm_num)
  have hGSqPos : (0 : ℝ) < G ^ 2 := by positivity
  have hInvGSqPos : (0 : ℝ) < (G ^ 2)⁻¹ := by positivity
  have hInvGSqMul : (G ^ 2)⁻¹ * G ^ 2 = 1 := inv_mul_cancel₀ hGSqPos.ne'
  have hOneLeGSq : (1 : ℝ) ≤ G ^ 2 := one_le_pow₀ hOneLeG7
  have hδ1 : (G ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hOneLeGSq
  have hGSqEq : G ^ 2 = G * G := by ring
  have hmBound3 : m ≤ T := hm.trans (by
    calc T ^ (1 / 1000 : ℝ) ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hOneLeT5 (by norm_num)
      _ = T := Real.rpow_one _)
  have hLogGLe : Real.log G ≤ G := (Real.log_le_sub_one_of_pos hGPos7).trans (by linarith)
  have hLogTLeT : Real.log T ≤ T := (Real.log_le_sub_one_of_pos hTPos4).trans (by linarith)
  have hLogG16Le : Real.log (G ^ 16) ≤ 16 * G := by rw [Real.log_pow]; push_cast; linarith
  have hLogG16Nonneg : 0 ≤ Real.log (G ^ 16) := Real.log_nonneg (one_le_pow₀ hOneLeG7)
  have hLogRatioLe2 : Real.log (T / (G ^ 2)⁻¹) ≤ 3 * G := by
    rw [div_inv_eq_mul, Real.log_mul hTPos4.ne' hGSqPos.ne', Real.log_pow]; push_cast; linarith
  have hLogRatioNonneg2 : 0 ≤ Real.log (T / (G ^ 2)⁻¹) :=
    Real.log_nonneg (by rw [div_inv_eq_mul]; nlinarith)
  have hMGLe : m * G ≤ T * G := mul_le_mul_of_nonneg_right hmBound3 hGPos7.le
  have hTGNonneg : 0 ≤ T * G := by positivity
  have hD1 : m * G + 2 * 10 ^ 5 * m * (m * G + 1) * Real.log (G ^ 16) ≤ 7 * 10 ^ 6 * (T ^ 2 * G ^ 2) := by
    have e1 : (1 : ℝ) ≤ T * G := one_le_mul_of_one_le_of_one_le hOneLeT5 hOneLeG7
    have e2 : m * G + 1 ≤ 2 * (T * G) := by linarith
    have hMainTermLe : 2 * 10 ^ 5 * m * (m * G + 1) * Real.log (G ^ 16) ≤ 2 * 10 ^ 5 * T * (2 * (T * G)) * (16 * G) := by
      have : 0 ≤ m * G + 1 := by positivity
      gcongr
    have hTGLe : T * G ≤ T ^ 2 * G ^ 2 := mul_le_mul hTLeSq hGLeSq hGPos7.le (by positivity)
    have hExpandEq : 2 * 10 ^ 5 * T * (2 * (T * G)) * (16 * G) = 6400000 * (T ^ 2 * G ^ 2) := by ring
    linarith
  have hSumNonneg : 0 ≤ m * G + 2 * 10 ^ 5 * m * (m * G + 1) * Real.log (G ^ 16) := by positivity
  have hTGSqLe : T ^ 2 * G ^ 2 ≤ G ^ 4 := by
    have : T ^ 2 ≤ G ^ 2 := pow_le_pow_left₀ hTPos4.le hTBoundByG 2
    calc T ^ 2 * G ^ 2 ≤ G ^ 2 * G ^ 2 := mul_le_mul_of_nonneg_right this (by positivity)
      _ = G ^ 4 := by ring
  have hG4LeG14 : G ^ 4 ≤ G ^ 14 := pow_le_pow_right₀ hOneLeG7 (by norm_num)
  have hGSqLarge : (10 : ℝ) ^ 18 ≤ G ^ 2 := by
    have h6 : ((10 : ℝ) ^ 6) ^ 3 ≤ T ^ 3 := pow_le_pow_left₀ (by norm_num) hT 3
    have : (10 : ℝ) ^ 18 ≤ G := by norm_num at h6 ⊢; linarith
    linarith
  have hPowLogLe : (G ^ 2) ^ 6 * Real.log (G ^ 16) ≤ 16 * G ^ 13 := by
    have : (G ^ 2) ^ 6 * Real.log (G ^ 16) ≤ (G ^ 2) ^ 6 * (16 * G) :=
      mul_le_mul_of_nonneg_left hLogG16Le (by positivity)
    calc (G ^ 2) ^ 6 * Real.log (G ^ 16) ≤ (G ^ 2) ^ 6 * (16 * G) := this
      _ = 16 * G ^ 13 := by ring
  have hG13LeG14 : G ^ 13 ≤ G ^ 14 := pow_le_pow_right₀ hOneLeG7 (by norm_num)
  have hG16Large : 10 ^ 9 * (10 ^ 8 * G ^ 14) ≤ G ^ 16 := by
    have e : G ^ 16 = 10 ^ 18 * G ^ 14 + (G ^ 2 - 10 ^ 18) * G ^ 14 := by ring
    have : (0 : ℝ) ≤ (G ^ 2 - 10 ^ 18) * G ^ 14 := mul_nonneg (by linarith) (by positivity)
    nlinarith
  have hTotalLe : ρ * (m * G + (G ^ 2)⁻¹) + (G ^ 2)⁻¹ + 20 * (a + p + 1) * T * (1 + Real.log (T / (G ^ 2)⁻¹)) + a + 2 ≤
      250 * (T ^ 2 * G) := by
    have f1 : ρ * (m * G + (G ^ 2)⁻¹) ≤ 2 * T * (T * G + 1) :=
      mul_le_mul hρ (by linarith) (by positivity) (by linarith)
    have f2 : 20 * (a + p + 1) * T * (1 + Real.log (T / (G ^ 2)⁻¹)) ≤ 20 * (3 * T) * T * (4 * G) := by
      gcongr
      · linarith
      · linarith
    have hTLeTSqG : T ≤ T ^ 2 * G := le_trans hTLeSq (le_mul_of_one_le_right (by positivity) hOneLeG7)
    have hTwoTEq : 2 * T * (T * G + 1) = 2 * (T ^ 2 * G) + 2 * T := by ring
    have hTwentyEq : 20 * (3 * T) * T * (4 * G) = 240 * (T ^ 2 * G) := by ring
    linarith
  have hTSqGLe : 250 * (T ^ 2 * G) ≤ G ^ 2 / 4 := by
    have : 1000 * T ^ 2 * G ≤ G * G := mul_le_mul_of_nonneg_right hTSqLeG hGPos7.le
    have e : 250 * (T ^ 2 * G) = (1000 * T ^ 2 * G) / 4 := by ring
    rw [e, hGSqEq]
    linarith
  have hTwoTGLe : 2 * T * G ≤ G * G := mul_le_mul_of_nonneg_right hTwoTLeG hGPos7.le
  have hErrorNonneg4 : 0 ≤ ρ * (m * G + (G ^ 2)⁻¹) + (G ^ 2)⁻¹ + 20 * (a + p + 1) * T * (1 + Real.log (T / (G ^ 2)⁻¹)) +
      a + 2 := by positivity
  have hScaledError : ρ⁻¹ * (ρ * (m * G + (G ^ 2)⁻¹) + (G ^ 2)⁻¹ + 20 * (a + p + 1) * T * (1 + Real.log (T / (G ^ 2)⁻¹)) +
      a + 2) ≤ ρ * (m * G + (G ^ 2)⁻¹) + (G ^ 2)⁻¹ + 20 * (a + p + 1) * T * (1 + Real.log (T / (G ^ 2)⁻¹)) + a + 2 :=
    mul_le_of_le_one_left hErrorNonneg4 (inv_le_one_of_one_le₀ hOneLeRho5)
  refine ⟨by linarith, by linarith, ?_, by linarith, by linarith, hTotalLe.trans hTSqGLe, ?_, ?_, by linarith, ?_⟩
  · rw [le_div_iff₀ (by norm_num)]
    linarith
  · have g1 : ρ * (m * G + 2 * 10 ^ 5 * m * (m * G + 1) * Real.log (G ^ 16)) ≤ (2 * T) * (7 * 10 ^ 6 * G ^ 4) :=
      mul_le_mul hρ (hD1.trans (by linarith)) hSumNonneg (by linarith)
    have g2 : (a + 2) * (G ^ 2) ^ 6 * Real.log (G ^ 16) ≤ (2 * T + 2) * (16 * G ^ 13) := by
      rw [mul_assoc]
      exact mul_le_mul (by linarith) hPowLogLe (by positivity) (by linarith)
    have hTG4Le : T * G ^ 4 ≤ G ^ 14 := by
      have e : G ^ 5 ≤ G ^ 14 := pow_le_pow_right₀ hOneLeG7 (by norm_num)
      have e' : T * G ^ 4 ≤ G * G ^ 4 := mul_le_mul_of_nonneg_right hTBoundByG (by positivity)
      have e'' : G * G ^ 4 = G ^ 5 := by ring
      linarith
    have hTG4Eq : (2 * T) * (7 * 10 ^ 6 * G ^ 4) = 14000000 * (T * G ^ 4) := by ring
    have hTG13Eq : (2 * T + 2) * (16 * G ^ 13) = 32 * (T * G ^ 13) + 32 * G ^ 13 := by ring
    have hTG13Le : T * G ^ 13 ≤ G ^ 14 := by
      have : G ^ 14 = G * G ^ 13 := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right hTBoundByG (by positivity)
    rw [le_div_iff₀ (by norm_num)]
    linarith
  · exact (inv_le_one_of_one_le₀ hOneLeRho5).trans hOneLeGSq
  ·
    have hRhoPos : (0 : ℝ) < ρ := by linarith
    have hY : 0 ≤ (G ^ 2)⁻¹ + (2 * (a + p) + a + 3) * (G ^ 2)⁻¹ := by positivity
    have k1_2 : ρ⁻¹ * (ρ * (m * (1 / T) + (G ^ 2)⁻¹) + (G ^ 2)⁻¹ + (2 * (a + p) + a + 3) * (G ^ 2)⁻¹) =
        m * (1 / T) + (G ^ 2)⁻¹ + ρ⁻¹ * ((G ^ 2)⁻¹ + (2 * (a + p) + a + 3) * (G ^ 2)⁻¹) := by
      field_simp
      ring
    have k2 : ρ⁻¹ * ((G ^ 2)⁻¹ + (2 * (a + p) + a + 3) * (G ^ 2)⁻¹) ≤
        (G ^ 2)⁻¹ + (2 * (a + p) + a + 3) * (G ^ 2)⁻¹ :=
      mul_le_of_le_one_left hY (inv_le_one_of_one_le₀ hOneLeRho5)
    have hLower8 : (2 * (a + p) + a + 3) * (G ^ 2)⁻¹ ≤ (6 * T + 3) * (G ^ 2)⁻¹ :=
      mul_le_mul_of_nonneg_right (by linarith) hInvGSqPos.le
    have hTInvGSqLe : (12 * T) * (G ^ 2)⁻¹ ≤ 1 / T := by
      rw [le_div_iff₀ hTPos4]
      have : 12 * T * T ≤ G ^ 2 := by linarith [pow_two T, hTLeSq]
      calc 12 * T * (G ^ 2)⁻¹ * T = (12 * T * T) * (G ^ 2)⁻¹ := by ring
        _ ≤ G ^ 2 * (G ^ 2)⁻¹ := mul_le_mul_of_nonneg_right this hInvGSqPos.le
        _ = 1 := by rw [mul_comm]; exact hInvGSqMul
    have hErrorEstimate5 : ρ⁻¹ * (ρ * (m * (1 / T) + (G ^ 2)⁻¹) + (G ^ 2)⁻¹ + (2 * (a + p) + a + 3) * (G ^ 2)⁻¹) + (G ^ 2)⁻¹ ≤
        (m + 1) / T := by
      rw [k1_2]
      have : m * (1 / T) + 1 / T = (m + 1) / T := by ring
      have hInvLeT : (G ^ 2)⁻¹ ≤ T * (G ^ 2)⁻¹ := le_mul_of_one_le_left hInvGSqPos.le hOneLeT5
      have hSixTEq : (6 * T + 3) * (G ^ 2)⁻¹ = 6 * (T * (G ^ 2)⁻¹) + 3 * (G ^ 2)⁻¹ := by ring
      have hTwelveTEq : (12 * T) * (G ^ 2)⁻¹ = 12 * (T * (G ^ 2)⁻¹) := by ring
      linarith
    refine hErrorEstimate5.trans ?_
    have hx : (1 / 2 : ℝ) + 1 / 1000 ≤ 1 - (1 / 3 : ℝ) ^ 6 := by norm_num
    have hRpowLe : T ^ ((1 / 2 : ℝ) + 1 / 1000) ≤ T ^ (1 - (1 / 3 : ℝ) ^ 6) :=
      Real.rpow_le_rpow_of_exponent_le hOneLeT5 hx
    rw [Real.rpow_add hTPos4] at hRpowLe
    have hsq : (2 : ℝ) ≤ T ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      exact (Real.le_sqrt' (by norm_num)).2 (by linarith)
    have hOneLeRpow : (1 : ℝ) ≤ T ^ (1 / 1000 : ℝ) := Real.one_le_rpow hOneLeT5 (by norm_num)
    have hTwoRpowLe : 2 * T ^ (1 / 1000 : ℝ) ≤ T ^ (1 / 2 : ℝ) * T ^ (1 / 1000 : ℝ) :=
      mul_le_mul_of_nonneg_right hsq (by linarith)
    have hm1 : m + 1 ≤ T ^ (1 - (1 / 3 : ℝ) ^ 6) := by linarith
    rw [show -((1 / 3 : ℝ) ^ 6) = (1 - (1 / 3 : ℝ) ^ 6) - 1 by ring, Real.rpow_sub hTPos4, Real.rpow_one]
    exact div_le_div_of_nonneg_right hm1 hTPos4.le

theorem exists_constant_stacking_bound : ∃ c : ℕ, ∀ {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {h η β : ℝ} {r : ℕ}
    {k₀ : ℤ} {Θ z lo U radius3 US zc δ δ₁ o e Λ : ℝ} {Q Q' : ℕ} [NeZero Q] [NeZero Q'] {st : GridParameters Φ β r → ℕ → ℝ → ℝ≥0},
    ParameterSet h η β r k₀ → ScaleConditions2 c Θ w sc h η β r Φ k₀ z lo U radius3 US zc δ δ₁ o e Λ → Real.log Q ≤ sc.T →
    ∀ ζ : ∀ x : GridParameters Φ β r, CellStableFamily w sc Q (st x), (∀ x, PrimePowerApproximation.CellApproximationBounds (ζ x)) → ∀ i : Fin 3,
    HasUniformBoundedApproximation (coordinateSetoid (β := β) (some (threePoints i)) Q' (StructuralData.stack fun x => (ζ x).toStructuralData)) (sc.G ^ 2) (PrimePowerApproximation.lowDigitSum sc 6) := by
  refine ⟨3000, ?_⟩
  intro w sc Φ _ _ h η β r k₀ Θ z lo U radius3 US zc δ δ₁ o e Λ Q Q' _ _ st hParams hSize hQ ζ hζ i
  have env := hSize.env
  have hHundredLeT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hOneLeT5 : (1 : ℝ) ≤ sc.T := by linarith
  have hTPos4 : (0 : ℝ) < sc.T := by linarith
  set G := sc.G with hGEq2
  set T := sc.T with hTEq4
  have hTLarge : (10 : ℝ) ^ 6 ≤ T := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) env.prime_power_scale_of_bounds.1
  have hOneLeH : (1 : ℝ) ≤ h := le_trans (one_le_pow₀ hOneLeT5) env.threshold_le_half
  have hTBoundByG : T ^ 3 ≤ G :=
    calc T ^ 3 ≤ T ^ 3000 := pow_le_pow_right₀ hOneLeT5 (by norm_num)
      _ ≤ (h * T) ^ 3000 := pow_le_pow_left₀ hTPos4.le (le_mul_of_one_le_left hTPos4.le hOneLeH) _
      _ ≤ G := env.scaleCondition
  have hOneLeG7 : (1 : ℝ) ≤ G := le_trans (one_le_pow₀ hOneLeT5) hTBoundByG
  have hGPos7 : (0 : ℝ) < G := by linarith
  have hGLarge : (10 : ℝ) ^ 18 ≤ G := by
    have h6 : ((10 : ℝ) ^ 6) ^ 3 ≤ T ^ 3 := pow_le_pow_left₀ (by norm_num) hTLarge 3
    norm_num at h6 ⊢
    linarith
  have hGPowLeLambda : G ^ 3000 ≤ sc.ω.Λ := env.lambdaLower2
  have hmBound3 : (Fintype.card (GridParameters Φ β r) : ℝ) ≤ T ^ (1 / 1000 : ℝ) := env.hMLePow
  have hm0 : (0 : ℝ) ≤ Fintype.card (GridParameters Φ β r) := Nat.cast_nonneg _
  have hRootLeT : T ^ (1 / 1000 : ℝ) ≤ T := by
    calc T ^ (1 / 1000 : ℝ) ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hOneLeT5 (by norm_num)
      _ = T := Real.rpow_one _
  have hBetaPos := hParams.betaPos
  have hBetaUpper := hParams.beta_le_one_twentieth
  have hThetaTwenty : (20 : ℝ) ≤ Θ := by
    have : (20 : ℝ) ≤ 1 / β := by rw [le_div_iff₀ hBetaPos]; linarith
    linarith [hSize.hInvBetaLeTheta]
  have hThetaLeT : Θ ≤ T := by
    have h1 : Θ ≤ Θ ^ 3000 := le_self_pow₀ (by linarith) (by norm_num)
    linarith [env.powerBound2]
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hParams.one_le_r
  have hTwoRLeRho : 2 * (r : ℝ) ≤ segmentDegree β r := by
    have h1 : 60 * (r : ℝ) / β ≤ (segmentDegree β r : ℝ) := by unfold segmentDegree; exact Nat.le_ceil _
    have h2 : 60 * (r : ℝ) ≤ 60 * (r : ℝ) / β := by
      rw [le_div_iff₀ hBetaPos]; nlinarith
    linarith
  have hRhoLeT : (segmentDegree β r : ℝ) ≤ T := le_trans hSize.hSizeLeTheta hThetaLeT
  have hRhoWidthEq : ((shiftedLevelCount β r : ℝ≥0) : ℝ) = (segmentDegree β r : ℝ) + 2 * r := by simp [shiftedLevelCount]
  have hpc : (((2 * r : ℝ≥0)) : ℝ) = 2 * r := by push_cast; ring
  have key := parameter_choice_inequalities (T := T) (G := G) (m := (Fintype.card (GridParameters Φ β r) : ℝ))
    (ρ := ((shiftedLevelCount β r : ℝ≥0) : ℝ)) (a := (segmentDegree β r : ℝ)) (p := (((2 * r : ℝ≥0)) : ℝ)) hTLarge hTBoundByG hm0 hmBound3
    (by rw [hRhoWidthEq]; linarith) (by rw [hRhoWidthEq]; linarith) (Nat.cast_nonneg _) (by rw [hpc]; positivity)
    (by rw [hpc]; linarith)
  obtain ⟨k1_2, k2, hLower8, hTInvGSqLe, hErrorEstimate5, hLeMulL, hMulLe, hMulBound, hKeyAux, hKeyLast⟩ := key
  have hGLeSq2 : G ≤ G ^ 2 := le_self_pow₀ hOneLeG7 (by norm_num)
  have hGLeG16 : G ≤ G ^ 16 := le_self_pow₀ hOneLeG7 (by norm_num)
  have hGSqPos : (0 : ℝ) < G ^ 2 := by positivity
  have hParamsValid : ApproxRegime (G ^ 16) (G ^ 2) (G ^ 2)⁻¹ :=
    { hHundredLe7 := by linarith
      hBase3 := by  linarith only [hGLarge, hGLeSq2]
      hScaleLe10 := pow_le_pow_right₀ hOneLeG7 (by norm_num)
      hPowMulLe2 := le_of_eq (by rw [← pow_mul])
      lo_le2 := by rw [one_div]
      hInvLeOne := inv_le_one_of_one_le₀ (one_le_pow₀ hOneLeG7)
      output := ⟨sc.ω, by
        rw [← pow_mul]
        exact (pow_le_pow_right₀ hOneLeG7 (by omega)).trans hGPowLeLambda⟩ }
  have hcell : ∀ x, HasUniformPathApproximation (ζ x).toStructuralData G G (1 / T) := fun x X hX => (hζ x).approx X hX
  have hpi := combined_family_parameter_bounds (S := G ^ 16) (δ := (G ^ 2)⁻¹) (by linarith)
    (by rw [one_div]; exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hOneLeG7 (by norm_num)))
    hParamsValid.hInvLeOne sc.ω (by rw [← pow_mul]; exact (pow_le_pow_right₀ hOneLeG7 (by omega)).trans hGPowLeLambda)
    (by linarith [le_trans (le_self_pow₀ hOneLeT5 (by norm_num : (3 : ℕ) ≠ 0)) hTBoundByG]) hGLeG16 hGLeG16 hcell
  have hH : Real.log (∏ _α : GridParameters Φ β r, (Q : ℝ)) ≤ T ^ 2 := by
    rw [Finset.prod_const, Finset.card_univ, Real.log_pow]
    have : (Fintype.card (GridParameters Φ β r) : ℝ) * Real.log Q ≤ T * T :=
      mul_le_mul (hmBound3.trans hRootLeT) hQ (Real.log_natCast_nonneg Q) hTPos4.le
    nlinarith
  have h2 := smul_compatibility hParamsValid (shiftedLevelCount β r : ℝ≥0) k1_2 k2 hLower8 hpi
  have h3 := GradedFlag.wittInputs_pushed (q' := fun _ : GridParameters Φ β r => Q') hParamsValid (some (threePoints i)) (2 * r : ℝ≥0) hTInvGSqLe
    (σ := T) hOneLeT5 hErrorEstimate5 hH (hLeMulL.trans (by linarith)) hMulLe h2
  have h4 := smul_compatibility hParamsValid ((shiftedLevelCount β r : ℝ≥0)⁻¹) (by rw [NNReal.coe_inv]; exact hMulBound) (hLeMulL.trans (by linarith)) hMulLe h3
  unfold coordinateSetoid
  refine ZetaTheory.WeightedStepFiberCompatibility.filtered_shifted_of_witt_inputs (pathApprox_mono h4 (by rw [NNReal.coe_inv]; exact hKeyAux) le_rfl ?_)
  rw [NNReal.coe_inv]
  exact hKeyLast

end ZetaTheory.StackingParameterChoice
