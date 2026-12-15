/- Reading edition
Shows box sums of centered path approximable elements remain path approximable, then
verifies Witt polynomial input conditions with parameters G⁴, G²⁰ and T^(−c1) for sheared
and opposite cells.
-/

module

public import P.Zeta.R.ReweightedShearedBoxFamily
public import P.Zeta.O.OppositeCellStability
public import P.Zeta.B.BalancedScalePathApproximations
public import P.ZeroEstimates.W.WeightedRationalApproximantAssembly
public import P.ZeroEstimates.I.IndependentDigitFamiliesAndEntropy
public import P.ZeroEstimates.P.PrimeWeightingSelectionAndConstruction
public import P.ZeroEstimates.P.PathApproximationBoxSumsAndReductions

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.IsAdmissibleZeta.WittInputsSetup

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.IsAdmissibleZeta

private theorem box_sum_path_approx {w : ZeroEstimates.Setup2} {σ : Type} [Fintype σ] (x : σ → w.A.M.F)
    {T G e : ℝ} (c₁ : ℕ) (hT : 100 ≤ T) (hTCubedLeG : T ^ (c₁ + 3) ≤ G) (hcard : (Fintype.card σ : ℝ) ≤ T)
    (he : e ≤ (T ^ (c₁ + 3))⁻¹) (hx0 : ∀ i, (x i).mean2 = 0) (hx : ∀ i, w.PathApproximation (x i) G G e) :
    w.PathApproximation (coneSum Finset.univ x) (8 * G ^ 2) (10 ^ 6 * G ^ 6) (T ^ (c₁ + 1))⁻¹ := by
  classical
  have hOneLeT5 : (1 : ℝ) ≤ T := by linarith
  have hTPos4 : (0 : ℝ) < T := by linarith
  have hTLePow : T ≤ T ^ (c₁ + 3) := le_self_pow₀ hOneLeT5 (by omega)
  have hTLeG2 : T ≤ G := hTLePow.trans hTCubedLeG
  have hGNonneg : 0 < G := by linarith
  have hpos : 0 < T ^ (c₁ + 3) := by positivity
  obtain ⟨e₀, he₀⟩ : ∃ e₀ : ℝ, e₀ = (T ^ (c₁ + 3))⁻¹ := ⟨_, rfl⟩
  have hE0Pos : 0 < e₀ := by rw [he₀]; positivity
  have hE0LeOne : e₀ ≤ 1 := by rw [he₀]; exact inv_le_one_of_one_le₀ (one_le_pow₀ hOneLeT5)
  obtain ⟨N, hNDef⟩ : ∃ N : ℕ, N = Fintype.card σ + 1 := ⟨_, rfl⟩
  have hN1 : (1 : ℝ) ≤ N := by
    rw [hNDef]; push_cast; linarith [(Nat.cast_nonneg (Fintype.card σ) : (0 : ℝ) ≤ _)]
  have hN2 : (N : ℝ) ≤ 2 * T := by rw [hNDef]; push_cast; linarith
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = N * (G + 2) := ⟨_, rfl⟩
  have hS0 : 0 < S := by rw [hS]; positivity
  have hSLe : S ≤ 4 * G ^ 2 := by
    rw [hS]
    calc (N : ℝ) * (G + 2) ≤ (2 * G) * (2 * G) := by gcongr <;> linarith
      _ = 4 * G ^ 2 := by ring
  have hS1 : 1 ≤ S := by rw [hS]; nlinarith
  have hLogLe : Real.log (2 * S / e₀) ≤ 8 * G ^ 3 := by
    have hq : 2 * S / e₀ = 2 * S * T ^ (c₁ + 3) := by rw [he₀, div_inv_eq_mul]
    rw [hq]
    have h1 := Real.log_le_sub_one_of_pos (show 0 < 2 * S * T ^ (c₁ + 3) by positivity)
    have h2 : 2 * S * T ^ (c₁ + 3) ≤ 2 * (4 * G ^ 2) * G := by gcongr
    nlinarith
  have hLogNonneg : 0 ≤ Real.log (2 * S / e₀) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ hE0Pos]
    linarith
  obtain ⟨ω, -, -, hΛ, -⟩ := exists_log_weighting_of_window (x := max (10 ^ 6)
      (8 * S * (N : ℝ) ^ 3 * ((N : ℝ) * G + 2000 * N * S * Real.log (2 * S / e₀)) / (1 / 2 : ℝ) ^ 3))
      (le_max_left _ _)
  have hsum := (w.weighted_box_sum_path_approx Finset.univ (N := N) (by rw [hNDef]; simp) (by rw [hNDef]; omega) x
    (fun _ => 1) ω (R₀ := G) (B₀ := G) (e₀ := e₀) (e₁ := 1 / 2) (S := S) (fun i _ => hx0 i)
    (fun i _ => Setup2.PathApproximation.mono w (hx i) le_rfl le_rfl (he.trans he₀.symm.le)) (fun _ _ => le_rfl)
    (by linarith) hGNonneg.le hE0Pos hE0LeOne (by norm_num) hS ((le_max_right _ _).trans hΛ)).1
  simp only [one_smul] at hsum
  refine Setup2.PathApproximation.mono w hsum (by linarith) ?_ ?_
  · have hNLe : (N : ℝ) ≤ 2 * G := by linarith
    have h1 : (N : ℝ) * G ≤ 2 * G ^ 6     := by
      have : G ^ 2 ≤ G ^ 6 := pow_le_pow_right₀ (by linarith) (by norm_num)
      nlinarith
    have h2 : 2000 * (N : ℝ) * S * Real.log (2 * S / e₀) ≤ 2000 * (2 * G) * (4 * G ^ 2) * (8 * G ^ 3) := by
      gcongr
    nlinarith
  · have hp : T ^ (c₁ + 3) = T ^ (c₁ + 1) * T ^ 2 := by rw [← pow_add]
    have hp0 : 0 < T ^ (c₁ + 1) := by positivity
    calc 20 * (N : ℝ) * e₀ ≤ 20 * (2 * T) * e₀ := by gcongr
      _ = (T ^ (c₁ + 1))⁻¹ * (40 / T) := by rw [he₀, hp]; field_simp; ring
      _ ≤ (T ^ (c₁ + 1))⁻¹ * 1 := by
          gcongr
          rw [div_le_one hTPos4]; linarith
      _ = (T ^ (c₁ + 1))⁻¹ := mul_one _

private theorem pow_le_and_error_le_of_harmonic_balance {c c₁ : ℕ} (hc : c₁ + 5 ≤ c) {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} (hR : ScaleConditions2 c sc g)
    (hG : (g.β * sc.T) ^ c ≤ sc.G) : sc.T ^ (c₁ + 5) ≤ sc.G ∧ sc.e ≤ (sc.T ^ (c₁ + 3))⁻¹ := by
  have hOneLeT5 : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_T]
  unfold ScaleConditions2 GridParameters at hR
  obtain ⟨⟨he, -⟩, -, -, hβ, -⟩ := hR
  have hOneLeBeta : 1 ≤ g.β := (one_le_pow₀ hOneLeT5).trans hβ
  have h1 : sc.T ^ (c₁ + 5) ≤ sc.T ^ c := pow_le_pow_right₀ hOneLeT5 hc
  have h2 : sc.T ^ c ≤ (g.β * sc.T) ^ c :=
    pow_le_pow_left₀ (by linarith) (le_mul_of_one_le_left (by linarith) hOneLeBeta) c
  refine ⟨h1.trans (h2.trans hG), he.trans ?_⟩
  exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hOneLeT5 (by omega))

private theorem sheared_family_path_approx {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {Pl Rest σ : Type} [Fintype σ] [DecidableEq σ]
    (e : PairDecomposition Pl Rest σ) {Q : σ → ℕ} [∀ α, NeZero (Q α)] {st : σ → ℕ → ℝ → ℝ≥0}
    (J : ∀ α, w.VanishingWeights sc (Q α) (st α)) (u : ℤ) (c₁ : ℕ) (hT : 100 ≤ sc.T) (hTCubedLeG : sc.T ^ (c₁ + 3) ≤ sc.G)
    (hcard : (Fintype.card σ : ℝ) ≤ sc.T) (he : sc.e ≤ (sc.T ^ (c₁ + 3))⁻¹) (X : SampleDomain → Box Q) (hX : Uniform2 X) :
    w.PathApproximation ((shearedFamily e (fun α => (J α).toRationalApproximantFamily.toStructuralData) u).Y X) (8 * sc.G ^ 2) (10 ^ 6 * sc.G ^ 6)
      (sc.T ^ (c₁ + 1))⁻¹ := by
  classical
  have hY : Uniform2 fun o => e.shearMatrix u (X o) := TransferCertificate.nondegenerate_comp_balanced (e.shear_matrix_balanced u) X hX
  have hNondegShear : ∀ α, Uniform2 fun o => e.shearMatrix u (X o) α :=
    ((nondegenerate_family_iff (E := fun α o => e.shearMatrix u (X o) α)).mp hY).1
  exact box_sum_path_approx (fun α => (J α).Y fun o => e.shearMatrix u (X o) α) c₁ hT hTCubedLeG hcard he
    (fun α => (J α).mean _ (hNondegShear α)) (fun α => (J α).approx _ (hNondegShear α))

private theorem card_le_of_le_rpow_one_div_hundred {sc : InfiniteDepthScaling} {σ : Type} [Fintype σ]
    (h : (Fintype.card σ : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100)) : (Fintype.card σ : ℝ) ≤ sc.T := by
  have hOneLeT5 : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_T]
  refine h.trans ?_
  simpa using Real.rpow_le_rpow_of_exponent_le hOneLeT5 (show (1 : ℝ) / 100 ≤ 1 by norm_num)

theorem sheared_witt_inputs (hS : BandApproximantExists) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), ScaleConditions2 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl Rest σ : Type} [Fintype Pl] [Fintype Rest] [Fintype σ] [DecidableEq σ] (e : PairDecomposition Pl Rest σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      LevelInductionData c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.VanishingWeights sc (Q α) (st α)) (u : ℤ), (|u| : ℝ) ≤ H →
      TransferCertificate.HasUniformPathApproximation (shearedFamily e (fun α => (J α).toRationalApproximantFamily.toStructuralData) u) (sc.G ^ 4) (sc.G ^ 20) (sc.T ^ c₁)⁻¹ := by
  refine ⟨c₁ + 5, ?_⟩
  intro c hc w sc g hR hG Pl Rest σ _ _ _ _ e st m l L q₀ N Q _ _ H hC J u _ X hX
  have hT := sc.hundred_le_T
  have hOneLeT5 : (1 : ℝ) ≤ sc.T := by linarith
  obtain ⟨hTPowLeG5, he⟩ := pow_le_and_error_le_of_harmonic_balance hc hR hG
  have hTCubedLeG : sc.T ^ (c₁ + 3) ≤ sc.G := (pow_le_pow_right₀ hOneLeT5 (by omega)).trans hTPowLeG5
  have hG : 100 ≤ sc.G := (le_self_pow₀ hOneLeT5 (by omega)).trans hTCubedLeG |>.trans' hT
  have h := sheared_family_path_approx e J u c₁ hT hTCubedLeG (card_le_of_le_rpow_one_div_hundred hC.card_le) he X hX
  refine Setup2.PathApproximation.mono w h ?_ ?_ ?_
  · have hGSqGe : 100 ≤ sc.G ^ 2 := by nlinarith
    have h4 : sc.G ^ 4 = sc.G ^ 2 * sc.G ^ 2 := by ring
    rw [h4]
    nlinarith
  · have hHundredPowLeGPow : (100 : ℝ) ^ 14 ≤ sc.G ^ 14 := pow_le_pow_left₀ (by norm_num) hG 14
    have hGPowSixNonneg : 0 ≤ sc.G ^ 6 := by positivity
    have : sc.G ^ 20 = sc.G ^ 6 * sc.G ^ 14 := by ring
    rw [this]
    nlinarith
  · exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hOneLeT5 (by omega))

theorem opposite_witt_inputs (hS : BandApproximantExists) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), ScaleConditions2 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl Rest σ : Type} [Fintype Pl] [Fintype Rest] [Fintype σ] [DecidableEq σ] (e : PairDecomposition Pl Rest σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      LevelInductionData c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.VanishingWeights sc (Q α) (st α)) (u : ℤ), (|u| : ℝ) ≤ H →
      TransferCertificate.HasUniformPathApproximation (GradedFamilies2.reweightedShearedFamily e (fun α => (J α).toRationalApproximantFamily.toStructuralData) u N) (sc.G ^ 4) (sc.G ^ 20) (sc.T ^ c₁)⁻¹ := by
  classical
  refine ⟨c₁ + 5, ?_⟩
  intro c hc w sc g hR hG Pl Rest σ _ _ _ _ e st m l L q₀ N Q _ _ hQBound hC J u _ X hX
  have hT := sc.hundred_le_T
  have hOneLeT5 : (1 : ℝ) ≤ sc.T := by linarith
  have hTPos4 : (0 : ℝ) < sc.T := by linarith
  obtain ⟨hTPowLeG5, he⟩ := pow_le_and_error_le_of_harmonic_balance hc hR hG
  have hTCubedLeG : sc.T ^ (c₁ + 3) ≤ sc.G := (pow_le_pow_right₀ hOneLeT5 (by omega)).trans hTPowLeG5
  have hTFifthLeG : sc.T ^ 5 ≤ sc.G := (pow_le_pow_right₀ hOneLeT5 (by omega)).trans hTPowLeG5
  have hTLeG3 : sc.T ≤ sc.G := (le_self_pow₀ hOneLeT5 (by omega)).trans hTFifthLeG
  have hTenPowLeG : (10 : ℝ) ^ 10 ≤ sc.G := by
    refine le_trans ?_ hTFifthLeG
    calc (10 : ℝ) ^ 10 = 100 ^ 5 := by norm_num
      _ ≤ sc.T ^ 5 := pow_le_pow_left₀ (by norm_num) hT 5
  have hcard := card_le_of_le_rpow_one_div_hundred hC.card_le
  have hAdd : Uniform2 fun o => liftAdd (X o).1 (X o).2 := TransferCertificate.nondegenerate_comp_balanced shiftAdd_isBalanced X hX
  have hA := sheared_family_path_approx e J u c₁ hT hTCubedLeG hcard he _ hAdd
  have hfst : Uniform2 fun o => (X o).1 := TransferCertificate.nondegenerate_comp_balanced TransferCertificate.fst_isBalanced X hX
  have hH : H (fun o => (X o).1) ≤ sc.T ^ 2 := by
    have h1 := ZeroEstimates.entropy_le_log_card hfst.1
    have hCardBox : (Fintype.card (WeightedStepFiberCompatibility.Box Q) : ℝ) = ∏ α, (Q α : ℝ) := by
      simp [WeightedStepFiberCompatibility.Box, Fintype.card_pi, ZMod.card]
    have h2 : Real.log (∏ α, (Q α : ℝ)) = ∑ α, Real.log (Q α) :=
      Real.log_prod (fun α _ => by exact_mod_cast (NeZero.ne (Q α)))
    have h3 : ∑ α, Real.log (Q α) ≤ Fintype.card σ * (sc.T / 100) := by
      have := Finset.sum_le_card_nsmul Finset.univ (fun α => Real.log (Q α)) (sc.T / 100)
        (fun α _ => hC.hLogQLe6 α)
      simpa [nsmul_eq_mul] using this
    rw [hCardBox, h2] at h1
    have h4 : (Fintype.card σ : ℝ) * (sc.T / 100) ≤ sc.T * (sc.T / 100) := by gcongr
    nlinarith
  have hGNonneg : 0 < sc.G := by linarith
  have hOneLeG : 1 ≤ sc.G := by linarith
  have hGLeCube : sc.G ≤ sc.G ^ 3 := le_self_pow₀ hOneLeG (by norm_num)
  obtain ⟨ω, -, -, hΛ, -⟩ := exists_log_weighting_of_window (x := max (10 ^ 6) ((sc.G ^ 24) ^ 140)) (le_max_left _ _)
  have hr : TransferCertificate.ModulusTransfer.ScaleConditions2 (sc.G ^ 24) (sc.G ^ 3) (1 / (4 * sc.G ^ 3)) := by
    refine ⟨by linarith, le_of_eq (by ring), le_rfl, ?_, ⟨ω, (le_max_right _ _).trans hΛ⟩⟩
    rw [div_le_one (by positivity)]
    linarith
  have hB := TransferCertificate.ModulusTransfer.approx_add_smul_partition hr hA (by nlinarith) (by
      have hConstLeGPow : (4 * 10 ^ 6 : ℝ) ≤ sc.G ^ 18 :=
        le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hTenPowLeG 18)
      have : sc.G ^ 24 = sc.G ^ 6 * sc.G ^ 18 := by ring
      rw [this]
      nlinarith [pow_pos hGNonneg 6])
    1 (by simpa using one_le_pow₀ hOneLeG) hfst.1 (σ := sc.T) hOneLeT5 (by linarith) hH (η := 1 / sc.G ^ 24) le_rfl
    (div_le_one_of_le₀ (one_le_pow₀ hOneLeG) (by positivity))
  simp only [NNReal.coe_one, one_mul] at hB
  refine Setup2.PathApproximation.mono w hB ?_ ?_ ?_
  ·
    have hq : sc.T / (1 / (4 * sc.G ^ 3)) = 4 * sc.T * sc.G ^ 3 := by rw [one_div, div_inv_eq_mul]; ring
    have hLogGLe5 : Real.log sc.G ≤ sc.G := (Real.log_le_sub_one_of_pos hGNonneg).trans (by linarith)
    have h5 : 4 * sc.T * sc.G ^ 3 ≤ sc.G ^ 5 := by
      have : sc.G ^ 5 = sc.G * sc.G * sc.G ^ 3 := by ring
      rw [this]
      gcongr
      linarith
    have hl : Real.log (sc.T / (1 / (4 * sc.G ^ 3))) ≤ 5 * sc.G := by
      rw [hq]
      calc Real.log (4 * sc.T * sc.G ^ 3) ≤ Real.log (sc.G ^ 5) := Real.log_le_log (by positivity) h5
        _ = 5 * Real.log sc.G := by rw [Real.log_pow]; norm_num
        _ ≤ 5 * sc.G := by linarith
    have hOneAddLogNonneg : 0 ≤ 1 + Real.log (sc.T / (1 / (4 * sc.G ^ 3))) := by
      have : 0 ≤ Real.log (sc.T / (1 / (4 * sc.G ^ 3))) := by
        rw [hq]; apply Real.log_nonneg; nlinarith [one_le_pow₀ (n := 3) hOneLeG]
      linarith
    have hR1 : 20 * sc.T * (1 + Real.log (sc.T / (1 / (4 * sc.G ^ 3)))) ≤ 20 * sc.G * (6 * sc.G) := by
      gcongr
      linarith
    have hη : 1 / sc.G ^ 24 ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ hOneLeG) (by positivity)
    have hGSqGe : 1000 ≤ sc.G ^ 2 := by nlinarith
    have h4 : sc.G ^ 4 = sc.G ^ 2 * sc.G ^ 2 := by ring
    rw [h4]
    nlinarith
  ·
    have hLogGLe5 : Real.log sc.G ≤ sc.G := (Real.log_le_sub_one_of_pos hGNonneg).trans (by linarith)
    have hl : Real.log (sc.G ^ 24) ≤ 24 * sc.G := by rw [Real.log_pow]; push_cast; linarith
    have h7 : (10 : ℝ) ^ 9 ≤ sc.G ^ 7 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hTenPowLeG 7)
    have hGPowThirteenNonneg : 0 ≤ sc.G ^ 13 := by positivity
    have e1 : 10 ^ 6 * sc.G ^ 6 ≤ 10 ^ 6 * sc.G ^ 13 := by
      gcongr
      · norm_num
    have e2 : 2 * 10 ^ 6 * (sc.G ^ 3) ^ 4 * Real.log (sc.G ^ 24) ≤ 2 * 10 ^ 6 * (sc.G ^ 3) ^ 4 * (24 * sc.G) := by
      gcongr
    have hExpEqPow2 : (2 * 10 ^ 6 * (sc.G ^ 3) ^ 4 * (24 * sc.G) : ℝ) = 48 * 10 ^ 6 * sc.G ^ 13 := by ring
    have hMulEq12 : sc.G ^ 20 = sc.G ^ 13 * sc.G ^ 7 := by ring
    rw [hMulEq12]
    nlinarith
  ·
    have ht : 0 < (sc.T ^ c₁)⁻¹ := by positivity
    have e1 : (sc.T ^ (c₁ + 1))⁻¹ ≤ (sc.T ^ c₁)⁻¹ * 100⁻¹ := by
      rw [pow_succ, mul_inv]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ (by norm_num) hT) ht.le
    have e2 : 1 / sc.G ≤ (sc.T ^ c₁)⁻¹ * 100⁻¹ := by
      rw [one_div]
      refine (inv_anti₀ (by positivity) hTPowLeG5).trans ?_
      rw [pow_add, mul_inv]
      refine mul_le_mul_of_nonneg_left (inv_anti₀ (by norm_num) ?_) ht.le
      exact hT.trans (le_self_pow₀ hOneLeT5 (by norm_num))
    have hExpEqPow2 : 1 / (4 * sc.G ^ 3) ≤ 1 / sc.G := one_div_le_one_div_of_le hGNonneg (by linarith)
    have hMulEq12 : 1 / sc.G ^ 24 ≤ 1 / sc.G := one_div_le_one_div_of_le hGNonneg (le_self_pow₀ hOneLeG (by norm_num))
    linarith

end ZetaTheory.IsAdmissibleZeta.WittInputsSetup
