/- Reading edition
Combines Lipschitz continuity of the pairing on zero-volume elements, a companion norm
bound, and elementary real power-and-logarithm inequalities to establish an asymptotic
theorem for parameter configurations.
-/

module

public import P.Zeta.R.RefinedSetupPiecesAndOutputs
public import P.Zeta.N.NormalizedModelIdentities
public import P.Zeta.Z.ZeroDensityRefinedBounds
public import P.Zeta.S.ShiftedPairAndPartNormBounds
public import P.Zeta.G.GatheredSumTaggedDecomposition
public import P.Zeta.S.SliceRestrictionAndDigitInvariance
public import P.Auxiliary.C.CenteredFiltrationDistanceSplitting
public import P.ZeroEstimates.C.CenteredBusemannDefectBounds

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ZetaTheory.LocalCoverBounds

open ZeroEstimates ZeroEstimates.Field AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem abs_b_sub_le_of_volume_zero {h : LocalExpansionData L} {c : PermutingSymmetry h.toExt} {p : Place2 L} (S : ImportedHeightTransferSite h c p) (y y' : h.W.M.F) {n : S.X}
    (hn : S.volume3 n = 0) : |S.b y n - S.b y' n| ≤ dist y y' * dist n ImportedChain.o := by
  have hLogSum5 : AuxiliaryTheory.mass2 (h.W.M.Sub Unit) = 1 := by rw [FiniteRankModel.lattice_unitDim_eq]; exact h.W.mass
  have key := (S.stageFactor.center_properties y y').2.2.2.2 n ImportedChain.o hn S.stageFactor.height_origin
  rw [S.stageFactor.busemann_origin, S.stageFactor.busemann_origin, sub_zero, sub_zero] at key
  exact key.trans (mul_le_mul_of_nonneg_right (AuxiliaryTheory.Filtration2.dist_truncation_le hLogSum5 y y') dist_nonneg)

theorem dist_nu_origin_le_norm {h : LocalExpansionData L} {c : PermutingSymmetry h.toExt} {p : Place2 L} (S : ImportedHeightTransferSite h c p) (y : h.W.M.F) :
    dist (S.nu2 y) ImportedChain.o ≤ norm2 y := by
  have hLogSum5 : AuxiliaryTheory.mass2 (h.W.M.Sub Unit) = 1 := by rw [FiniteRankModel.lattice_unitDim_eq]; exact h.W.mass
  exact le_trans (le_of_eq (S.stageFactor.dist_center_origin y)) (AuxiliaryTheory.Filtration2.norm_truncation_le hLogSum5 y)

theorem pow_120_le_rpow {x a : ℝ} (hx : 1 ≤ x) (ha : 0 ≤ a) : x ^ (120 : ℕ) ≤ x ^ (4 * (a + 30)) := by
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le hx (by push_cast; linarith)

theorem ceil_mul_log_sq_bounds {x : ℝ} (hx : 16 ≤ x) :
    ⌈x⌉₊ ≤ ⌈x * Real.log x ^ 2⌉₊ ∧ ((⌈x * Real.log x ^ 2⌉₊ : ℕ) : ℝ) ≤ 2 * x ^ 3 := by
  have hx0 : 0 < x := by linarith
  have hOneLeLogX : 1 ≤ Real.log x := by
    have h := Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9] : Real.exp 1 ≤ x)
    rwa [Real.log_exp] at h
  have hLogXLeX : Real.log x ≤ x := by linarith [Real.log_le_sub_one_of_pos hx0]
  have hsq : 1 ≤ Real.log x ^ 2 := by nlinarith
  have hLogSqLeXSq : Real.log x ^ 2 ≤ x ^ 2 := by nlinarith
  refine ⟨Nat.ceil_mono (by nlinarith), ?_⟩
  have hc := Nat.ceil_lt_add_one (by positivity : 0 ≤ x * Real.log x ^ 2)
  have hx3 : x * Real.log x ^ 2 ≤ x ^ 3 := by nlinarith
  have h1 : 1 ≤ x ^ 3 := one_le_pow₀ (by linarith)
  linarith

theorem mul_le_of_sq_and_sqrt_bounds {x I d r s : ℝ} (hx : 16 ≤ x) (hI : 0 ≤ I) (hr0 : 0 ≤ r) (hs : 0 ≤ s)
    (hDSqBound2 : d ^ 2 ≤ I * x ^ (-25 : ℝ)) (hr : r ≤ s * Real.sqrt I * x ^ 2) :
    d * r ≤ I * s * x ^ (-8 : ℝ) / 8 := by
  have hx0 : 0 < x := by linarith
  have hu : x ^ (-25 : ℝ) = (x ^ (-(25 : ℝ) / 2)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; norm_num
  have h0 : 0 ≤ Real.sqrt I * x ^ (-(25 : ℝ) / 2) := by positivity
  have hDLeSqrtIPow : d ≤ Real.sqrt I * x ^ (-(25 : ℝ) / 2) := by
    have h2 : d ^ 2 ≤ (Real.sqrt I * x ^ (-(25 : ℝ) / 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hI, ← hu]; exact hDSqBound2
    nlinarith
  have hNegPowMulSqLe : x ^ (-(25 : ℝ) / 2) * x ^ 2 ≤ x ^ (-8 : ℝ) / 8 := by
    have h2 : x ^ 2 = x ^ (2 : ℝ) := by rw [← Real.rpow_natCast]; norm_num
    have hSixteenLeXPow : 16 ≤ x ^ ((5 : ℝ) / 2) := by
      calc (16 : ℝ) ≤ x := hx
        _ = x ^ (1 : ℝ) := (Real.rpow_one x).symm
        _ ≤ x ^ ((5 : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have hNegPowFactorization : x ^ (-(25 : ℝ) / 2) * x ^ (2 : ℝ) = x ^ (-8 : ℝ) * (x ^ ((5 : ℝ) / 2))⁻¹ := by
      rw [← Real.rpow_add hx0, ← Real.rpow_neg hx0.le, ← Real.rpow_add hx0]; norm_num
    have hinv : (x ^ ((5 : ℝ) / 2))⁻¹ ≤ 1 / 8 := by
      rw [inv_eq_one_div]
      exact (one_div_le_one_div_of_le (by norm_num) hSixteenLeXPow).trans (by norm_num)
    have hNegEightPowNonneg : 0 ≤ x ^ (-8 : ℝ) := by positivity
    rw [h2, hNegPowFactorization]
    nlinarith
  have hSqrtIRelation : Real.sqrt I * Real.sqrt I = I := Real.mul_self_sqrt hI
  calc d * r ≤ (Real.sqrt I * x ^ (-(25 : ℝ) / 2)) * (s * Real.sqrt I * x ^ 2) :=
        mul_le_mul hDLeSqrtIPow hr hr0 h0
    _ = (Real.sqrt I * Real.sqrt I) * s * (x ^ (-(25 : ℝ) / 2) * x ^ 2) := by ring
    _ = (I * s) * (x ^ (-(25 : ℝ) / 2) * x ^ 2) := by rw [hSqrtIRelation]
    _ ≤ (I * s) * (x ^ (-8 : ℝ) / 8) := mul_le_mul_of_nonneg_left hNegPowMulSqLe (by positivity)
    _ = I * s * x ^ (-8 : ℝ) / 8 := by ring

theorem beta_Z_inv_sq_le_error {x Z q₀ P I exponentBound h β : ℝ} (hx : 16 ≤ x) (hDataZ : x ^ (120 : ℕ) ≤ Z) (hq₀ : 1 ≤ q₀)
    (hP : P ≤ q₀ ^ 2) (hP0 : 0 < P) (hI : 1 ≤ I) (hPrimePowDivQLe : 1 ≤ exponentBound) (hh : 0 < h) (hβ : β = h * x / q₀ ^ 3) :
    β * Z * (Z ^ 2)⁻¹ ≤ I * (exponentBound * (h * x) / P) * x ^ (-8 : ℝ) / 8 := by
  have hx0 : 0 < x := by linarith
  have hXPowEightPos : 0 < x ^ 8 := by positivity
  have hEightMulXPowLeZ : 8 * x ^ 8 ≤ Z := by
    have hsplit : x ^ (120 : ℕ) = x ^ 8 * x ^ 112 := by rw [← pow_add]
    have hEightLeXPow : 8 ≤ x ^ 112 := le_trans (by linarith) (le_self_pow₀ (by linarith : (1 : ℝ) ≤ x) (by norm_num))
    nlinarith
  have hZPos : 0 < Z := by linarith
  have hQNonneg2 : 0 < q₀ := by linarith
  have hneg : x ^ (-8 : ℝ) = (x ^ 8)⁻¹ := by rw [Real.rpow_neg hx0.le]; norm_cast
  have hq3 : q₀ ^ 2 ≤ q₀ ^ 3 := pow_le_pow_right₀ hq₀ (by norm_num)
  have hlhs : β * Z * (Z ^ 2)⁻¹ = h * x / (q₀ ^ 3 * Z) := by rw [hβ]; field_simp
  rw [hlhs, hneg]
  have hc : P * (8 * x ^ 8) ≤ q₀ ^ 3 * Z := mul_le_mul (hP.trans hq3) hEightMulXPowLeZ (by positivity) (by positivity)
  calc h * x / (q₀ ^ 3 * Z) ≤ h * x / (P * (8 * x ^ 8)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hc
    _ ≤ (I * exponentBound) * (h * x / (P * (8 * x ^ 8))) := le_mul_of_one_le_left (by positivity) (by nlinarith)
    _ = I * (exponentBound * (h * x) / P) * (x ^ 8)⁻¹ / 8 := by field_simp

theorem scaled_sqrt_I_le_Z_mul_T {x Z T q₀ P I exponentBound h a : ℝ} (hx : 16 ≤ x) (ha : 0 ≤ a)
    (hDataZ : q₀ ^ 3 * x ^ (4 * (a + 30)) ≤ Z) (hT : Z ≤ T) (hq₀ : 1 ≤ q₀) (hP : 1 ≤ P) (hI1 : 1 ≤ I)
    (hI : I ≤ x ^ a) (hCastNonneg : 0 ≤ exponentBound) (hPrimePowDivQLe : exponentBound ≤ 2 * x ^ 3) (hh : 0 < h) :
    exponentBound * (h * x) / P * Real.sqrt I * x ^ 2 ≤ h * x / q₀ ^ 3 * Z * T := by
  have hx0 : 0 < x := by linarith
  have hQNonneg2 : 0 < q₀ := by linarith
  have hq3 : 0 < q₀ ^ 3 := by positivity
  have hhx : 0 < h * x := by positivity
  have hSqrtIRelation : Real.sqrt I ≤ I := by
    nlinarith [Real.sq_sqrt (by linarith : (0 : ℝ) ≤ I), Real.sqrt_nonneg I]
  have hxa : 0 < x ^ a := Real.rpow_pos_of_pos hx0 a
  have hXPowSplit : x ^ (4 * (a + 30)) = x ^ a * x ^ (3 * a + 120) := by
    rw [← Real.rpow_add hx0]; ring_nf
  have h120 : x ^ (120 : ℕ) ≤ x ^ (3 * a + 120) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by push_cast; linarith)
  have h5 : 2 * x ^ 5 ≤ x ^ (120 : ℕ) := by
    have hsplit : x ^ (120 : ℕ) = x ^ 5 * x ^ 115 := by rw [← pow_add]
    have hTwoLeXPow : 2 ≤ x ^ 115 := le_trans (by linarith) (le_self_pow₀ (by linarith : (1 : ℝ) ≤ x) (by norm_num))
    have : 0 < x ^ 5 := by positivity
    nlinarith
  have hXPowLeZDivQCube : x ^ (4 * (a + 30)) ≤ Z / q₀ ^ 3 := by rw [le_div_iff₀ hq3]; linarith
  have hOneLeT : 1 ≤ T := by
    have : 1 ≤ q₀ ^ 3 * x ^ (4 * (a + 30)) := by
      have h1 : 1 ≤ q₀ ^ 3 := one_le_pow₀ hq₀
      have h2 : 1 ≤ x ^ (4 * (a + 30)) := Real.one_le_rpow (by linarith) (by linarith)
      nlinarith
    linarith
  have hs0 : 0 ≤ Real.sqrt I := Real.sqrt_nonneg I
  have hZNonneg : 0 ≤ Z := (mul_nonneg hq3.le (Real.rpow_nonneg hx0.le _)).trans hDataZ
  calc exponentBound * (h * x) / P * Real.sqrt I * x ^ 2 ≤ exponentBound * (h * x) * I * x ^ 2 := by
        have : exponentBound * (h * x) / P ≤ exponentBound * (h * x) := div_le_self (by positivity) hP
        gcongr
    _ ≤ 2 * x ^ 3 * (h * x) * x ^ a * x ^ 2 := by gcongr
    _ = (h * x) * (x ^ a * (2 * x ^ 5)) := by ring
    _ ≤ (h * x) * (x ^ a * x ^ (3 * a + 120)) := by gcongr; linarith
    _ = (h * x) * x ^ (4 * (a + 30)) := by rw [hXPowSplit]
    _ ≤ (h * x) * (Z / q₀ ^ 3) := by gcongr
    _ ≤ (h * x) * (Z / q₀ ^ 3) * T :=
        le_mul_of_one_le_right (mul_nonneg hhx.le (div_nonneg hZNonneg hq3.le)) hOneLeT
    _ = h * x / q₀ ^ 3 * Z * T := by ring

theorem exists_threshold_of_band_approximant2 (hH : ZeroEstimates.Field.Quantitative2.BandApproximantExists L) :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ bound5 : ℕ, c₀ ≤ bound5 → ∀ (windowProfileFamily2 upperExponent c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (Support2 : ZeroDensityData L β₀ A a c B) (R : RefinedSetup Support2 K₀ Q cH windowProfileFamily2 bound5 upperExponent), x₀ ≤ Support2.x →
    ∀ p ∈ R.attachedLargePrimeSupport, ∀ v : Fin Support2.I → ZeroDensityData2.WeightProfile L, (∀ b, (R.L' p).admissibleWeight Support2.exponentBound (Support2.scaledWeightPerPrime p.1) (v b)) →
    ∀ (X : R.ComponentIndex2 → SampleDomain → ResidueVector Support2.w.D Support2.q) (blockPoints : Fin Support2.I → SampleDomain → ResidueVector Support2.w.D R.q'), R.inputsNondegenerate X blockPoints →
      haveI := Support2.qNeZero
      ∑ k, (R.chain2 p.1).b (R.ℛ.evalOrZero ((R.L' p).weightLevelSet ((R.L' p).flat Support2.a₀ (R.S k))) Support2.q (X k))
          ((R.chain2 p.1).nu2 (R.boxWithWeightedPartition p.1 p.2 v X blockPoints)) - Support2.I * Support2.scaledWeightPerPrime p.1 * Support2.x ^ (-8 : ℝ) / 4 ≤
        (R.chain2 p.1).b (R.gatheredBoxSum X) ((R.chain2 p.1).nu2 (R.boxWithWeightedPartition p.1 p.2 v X blockPoints)) := by
  intro β₀ A a K₀ Q cH
  obtain ⟨cS, hS⟩ := ZetaTheory.GatheredSumEstimates.gatheredSum_b_lower_bound (L := L) 1 2
  obtain ⟨cF, hF⟩ := ZetaTheory.RefinedSetup.normalized_model_identities (L := L) β₀ A a K₀ Q cH
  obtain ⟨cD, hD⟩ := ZetaTheory.RefinedSetupBounds.refined_setup_estimate (L := L) β₀ A a K₀ Q cH
  obtain ⟨cP, hP⟩ := ZetaTheory.OutputNormBounds.shiftedPair_norm_le (L := L) β₀ A a K₀ Q cH
  refine ⟨max (max cS cF) (max (max cD cP) 1), fun bound5 hMaxLeBound windowProfileFamily2 upperExponent c B => ?_⟩
  have hCSLeBound : cS ≤ bound5 := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hMaxLeBound
  have hCFLeBound : cF ≤ bound5 := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hMaxLeBound
  have hCDLeBound : cD ≤ bound5 :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)) hMaxLeBound
  have hCPLeBound : cP ≤ bound5 :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)) hMaxLeBound
  have hOneLeBound : 1 ≤ bound5 := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hMaxLeBound
  obtain ⟨thresholdF, hxF⟩ := hF bound5 hCFLeBound windowProfileFamily2 upperExponent c B
  obtain ⟨thresholdD, hxD⟩ := hD bound5 hCDLeBound windowProfileFamily2 upperExponent c B
  obtain ⟨thresholdP, hxP⟩ := hP bound5 hCPLeBound windowProfileFamily2 upperExponent c B
  refine ⟨max (max thresholdF thresholdD) (max thresholdP 16), ?_⟩
  intro Support2 R hx p hp v hv X blockPoints hXAux
  have := Support2.qNeZero
  have hThresholdFLeX : thresholdF ≤ Support2.x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hThresholdDLeX : thresholdD ≤ Support2.x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hThresholdPLeX : thresholdP ≤ Support2.x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hSixteenLeX : 16 ≤ Support2.x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  have hx0 : 0 < Support2.x := by linarith
  obtain ⟨hFInitial, -, -, -, hFAux, -, -, -, -, -, hcard, -⟩ := hxF Support2 R hThresholdFLeX
  have hp' := hp
  simp only [RefinedSetup.attachedLargePrimeSupport, Finset.mem_filter, Finset.mem_attach, true_and] at hp'
  have hPrimeLeQSq : ((p.1.1.P : ℕ) : ℝ) ≤ (R.q₀ : ℝ) ^ 2 := by
    rcases (R.mem_supp p.1).1 p.2 with h | h
    · exact_mod_cast h.2
    · exfalso; have := R.hQK0; omega
  have h5 : 5 ≤ (p.1.1.P : ℕ) := (R.L' p).primeBound
  have hP1 : (1 : ℝ) ≤ ((p.1.1.P : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ (p.1.1.P : ℕ))
  have hOneLeQ : (1 : ℝ) ≤ R.q₀ := by exact_mod_cast R.hqZeroPrime.one_lt.le
  have hI1 : (1 : ℝ) ≤ Support2.I := by exact_mod_cast R.I_pos
  have hZPos : (0 : ℝ) < R.Z := by linarith [R.hundred_le]
  have hh : 0 < Support2.h := lt_of_lt_of_le (pow_pos hZPos _) R.hZPowLeH
  have hAutCardPos : 0 < Fintype.card (L ≃ₐ[ℚ] L) := Fintype.card_pos
  have hQCubeMulXPowLeZ : (R.q₀ : ℝ) ^ 3 * Support2.x ^ (4 * (a + 30)) ≤ R.Z := by
    have h1 : (R.q₀ : ℝ) ^ 3 ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) :=
      pow_le_pow_right₀ hOneLeQ (by omega)
    have h2 : 0 ≤ Support2.x ^ (4 * (a + 30)) := by positivity
    exact (mul_le_mul_of_nonneg_right h1 h2).trans R.hZLower
  have hq3 : (1 : ℝ) ≤ (R.q₀ : ℝ) ^ 3 := one_le_pow₀ hOneLeQ
  have hXPowLeZ : Support2.x ^ (120 : ℕ) ≤ R.Z := by
    have h1 := pow_120_le_rpow (by linarith : (1 : ℝ) ≤ Support2.x) R.ha0_2
    exact h1.trans ((le_mul_of_one_le_left (by positivity) hq3).trans hQCubeMulXPowLeZ)
  obtain ⟨hCeilLeN, hNUpper⟩ := ceil_mul_log_sq_bounds hSixteenLeX
  have hCeilXLe : ⌈Support2.x⌉₊ ≤ Support2.exponentBound := hCeilLeN
  have hLeTwoXCube : (Support2.exponentBound : ℝ) ≤ 2 * Support2.x ^ 3 := hNUpper
  have hOneLeN : 1 ≤ Support2.exponentBound := lt_of_lt_of_le (Nat.ceil_pos.2 hx0) hCeilXLe
  have h3 : 2 * Support2.x ^ 3 ≤ Support2.x ^ (120 : ℕ) := by
    have hsplit : Support2.x ^ (120 : ℕ) = Support2.x ^ 3 * Support2.x ^ 117 := by rw [← pow_add]
    have hTwoLeXPow2 : 2 ≤ Support2.x ^ 117 :=
      le_trans (by linarith) (le_self_pow₀ (by linarith : (1 : ℝ) ≤ Support2.x) (by norm_num))
    have : 0 < Support2.x ^ 3 := by positivity
    nlinarith
  have hNLeZ : (Support2.exponentBound : ℝ) ≤ R.Z := (hLeTwoXCube.trans h3).trans hXPowLeZ
  have hSizeParamsAll : ∀ k, (R.L' p).SizeParams Support2.exponentBound ((R.L' p).weightLevelSet ((R.L' p).flat Support2.a₀ (R.S k))) Support2.q := by
    intro k
    unfold ZeroDensityData2.SizeParams
    refine ⟨hOneLeN, ?_, hNLeZ, ?_, hFAux⟩
    · have : (Support2.exponentBound : ℝ) ≤ (R.sc'.n : ℝ) := hNLeZ.trans R.hZLeNPrime
      exact_mod_cast this
    · refine ZetaTheory.ZeroDensityData2.SliceDecomposition.hMapLevels _ (fun τ j => ?_)
      have h := ZetaTheory.ZeroDensityData2.comparison_of_pointwise_bound (hFInitial p (R.pieceBlock k)) ⟨k, rfl⟩ τ j
      have hn : Support2.sc.n ≤ Support2.exponentBound := by rw [Support2.hSieve2.n_eq]; exact hCeilXLe
      exact h.trans hn
  have hJUnfold := hXAux
  unfold RefinedSetup.inputsNondegenerate at hJUnfold
  have hLocalX : (R.L' p).jointlyNondegenerate (q := fun _ => Support2.q) X := by
    unfold ZeroDensityData2.jointlyNondegenerate
    first
      | exact AuxiliaryTheory.PrimeCoordinates.Locality.nondegenerate_fst_of_pair hJUnfold
      | exact AuxiliaryTheory.PrimeCoordinates.nondegenerate_fst_of_pair hJUnfold
      | exact AuxiliaryTheory.PrimeCoordinates.Uniform2.toPaired hJUnfold
  have hPlanWithinBounds2 : (R.L' p).withinBounds cS := ZeroDensityData2.withinBounds.mono hCSLeBound (R.hPlanWithinBounds p.1 p.2)
  have hCardLeZPowOne : (Fintype.card R.ComponentIndex2 : ℝ) ≤ (R.L' p).Z ^ 1 := by rw [pow_one]; exact hcard
  have hvol : (R.chain2 p.1).volume3 ((R.chain2 p.1).nu2 (R.boxWithWeightedPartition p.1 p.2 v X blockPoints)) = 0 :=
    ((R.chain2 p.1).stageFactor.center_properties (R.boxWithWeightedPartition p.1 p.2 v X blockPoints) 0).2.1
  have hr : dist ((R.chain2 p.1).nu2 (R.boxWithWeightedPartition p.1 p.2 v X blockPoints)) ImportedChain.o ≤
      Support2.scaledWeightPerPrime p.1 * Real.sqrt Support2.I * Support2.x ^ 2 :=
    (dist_nu_origin_le_norm _ _).trans (hxP Support2 R hThresholdPLeX p hp v hv X blockPoints hXAux)
  have hBetaPos : 0 < R.β := by
    rw [R.β_eq]; exact div_pos (mul_pos hh hx0) (pow_pos (by linarith) 3)
  have hAEqBetaMulZ : ((R.L' p).A : ℝ) = R.β * R.Z := by
    unfold ZeroDensityData2.A
    have hg : (R.L' p).g.β = R.β := R.hPlanBetaEq p.1 p.2
    rw [hg]
    exact Real.coe_toNNReal _ (mul_pos hBetaPos hZPos).le
  have hZLeT : R.Z ≤ R.sc'.T := by
    have hLocalBounds : bound5 ≤ (R.L' p).depth6 ∧ R.Z ^ bound5 ≤ R.sc'.T ∧ _ := R.hPlanWithinBounds p.1 p.2
    exact (le_self_pow₀ (by linarith [R.hundred_le]) (by omega)).trans hLocalBounds.2.1
  have hWidthDenominatorEq : Support2.scaledWeightPerPrime p.1 = Support2.exponentBound * (Support2.h * Support2.x) / ((p.1.1.P : ℕ) : ℝ) := rfl
  have hT : dist ((R.chain2 p.1).nu2 (R.boxWithWeightedPartition p.1 p.2 v X blockPoints)) ImportedChain.o ≤
      ((R.L' p).A : ℝ) * (R.L' p).sc.T := by
    rw [hAEqBetaMulZ]
    refine hr.trans ?_
    rw [hWidthDenominatorEq, R.β_eq]
    exact scaled_sqrt_I_le_Z_mul_T hSixteenLeX R.ha0_2 hQCubeMulXPowLeZ hZLeT hOneLeQ hP1 hI1 Support2.index_le_pow (Nat.cast_nonneg _) hLeTwoXCube hh
  have h1 : ∑ k, (R.chain2 p.1).b (R.ℛ.evalOrZero ((R.L' p).weightLevelSet ((R.L' p).flat Support2.a₀ (R.S k))) Support2.q (X k))
        ((R.chain2 p.1).nu2 (R.boxWithWeightedPartition p.1 p.2 v X blockPoints)) - ((R.L' p).A : ℝ) * ((R.L' p).Z ^ 2)⁻¹ ≤
      (R.chain2 p.1).b (coneSum Finset.univ fun k =>
          R.ℛ.evalOrZero ((R.L' p).weightLevelSet ((R.L' p).flat Support2.a₀ (R.S k))) Support2.q (X k))
        ((R.chain2 p.1).nu2 (R.boxWithWeightedPartition p.1 p.2 v X blockPoints)) :=
    hS (R.L' p) hPlanWithinBounds2 Support2.exponentBound (fun k => (R.L' p).weightLevelSet ((R.L' p).flat Support2.a₀ (R.S k))) (fun _ => Support2.q) X
      hCardLeZPowOne hSizeParamsAll hLocalX _ hvol hT
  have h2 := abs_b_sub_le_of_volume_zero (R.chain2 p.1) (R.gatheredBoxSum X) (coneSum Finset.univ fun k =>
      R.ℛ.evalOrZero ((R.L' p).weightLevelSet ((R.L' p).flat Support2.a₀ (R.S k))) Support2.q (X k)) hvol
  have h2' := (abs_le.1 h2).1
  have hDSqBound2 := hxD Support2 R hThresholdDLeX p X blockPoints hXAux
  have hWidthDenominatorNonneg : 0 ≤ Support2.scaledWeightPerPrime p.1 := by
    rw [hWidthDenominatorEq]; exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (mul_pos hh hx0).le) (Nat.cast_nonneg _)
  have hDistEstimate := mul_le_of_sq_and_sqrt_bounds hSixteenLeX (by linarith) dist_nonneg hWidthDenominatorNonneg hDSqBound2 hr
  have hbase : ((R.L' p).A : ℝ) * ((R.L' p).Z ^ 2)⁻¹ ≤ Support2.I * Support2.scaledWeightPerPrime p.1 * Support2.x ^ (-8 : ℝ) / 8 := by
    rw [hAEqBetaMulZ]
    exact beta_Z_inv_sq_le_error hSixteenLeX hXPowLeZ hOneLeQ hPrimeLeQSq (by linarith) hI1 (by exact_mod_cast hOneLeN) hh R.β_eq
  linarith

end ZetaTheory.LocalCoverBounds

end
