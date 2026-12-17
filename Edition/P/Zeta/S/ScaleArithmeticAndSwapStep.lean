/- Reading edition
An explicit power arithmetic inequality together with an exchange step bounding a two-index
transport quantity by its updated version plus an inverse power error. Warnings: `hIndexJ` binds
`E.jointlyNondegenerate X`, not an index statement. `hIndex8` states a profile update equation.
`hMoment` binds `(m : ℝ) ≤ E.Z`, not a moment. The field `coords4` is assigned the scale `E.Z ^
M`, not coordinates. `hXBound` and the field `hSymm` bind points of `E.w.W.M.F`, not bounds.
-/

module

public import P.Zeta.G.GatherConcentrationEstimates
public import P.Analytic.Z.ZerosLibraryPublicUmbrella
public import P.Zeta.S.StarSubtractionEstimate
public import P.Zeta.F.FrobeniusPowersAndReductionKernels
public import P.Zeta.B.BoundedCongruentShiftSeparation
public import P.Zeta.I.IndexSwapConstructionAndCertificate
public import P.Zeta.G.GaloisTwistedPrimePoints
public import P.Zeta.D.DualChainParameterBounds
public import P.Zeta.R.RenamingInvarianceAndTransvectionSymmetry
public import P.Zeta.T.TransvectionGramUpperBound
public import P.Zeta.S.SwappedProfileGramBounds
public import P.Zeta.D.DualChainFinalAssembly
public import P.Zeta.S.SchemeFamilySumAndSizeBounds
public import P.ZeroEstimates.A.ApproximationExistenceAndDepthStep

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem prod_pow_root_le_inv_pow {K Z T : ℝ} {k n₀ M k₀ : ℕ} (hK : K ≤ n₀) (hK1 : 1 ≤ K) (hDataZ : 2 ≤ Z)
    (hk₀ : k₀ = 8 * (k + n₀ + M * n₀) + 1) (hT : Z ^ k₀ ≤ T) :
    K * (Z ^ M) ^ K * ((Z ^ k₀)⁻¹ + T⁻¹) ^ ((1 : ℝ) / 8) ≤ (Z ^ k)⁻¹ := by
  set B := k + n₀ + M * n₀ with hB
  have hZPos : 0 < Z := by linarith
  have hOneLeZ : 1 ≤ Z := by linarith
  have hZPowKZeroPos : 0 < Z ^ k₀ := pow_pos hZPos _
  have hs : (Z ^ k₀)⁻¹ + T⁻¹ ≤ ((Z ^ B) ^ 8)⁻¹ := by
    have h1 : T⁻¹ ≤ (Z ^ k₀)⁻¹ := inv_anti₀ hZPowKZeroPos hT
    have h2 : 2 * (Z ^ B) ^ 8 ≤ Z ^ k₀ := by
      rw [hk₀, ← pow_mul, pow_succ, mul_comm B 8]
      exact by nlinarith [pow_pos hZPos (8 * B)]
    have h3 : 0 < (Z ^ B) ^ 8 := by positivity
    calc (Z ^ k₀)⁻¹ + T⁻¹ ≤ 2 * (Z ^ k₀)⁻¹ := by linarith
      _ ≤ ((Z ^ B) ^ 8)⁻¹ := by
        rw [← div_eq_mul_inv, div_le_iff₀ hZPowKZeroPos, inv_mul_eq_div, le_div_iff₀ h3]; linarith
  have hs0 : 0 ≤ (Z ^ k₀)⁻¹ + T⁻¹ := by
    have : 0 < T := lt_of_lt_of_le hZPowKZeroPos hT
    positivity
  have hEighthRootLeInv : ((Z ^ k₀)⁻¹ + T⁻¹) ^ ((1 : ℝ) / 8) ≤ (Z ^ B)⁻¹ := by
    calc ((Z ^ k₀)⁻¹ + T⁻¹) ^ ((1 : ℝ) / 8) ≤ (((Z ^ B)⁻¹) ^ 8) ^ ((1 : ℝ) / 8) := by
          rw [inv_pow]; exact Real.rpow_le_rpow hs0 hs (by norm_num)
      _ = (Z ^ B)⁻¹ := by
          rw [show ((1 : ℝ) / 8) = ((8 : ℕ) : ℝ)⁻¹ by norm_num]
          exact Real.pow_rpow_inv_natCast (by positivity) (by norm_num)
  have hKLeZPowNZero : K ≤ Z ^ n₀ := by
    have h1 : (n₀ : ℝ) ≤ 2 ^ n₀ := by exact_mod_cast (Nat.lt_two_pow_self).le
    have h2 : (2 : ℝ) ^ n₀ ≤ Z ^ n₀ := pow_le_pow_left₀ (by norm_num) hDataZ _
    linarith
  have hRpowLeZPowMul : (Z ^ M) ^ K ≤ Z ^ (M * n₀) := by
    calc (Z ^ M) ^ K ≤ (Z ^ M) ^ (n₀ : ℝ) := Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ hOneLeZ) hK
      _ = Z ^ (M * n₀) := by rw [Real.rpow_natCast, ← pow_mul]
  have hK0 : 0 ≤ K := by linarith
  have hZPowNonneg2 : 0 ≤ (Z ^ M) ^ K := Real.rpow_nonneg (by positivity) _
  calc K * (Z ^ M) ^ K * ((Z ^ k₀)⁻¹ + T⁻¹) ^ ((1 : ℝ) / 8)
      ≤ Z ^ n₀ * Z ^ (M * n₀) * (Z ^ B)⁻¹ := by
        apply mul_le_mul (mul_le_mul hKLeZPowNZero hRpowLeZPowMul hZPowNonneg2 (by positivity)) hEighthRootLeInv (Real.rpow_nonneg hs0 _) (by positivity)
    _ = (Z ^ k)⁻¹ := by
        rw [hB, pow_add, pow_add]
        field_simp

set_option maxHeartbeats 800000 in
open Classical in
theorem transport_le_update_add_err (hH : Quantitative2.BandApproximantExists L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r₁ r₂ : ℕ) (F F' : ℕ → DepthProfile L) (t : ι → ℕ × ℕ) (x y : ι)
      (i j Q : ℕ) (q : ι → ℕ) [∀ z, NeZero (q z)] (X : ∀ z, SampleDomain → ResidueVector E.w.D (q z))
      (τ τ' : L ≃ₐ[ℚ] L) (j₁ j₂ : ℕ),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → ((r₁ + r₂ : ℕ) : ℝ) ≤ E.Z ^ 3 →
      E.IsBoundedIncrementSequence m r₁ F → E.IsBoundedIncrementSequence m r₂ F' → E.disjointSupports (F r₁) (F' r₂) → x ≠ y → t x = (i + 1, j + 1) →
      t y = (i, j) → (∀ z, (t z).1 ≤ r₁ ∧ (t z).2 ≤ r₂) → (∃ e, Q = E.P ^ e) → E.AdmissibleModulus m (r₁ + r₂) Q →
      E.AdmissibleModulus m (r₁ + r₂) (Q * E.Υ ^ 2) → E.AdmissibleModulus m (r₁ + r₂) (Q * E.Υ ^ 4) → q x = Q * E.Υ ^ 2 → (∀ z, z ≠ x → q z = Q) →
      (∀ z, IsAdmissibleExtension E.w E.sc m (q z)) → E.jointlyNondegenerate X → j₁ < E.index7 → j₂ < E.index7 →
      F (i + 1) = Function.update (F i) τ (Function.update (F i τ) j₁ (F i τ j₁ + 1)) →
      F' (j + 1) = Function.update (F' j) τ' (Function.update (F' j τ') j₂ (F' j τ' j₂ + 1)) →
      RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ)) =
        RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ')) →
      E.gramPairing F F' t q X ≤
        E.gramPairing F F' (Function.update (Function.update t x (i + 1, j)) y (i, j + 1)) q X + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨K, hK1, hK⟩ := SmallDigitFold.exists_uniform_gram_comparison (L := L)
  obtain ⟨depth6, hR⟩ := exists_swap_certificate hH κ
  obtain ⟨cC, hC⟩ := exists_labelled_coset_system (L := L)
  obtain ⟨cL, hL⟩ := DualChainSymmetry.basic_companion hH κ
  obtain ⟨cM, hM⟩ := DualChainSymmetry.exists_uniform_gram_eq hH κ
  obtain ⟨cS, hS⟩ := DualChainSymmetry.transvection_gram_upper_bound hH κ (8 * (k + ⌈K⌉₊ + (2 * κ + 8) * ⌈K⌉₊) + 1)
  obtain ⟨cP, hP⟩ := DualChainSymmetry.gram_swapProfiles_upper_bounds hH κ (8 * (k + ⌈K⌉₊ + (2 * κ + 8) * ⌈K⌉₊) + 1)
  obtain ⟨cN, hN⟩ := DualChainSymmetry.exists_bound_weight_level_set_sizes hH κ (8 * (k + ⌈K⌉₊ + (2 * κ + 8) * ⌈K⌉₊) + 1)
  refine ⟨depth6 + cC + cL + cM + cS + cP + cN + (8 * (k + ⌈K⌉₊ + (2 * κ + 8) * ⌈K⌉₊) + 1) + 10 * (2 * κ + 8),
    fun E hE => ?_⟩
  intro ι _ _ m r₁ r₂ F F' t x y i j Q q _ X τ τ' j₁ j₂ hcard hm1 hMoment hmn hr hF hF' hDisjointSupports hxy htx hTy hle hQ hS1
    hS2 hFourthPower2 hCoordCondition5 hqz hLevelAux7 hIndexJ hj₁ hj₂ hFi hIndex8 hKernelEq
  set n₀ := ⌈K⌉₊ with hn₀
  set M := 2 * κ + 8 with hM'
  set k₀ := 8 * (k + n₀ + M * n₀) + 1 with hk₀
  have hWithin : ∀ c' : ℕ, c' ≤ depth6 + cC + cL + cM + cS + cP + cN + k₀ + 10 * M → E.withinBounds c' := fun _ h => hE.mono h
  have hZ2 : (2 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hundred_le
  have hOneLeZ : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) hZ2
  have hZPos : (0 : ℝ) < E.Z := by linarith
  obtain ⟨C, _, _, c₀, v₁, ul, hUl, hUnitLaSubOne, hCard, hCAux, hinj, hInjective, hneg, hNegPrime, hHouseBound⟩ :=
    hC E (hWithin cC (by omega)) τ τ' hKernelEq
  have hi : i + 1 ≤ r₁ := by have h := (hle x).1; rw [htx] at h; exact h
  have hj : j + 1 ≤ r₂ := by have h := (hle x).2; rw [htx] at h; exact h
  have hbF : ∀ n, n ≤ r₁ → ∀ σ j', F n σ j' ≤ m := fun n hn σ j' => hF.2.2 n hn σ j'
  have hFPrimeLeM : ∀ n, n ≤ r₂ → ∀ σ j', F' n σ j' ≤ m := fun n hn σ j' => hF'.2.2 n hn σ j'
  have hBoundedFamily : ∀ (f : DepthProfile L) (z : ι), (∀ σ j', f σ j' ≤ m) → E.SizeParams m (E.weightLevelSet f) (q z) :=
    fun f z hf => E.size_params_of_level_bound f hf hm1 hmn hMoment (hLevelAux7 z)
  have hQCondition : E.AdmissibleModulus m 0 Q := by
    obtain ⟨h1, h2, h3⟩ := hS1
    refine ⟨h1, le_trans ?_ h2, h3⟩
    have : 0 < E.P := E.p.1.P.prop.pos
    simp only [pow_zero, one_mul]
    exact Nat.le_mul_of_pos_left _ (pow_pos this _)
  obtain ⟨D, hDX, hDRelation, hDDegree, hDAux10, hDDomain, hDDomainAux, hLowerD, hUpperD, hDSupport, hDEq, hDF, hDGramEq, hDGramEqY, hDBound12, hDExists, hDTail⟩ :=
    hR E (hWithin depth6 (by omega)) m i F (fun z => E.weightLevelSet (F (t z).1)) x y Q q X τ j₁ C c₀ ul ∅ hcard hm1 hMoment hmn hxy
      hj₁ hFi (hbF (i + 1) hi) (by simp only [htx]) (by simp only [hTy]) hQ hCoordCondition5 hqz hQCondition
      (fun z => hBoundedFamily _ z (hbF _ (hle z).1)) (by simp only [hTy]; exact hBoundedFamily _ x (hbF i (by omega)))
      (by simp only [htx]; exact hBoundedFamily _ y (hbF (i + 1) hi)) hIndexJ (by simp) hUl hCard hCAux hinj hneg hHouseBound
  obtain ⟨G, hGX, hGEvalZero, hGDegree, hGShape, hGeneratorMonic, hGeneratorAux, hLeftScaled, hRightDiff, hGKey, hGEq, hGBound, hGYEq, hGXEq, hGRest, hGExists, hGLast⟩ :=
    hR E (hWithin depth6 (by omega)) m j F' (fun z => E.weightLevelSet (F' (t z).2)) x y Q q X τ' j₂ C c₀ ul ∅ hcard hm1 hMoment hmn
      hxy hj₂ hIndex8 (hFPrimeLeM (j + 1) hj) (by simp only [htx]) (by simp only [hTy]) hQ hCoordCondition5 hqz hQCondition
      (fun z => hBoundedFamily _ z (hFPrimeLeM _ (hle z).2)) (by simp only [hTy]; exact hBoundedFamily _ x (hFPrimeLeM j (by omega)))
      (by simp only [htx]; exact hBoundedFamily _ y (hFPrimeLeM (j + 1) hj)) hIndexJ (by simp) hUl hCard hCAux hInjective hNegPrime hHouseBound
  obtain ⟨b, b', growthLabelNode, hScaleAux, hSeparation, hPb, hPowBPrimeLeZCube, hBAux10, hHiLeTTwo, hβ, hEta, hInvEtaLe, hEtaLe⟩ :=
    hL E (hWithin cL (by omega)) m r₁ r₂ F F' t x y i j Q q X τ τ' j₁ j₂ hcard hm1 hMoment hmn hr hF hF' hDisjointSupports hxy htx hTy
      hle hQ hS1 hS2 hFourthPower2 hCoordCondition5 hqz hLevelAux7 hIndexJ hj₁ hj₂ hFi hIndex8 hKernelEq
  obtain ⟨hZeroShiftEq, hGramEqSpec⟩ :=
    hM E (hWithin cM (by omega)) m r₁ r₂ F F' t x y i j Q q X τ τ' j₁ j₂ hcard hm1 hMoment hmn hr hF hF' hDisjointSupports hxy htx hTy
      hle hQ hS1 hS2 hFourthPower2 hCoordCondition5 hqz hLevelAux7 hIndexJ hj₁ hj₂ hFi hIndex8 hKernelEq
  have hst :=
    hS E (hWithin cS (by omega)) m r₁ r₂ F F' t x y i j Q q X τ τ' j₁ j₂ hcard hm1 hMoment hmn hr hF hF' hDisjointSupports hxy htx hTy
      hle hQ hS1 hS2 hFourthPower2 hCoordCondition5 hqz hLevelAux7 hIndexJ hj₁ hj₂ hFi hIndex8 hKernelEq
  obtain ⟨hXBound, secondPoint, hQuantDFirstBound, hQuantX, hQuantDSecondBound, hQuantY, hSubsetX, hSubsetY, hCancelX, hCancelXU, hCancelY, hCancelYU, hGramX, hGramY, hGramUX, hGramUY⟩ :=
    hP E (hWithin cP (by omega)) m r₁ r₂ F F' t x y i j Q q X τ τ' j₁ j₂ hcard hm1 hMoment hmn hr hF hF' hDisjointSupports hxy htx hTy
      hle hQ hS1 hS2 hFourthPower2 hCoordCondition5 hqz hLevelAux7 hIndexJ hj₁ hj₂ hFi hIndex8 hKernelEq
  obtain ⟨hNormBound, hny, hUnit, hNonzero4, hIntegral14, hDegreeLe4, hSizeBound16, hSpanEq5, hOneLeM, hMAux, hSumAux, hSumAbsBound⟩ :=
    hN E (hWithin cN (by omega)) m r₁ r₂ F F' t x y i j Q q X τ τ' j₁ j₂ hcard hm1 hMoment hmn hr hF hF' hDisjointSupports hxy htx hTy
      hle hQ hS1 hS2 hFourthPower2 hCoordCondition5 hqz hLevelAux7 hIndexJ hj₁ hj₂ hFi hIndex8 hKernelEq
  have hx0 : (Function.update X x (E.w.shiftByIntegralVector 1 (X x) fun o => ul c₀ * E.w.galoisIntegerLift 1 (X y) o)) = X := by
    rw [hUl, hZeroShiftEq, Function.update_eq_self]
  have hOneLeZPowM : (1 : ℝ) ≤ E.Z ^ M := one_le_pow₀ hOneLeZ
  have hZPowFiveLePowM : E.Z ^ 5 ≤ E.Z ^ M := pow_le_pow_right₀ hOneLeZ (by omega)
  have hZCubeLePowM : E.Z ^ 3 ≤ E.Z ^ M := pow_le_pow_right₀ hOneLeZ (by omega)
  have hZSqLe2 : E.Z ^ 2 ≤ E.Z ^ M := pow_le_pow_right₀ hOneLeZ (by omega)
  have hZLePowM : E.Z ≤ E.Z ^ M := by simpa using pow_le_pow_right₀ hOneLeZ (show 1 ≤ M by omega)
  have hZPowKZeroLeT : E.Z ^ k₀ ≤ E.sc.T := (hWithin k₀ (by omega)).2.1
  have hZPowTenMLeT : E.Z ^ (10 * M) ≤ E.sc.T := (hWithin (10 * M) (by omega)).2.1
  let Q' : SmallDigitFold.CapDataPair E.w (InfiniteDepthScaling.depth E.sc m) E.g E.depth6 (OtherIndices x y) (∀ z : OtherIndices x y, ResidueVector E.w.D (q z.1))
      (ResidueVector E.w.D (q y)) (q x) (swapModuli q x y) C E.S :=
    { D := D
      E := G
      X_eq := hGX.trans hDX.symm
      dataEq := hGEvalZero.trans hDRelation.symm
      degree_eq := hGDegree.trans hDDegree.symm
      hCoeffEq23 := hGEq.trans hDEq.symm
      hAuxEq5 := hGKey.trans hDSupport.symm
      sizeBound4 := hDDomain
      hActivity := hGeneratorMonic
      b := b
      b' := b'
      node := by rw [hDDomainAux, hGeneratorAux]; exact growthLabelNode
      wide := by rw [hLowerD, hUpperD, hLeftScaled, hRightDiff, ← hCard]; exact hScaleAux
      pairwise_first_rows_independent := by rw [hLowerD, hUpperD, hLeftScaled, hRightDiff]; exact hSeparation
      xs := fun v => E.combinedOutput (fun z => E.weightLevelSet (F (t z).1)) q
        (Function.update X x (E.w.shiftByIntegralVector 1 (X x) fun o => ul v * E.w.galoisIntegerLift 1 (X y) o))
      zeroWitness := fun v => by rw [hDEq]; exact hDExists (ul v) (hHouseBound v)
      us := fun v => E.combinedOutput (fun z => E.weightLevelSet (F' (t z).2)) q
        (Function.update X x (E.w.shiftByIntegralVector 1 (X x) fun o => ul v * E.w.galoisIntegerLift 1 (X y) o))
      witness12 := fun v => by rw [hDEq]; exact hGExists (ul v) (hHouseBound v)
      reduced_first_norm_eq_base := fun v => by rw [hDSupport]; exact ((hGramEqSpec (ul v)).1).trans ((hGramEqSpec (ul c₀)).1).symm
      reduced_second_norm_eq_base := fun v => by rw [hDSupport]; exact ((hGramEqSpec (ul v)).2.1).trans ((hGramEqSpec (ul c₀)).2.1).symm
      inner_eq_integral_mul := fun v => by rw [hDSupport]; exact ((hGramEqSpec (ul v)).2.2).trans ((hGramEqSpec (ul c₀)).2.2).symm
      u' := E.combinedOutput (swapProfiles (fun z => E.weightLevelSet (F' (t z).2)) x y) q X
      offset12 := hGLast
      v₁ := v₁
      eps3 := (E.Z ^ k₀)⁻¹
      hThetaZeroNonneg := by positivity
      hGramS := by
        show pairing2 (E.S.reduce2 (E.combinedOutput _ q _)) (E.S.stepFiber G.transfer16.X) ≤ _
        rw [hGX, hGXEq, hUnitLaSubOne]; exact hst
      firstPoint := hXBound
      hSymm := secondPoint
      hQuantDX := by rw [hDX]; exact hQuantDFirstBound
      hQuantXB := hQuantX
      hQuantDY := by rw [hDRelation]; exact hQuantDSecondBound
      hQuantYB := hQuantY
      hOppDX := by rw [hDX]; exact hSubsetX
      hOppDY := by rw [hDRelation]; exact hSubsetY
      hCancelDX := by rw [hDX, hDSupport]; show Filtration2.CancelsOnSteps _ _ (E.combinedOutput _ q _); rw [hx0]; exact hCancelX
      hCancelDXU := by rw [hDX]; exact hCancelXU
      hCancelDY := by rw [hDRelation, hDSupport]; show Filtration2.CancelsOnSteps _ _ (E.combinedOutput _ q _); rw [hx0]; exact hCancelY
      hCancelDYU := by rw [hDRelation]; exact hCancelYU
      hGramDX := by rw [hDX, hDSupport, hDGramEq]; show pairing2 (E.combinedOutput _ q _) _ ≤ _; rw [hx0]; exact hGramX
      hGramDY := by rw [hDRelation, hDSupport, hDGramEqY]; show pairing2 (E.combinedOutput _ q _) _ ≤ _; rw [hx0]; exact hGramY
      hGramUDX := by rw [hDX, hGXEq]; exact hGramUX
      hGramUDY := by rw [hDRelation, hGYEq]; exact hGramUY
      abs_norm_sq_updated_sub_scaled_le := by rw [hDSupport]; show |norm2 (E.S.reduce2 _) ^ 2 - norm2 (E.S.reduce2 (E.combinedOutput _ q _)) ^ 2| ≤ _; rw [hx0]; exact hNormBound
      coords4 := E.Z ^ M
      hOneLeScale6 := hOneLeZPowM
      upper_scale_le := ⟨by rw [hUpperD]; nlinarith, by rw [hRightDiff]; nlinarith⟩
      hHiScale := ⟨by
          rw [hUpperD]
          have h0 : 0 ≤ E.bandScale j₁ * Real.exp E.bandWidth := by unfold ZeroDensityData2.bandScale; positivity
          calc ((E.p.1.P : ℕ) : ℝ) ^ b * (E.bandScale j₁ * Real.exp E.bandWidth) ≤ E.Z ^ 3 * (E.g.β * E.Z ^ 2) :=
                mul_le_mul hPb hBAux10 h0 (by positivity)
            _ = E.g.β * E.Z ^ 5 := by ring
            _ ≤ E.g.β * E.Z ^ M := mul_le_mul_of_nonneg_left hZPowFiveLePowM hβ, by
          rw [hRightDiff]
          have h0 : 0 ≤ E.bandScale j₂ * Real.exp E.bandWidth := by unfold ZeroDensityData2.bandScale; positivity
          calc ((E.p.1.P : ℕ) : ℝ) ^ b' * (E.bandScale j₂ * Real.exp E.bandWidth) ≤ E.Z ^ 3 * (E.g.β * E.Z ^ 2) :=
                mul_le_mul hPowBPrimeLeZCube hHiLeTTwo h0 (by positivity)
            _ = E.g.β * E.Z ^ 5 := by ring
            _ ≤ E.g.β * E.Z ^ M := mul_le_mul_of_nonneg_left hZPowFiveLePowM hβ⟩
      pow_le := ⟨le_trans hPb (le_trans hZCubeLePowM (by simpa using pow_le_pow_right₀ hOneLeZPowM (show 1 ≤ 3 by norm_num))),
        le_trans hPowBPrimeLeZCube (le_trans hZCubeLePowM (by simpa using pow_le_pow_right₀ hOneLeZPowM (show 1 ≤ 3 by norm_num)))⟩
      norm_le_of_boundedBy := ⟨by rw [hDSupport]; show norm2 (E.S.reduce2 (E.combinedOutput _ q _)) ^ 2 ≤ _; rw [hx0]; exact hny,
        by rw [hDSupport]; show norm2 (E.S.reduce2 (E.combinedOutput _ q _)) ^ 2 ≤ _; rw [hx0]; exact hUnit, hNonzero4⟩
      hEtaInvLe := le_trans hInvEtaLe hZLePowM
      scaleEta_pos_le_one := hEtaLe
      mass_le_one := ⟨by
          rw [hDBound12]; show totalWeightSum m (E.weightLevelSet (F (t x).1)) + _ ≤ _; rw [htx]; exact hSizeBound16,
        by rw [hDGramEqY]; exact hMAux, by rw [hDGramEq]; exact hOneLeM, by
          rw [hGRest]; show totalWeightSum m (E.weightLevelSet (F' (t x).2)) + _ ≤ _; rw [htx]; exact hSpanEq5,
        by rw [hGXEq]; exact hSumAbsBound,
        by rw [hGYEq]; exact hSumAux⟩
      hScaleLeT := by
        show E.Z ^ M ≤ E.sc.T ^ ((1 : ℝ) / 10)
        calc E.Z ^ M = ((E.Z ^ M) ^ 10) ^ ((10 : ℕ) : ℝ)⁻¹ :=
              (Real.pow_rpow_inv_natCast (by positivity) (by norm_num)).symm
          _ ≤ E.sc.T ^ ((1 : ℝ) / 10) := by
              rw [show ((1 : ℝ) / 10) = ((10 : ℕ) : ℝ)⁻¹ by norm_num]
              exact Real.rpow_le_rpow (by positivity) (by rw [← pow_mul, mul_comm]; exact hZPowTenMLeT) (by positivity)
      norm_from_zero_filtration_eq := ⟨by rw [hDX]; exact hIntegral14, by rw [hDRelation]; exact hDegreeLe4⟩ }
  have hcmp : pairing2 (E.S.reduce2 (E.combinedOutput (fun z => E.weightLevelSet (F (t z).1)) q (Function.update X x (E.w.shiftByIntegralVector 1 (X x) fun o => ul c₀ * E.w.galoisIntegerLift 1 (X y) o)))) (E.S.reduce2 (E.combinedOutput (fun z => E.weightLevelSet (F' (t z).2)) q (Function.update X x (E.w.shiftByIntegralVector 1 (X x) fun o => ul c₀ * E.w.galoisIntegerLift 1 (X y) o)))) ≤
      pairing2 (E.S.reduce2 (E.combinedOutput (fun z => E.weightLevelSet (F (t z).1)) q (Function.update X x (E.w.shiftByIntegralVector 1 (X x) fun o => ul c₀ * E.w.galoisIntegerLift 1 (X y) o)))) (E.S.reduce2 (E.combinedOutput (swapProfiles (fun z => E.weightLevelSet (F' (t z).2)) x y) q X)) +
        K * (E.Z ^ M) ^ K * ((E.Z ^ k₀)⁻¹ + E.sc.T⁻¹) ^ ((1 : ℝ) / 8) := by
    rw [← hDSupport]
    exact hK E.w (InfiniteDepthScaling.depth E.sc m) E.g E.depth6 (OtherIndices x y) _ _ (q x) (swapModuli q x y) C E.cp E.p E.S Q'
  rw [hx0] at hcmp
  have hPowerEstimate := prod_pow_root_le_inv_pow (K := K) (T := E.sc.T) (k := k) (M := M) (Nat.le_ceil K) hK1 hZ2 rfl hZPowKZeroLeT
  have hUpdatedFEq : (fun z => E.weightLevelSet (F ((Function.update (Function.update t x (i + 1, j)) y (i, j + 1)) z).1)) =
      (fun z => E.weightLevelSet (F (t z).1)) := by
    funext z
    by_cases hzy : z = y
    · subst hzy; simp [hTy]
    · by_cases hzx : z = x
      · subst hzx; simp [Function.update_apply, hzy, htx]
      · simp [Function.update_apply, hzy, hzx]
  have hUpdatedFPrimeEq : (fun z => E.weightLevelSet (F' ((Function.update (Function.update t x (i + 1, j)) y (i, j + 1)) z).2)) =
      swapProfiles (fun z => E.weightLevelSet (F' (t z).2)) x y := by
    funext z
    unfold swapProfiles
    by_cases hzy : z = y
    · subst hzy; simp [Function.update_apply, Ne.symm hxy, htx]
    · by_cases hzx : z = x
      · subst hzx; simp [Function.update_apply, hzy, hTy]
      · simp [Function.update_apply, hzy, hzx]
  unfold ZeroDensityData2.gramPairing
  rw [hUpdatedFEq, hUpdatedFPrimeEq]
  linarith

end ZetaTheory.ZeroDensityData2

end
