/- Reading edition
Bounds the Gram pairing of two distinguished reduced points by that of the iterated
Frobenius coordinates plus a uniform fractional power error.
-/

module
public import P.Zeta.P.PairedFrobeniusCoordinates
public import P.Zeta.G.GramLowerBoundFromFinitePointEstimates
public import P.Zeta.C.CapOrderAndPairingsAtInfinity
public import P.Zeta.L.LargeScaleCapPairingBounds
public import P.Zeta.C.CapPairingBoundsAtRootsAndZero
public import P.Zeta.C.CapApproximationAtShiftedPoints
public import P.Zeta.C.CapGramBoundAgainstOppositeLift
public import P.Zeta.C.CapCoordinateDegreeAndNormBounds
public import P.Zeta.H.HeightTransferSiteReductionLaws
public import P.Zeta.O.OppositeFiltrationsForCapShifts
public import P.Zeta.P.PairingPullbackAndErrorEstimates

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace ZetaTheory.SmallDigitFold
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone LocalModels ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]


set_option maxHeartbeats 800000 in
theorem point_gram_le_iterated_gram_add_error : ∃ K : ℝ, 1 ≤ K ∧ ∀ (w : Setup2 L) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint) (c : ℕ) (σ₀ : Type) [Fintype σ₀]
    [DecidableEq σ₀] (bound12 indexType2 : Type) [Fintype bound12] [DecidableEq bound12] [Fintype indexType2] [DecidableEq indexType2] (N : ℕ) [NeZero N]
    (AlgNumbers : σ₀ ⊕ Unit → ℕ) [∀ γ, NeZero (AlgNumbers γ)] (C : Type) [Fintype C] [DecidableEq C] (cp : PermutingSymmetry w.toExt)
    (p : Place2 L) (S : ImportedHeightTransferSite w.toLocalExpansionData cp p) (Q : CapDataPair w sc g c σ₀ bound12 indexType2 N AlgNumbers C S),
    pairing2 (S.reduce2 (Q.xs Q.D.c₀)) (S.reduce2 (Q.us Q.D.c₀)) ≤ pairing2 Q.frobeniusIteratedFiltration Q.secondIteratedCoord + K * Q.coords4 ^ K * (Q.eps3 + sc.T⁻¹) ^ ((1 : ℝ) / 8) := by
  refine ⟨10 ^ 6, by norm_num, ?_⟩
  intro w sc g c σ₀ hOneLeITwo hAlphaAddThreeLeTwoPowITwo bound12 indexType2 hOneLeSecondConstant hScaledSecondConstantLeAux hSecondCubicLeBlockSize hSecondBlockDvdTwoPowLTwo N hScaledBlockLeTwoPowLTwo AlgNumbers hSecondScaledBlockLeDOne C hOneLeGammaTwo hGammaTwoLeTwoPowITwo cp p S Q
  classical
  haveI : Fact (p.1.P : ℕ).Prime := ⟨p.1.P.2⟩
  haveI : Nonempty C := ⟨Q.D.c₀⟩
  have hHundredLeT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hOneLeT : (1 : ℝ) ≤ sc.T := by linarith
  have hTPos : 0 < sc.T := by linarith
  have hBetaPos : 0 < g.β := g.betaPos
  have hOneLeBeta : 1 ≤ g.β := by
    obtain ⟨-, ⟨⟨-, -, h3, -⟩, -⟩⟩ := Q.D.width_params_exist
    exact (one_le_pow₀ hOneLeT).trans h3
  have hOneLeQBound : 1 ≤ Q.coords4 := Q.hOneLeScale6
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = sc.T⁻¹ := ⟨_, rfl⟩
  have hx0 : 0 < x := by rw [hx]; exact inv_pos.2 hTPos
  have hx1 : x ≤ 1 := by rw [hx]; exact inv_le_one_of_one_le₀ hOneLeT
  have hxMulT : x * sc.T = 1 := by rw [hx]; exact inv_mul_cancel₀ hTPos.ne'
  have hTNegPowEqXPow : ∀ k : ℕ, sc.T ^ (-(k : ℤ)) = x ^ k := fun k => by
    rw [zpow_neg, zpow_natCast, hx, inv_pow]
  have hZT : Q.coords4 ≤ sc.T ^ 2 := by
    have h1 := Q.hScaleLeT
    have h2 : sc.T ^ ((1 : ℝ) / 10) ≤ sc.T ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
    rw [Real.rpow_two] at h2
    linarith
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = ((p.1.P : ℕ) : ℝ) ^ Q.b := ⟨_, rfl⟩
  obtain ⟨A', hA'⟩ : ∃ A' : ℝ, A' = ((p.1.P : ℕ) : ℝ) ^ Q.b' := ⟨_, rfl⟩
  have hP1 : (1 : ℝ) ≤ ((p.1.P : ℕ) : ℝ) := by exact_mod_cast p.1.P.2.one_lt.le
  have hA1 : 1 ≤ A := by rw [hA]; exact one_le_pow₀ hP1
  have hOneLeAPrime : 1 ≤ A' := by rw [hA']; exact one_le_pow₀ hP1
  have hALeQBoundCube : A ≤ Q.coords4 ^ 3 := by rw [hA]; exact Q.pow_le.1
  have hAPrimeLeCube : A' ≤ Q.coords4 ^ 3 := by rw [hA']; exact Q.pow_le.2
  have hPrimePowCastEqA : ((((p.1.P : ℕ) ^ Q.b : ℕ)) : ℝ) = A := by rw [hA]; push_cast; ring
  have hPrimePowCastEqAPrime : ((((p.1.P : ℕ) ^ Q.b' : ℕ)) : ℝ) = A' := by rw [hA']; push_cast; ring
  have hnpos : 0 < (p.1.P : ℕ) ^ Q.b := pow_pos p.1.P.2.pos _
  have hPrimePowPos : 0 < (p.1.P : ℕ) ^ Q.b' := pow_pos p.1.P.2.pos _
  have hcoe : ∀ Lv : ℝ≥0, ((Lv / ((((p.1.P : ℕ) ^ Q.b : ℕ)) : ℝ≥0) : ℝ≥0) : ℝ) = Lv / A := fun Lv => by
    rw [NNReal.coe_div, NNReal.coe_natCast, hPrimePowCastEqA]
  have hDivAPrimeCast : ∀ Lv : ℝ≥0, ((Lv / ((((p.1.P : ℕ) ^ Q.b' : ℕ)) : ℝ≥0) : ℝ≥0) : ℝ) = Lv / A' := fun Lv => by
    rw [NNReal.coe_div, NNReal.coe_natCast, hPrimePowCastEqAPrime]
  have hPairingScaleD : ∀ s z, ProjectiveFiltration.localPairing s (((((p.1.P : ℕ) ^ Q.b : ℕ)) : ℝ≥0) • z) Q.frobeniusIteratedFiltration =
      ((((p.1.P : ℕ) ^ Q.b : ℕ)) : ℝ) * ProjectiveFiltration.localPairing ((primeFrobeniusData p.1.P).up Q.b s) z Q.D.projectiveFiltration := fun s z => by
    rw [(Q.local_pairing_frobenius_scaling s z).1]; push_cast; ring
  have hPairingScaleE : ∀ s z, ProjectiveFiltration.localPairing s (((((p.1.P : ℕ) ^ Q.b' : ℕ)) : ℝ≥0) • z) Q.secondIteratedCoord =
      ((((p.1.P : ℕ) ^ Q.b' : ℕ)) : ℝ) * ProjectiveFiltration.localPairing ((primeFrobeniusData p.1.P).up Q.b' s) z Q.E.projectiveFiltration := fun s z => by
    rw [(Q.local_pairing_frobenius_scaling s z).2]; push_cast; ring
  have hDLoLower := Q.D.lamLower
  have hDLoLe := Q.D.lo_le
  have hDHiUpper := Q.D.upper_scale_le
  have hELoLower := Q.E.lamLower
  have hELoLe := Q.E.lo_le
  have hEHiUpper := Q.E.upper_scale_le
  obtain ⟨hiReal, hHiMax⟩ : ∃ r : ℝ, r = max (A * Q.D.hi) (A' * Q.E.hi) := ⟨_, rfl⟩
  obtain ⟨loReal, hLoMin⟩ : ∃ r : ℝ, r = min (A * Q.D.lo) (A' * Q.E.lo) := ⟨_, rfl⟩
  obtain ⟨scaleFactor4, hBaseMin⟩ : ∃ r : ℝ, r = g.β * min A A' := ⟨_, rfl⟩
  have hOneLeMinA : 1 ≤ min A A' := le_min hA1 hOneLeAPrime
  have hMinLeA : min A A' ≤ A := min_le_left _ _
  have hMinAPrime : min A A' ≤ A' := min_le_right _ _
  have hDHiLe : A * Q.D.hi ≤ hiReal := hHiMax ▸ le_max_left _ _
  have hEHiLe : A' * Q.E.hi ≤ hiReal := hHiMax ▸ le_max_right _ _
  have hLoLeD : loReal ≤ A * Q.D.lo := hLoMin ▸ min_le_left _ _
  have hLoLeE : loReal ≤ A' * Q.E.lo := hLoMin ▸ min_le_right _ _
  have hBetaMulALeADLo : g.β * A ≤ A * Q.D.lo := by
    rw [mul_comm A]; exact mul_le_mul_of_nonneg_right hDLoLower (by linarith)
  have hBetaAPrimeLe : g.β * A' ≤ A' * Q.E.lo := by
    rw [mul_comm A']; exact mul_le_mul_of_nonneg_right hELoLower (by linarith)
  have hBetaLeLo2 : g.β ≤ loReal := by
    rw [hLoMin]
    exact le_min ((le_mul_of_one_le_right hBetaPos.le hA1).trans hBetaMulALeADLo)
      ((le_mul_of_one_le_right hBetaPos.le hOneLeAPrime).trans hBetaAPrimeLe)
  have hBetaLeScaleFactor : g.β ≤ scaleFactor4 := by rw [hBaseMin]; exact le_mul_of_one_le_right hBetaPos.le hOneLeMinA
  have hBaseLeLo : scaleFactor4 ≤ loReal := by
    rw [hBaseMin, hLoMin]
    exact le_min ((mul_le_mul_of_nonneg_left hMinLeA hBetaPos.le).trans hBetaMulALeADLo)
      ((mul_le_mul_of_nonneg_left hMinAPrime hBetaPos.le).trans hBetaAPrimeLe)
  have hBaseLeBetaA : scaleFactor4 ≤ g.β * A := by rw [hBaseMin]; exact mul_le_mul_of_nonneg_left hMinLeA hBetaPos.le
  have hBaseLeBetaAPrime : scaleFactor4 ≤ g.β * A' := by rw [hBaseMin]; exact mul_le_mul_of_nonneg_left hMinAPrime hBetaPos.le
  have hHiLeBetaZ : hiReal ≤ g.β * Q.coords4 := by
    rw [hHiMax, hA, hA']
    exact max_le Q.hHiScale.1 Q.hHiScale.2
  have hHiBound : hiReal ≤ g.β * sc.T ^ 2 := hHiLeBetaZ.trans (mul_le_mul_of_nonneg_left hZT hBetaPos.le)
  have hHiLeHalfCardMulLo : hiReal ≤ Fintype.card C / 2 * loReal := by
    rw [hHiMax, hLoMin, hA, hA']
    exact Q.wide
  have hLoRealPos : 0 < loReal := by linarith
  have hHiRealPos : 0 < hiReal := lt_of_lt_of_le (mul_pos (by linarith) (by linarith)) hDHiLe
  have hScaleFactorPos : 0 < scaleFactor4 := by linarith
  obtain ⟨HI, hHiCast⟩ : ∃ t : ℝ≥0, (t : ℝ) = hiReal := ⟨hiReal.toNNReal, Real.coe_toNNReal _ hHiRealPos.le⟩
  obtain ⟨loNNReal, hLoCast⟩ : ∃ t : ℝ≥0, (t : ℝ) = loReal := ⟨loReal.toNNReal, Real.coe_toNNReal _ hLoRealPos.le⟩
  obtain ⟨a₀, hScaleFactorCast⟩ : ∃ t : ℝ≥0, (t : ℝ) = scaleFactor4 := ⟨scaleFactor4.toNNReal, Real.coe_toNNReal _ hScaleFactorPos.le⟩
  obtain ⟨δ, hDeltaCast⟩ : ∃ t : ℝ≥0, (t : ℝ) = x ^ 2 := ⟨(x ^ 2).toNNReal, Real.coe_toNNReal _ (by positivity)⟩
  obtain ⟨xsNormSq, hXsNormSqDef⟩ : ∃ r : ℝ, r = norm2 (S.reduce2 (Q.xs Q.D.c₀)) ^ 2 := ⟨_, rfl⟩
  obtain ⟨usNormSq, hUsNormSqDef⟩ : ∃ r : ℝ, r = norm2 (S.reduce2 (Q.us Q.D.c₀)) ^ 2 := ⟨_, rfl⟩
  have hNLeZ : xsNormSq ≤ Q.coords4 := hXsNormSqDef ▸ Q.norm_le_of_boundedBy.1
  have hTopLeZ : usNormSq ≤ Q.coords4 := hUsNormSqDef ▸ Q.norm_le_of_boundedBy.2.1
  have hXsNormNonneg : 0 ≤ norm2 (S.reduce2 (Q.xs Q.D.c₀)) := dist_nonneg
  have hUsNormNonneg : 0 ≤ norm2 (S.reduce2 (Q.us Q.D.c₀)) := dist_nonneg
  have hnx : norm2 (S.reduce2 (Q.xs Q.D.c₀)) ≤ Q.coords4 := Auxiliary7.le_of_sq_le_of_one_le2 hXsNormNonneg Q.norm_le_of_boundedBy.1 hOneLeQBound
  have hUsNormLeQBound : norm2 (S.reduce2 (Q.us Q.D.c₀)) ≤ Q.coords4 := Auxiliary7.le_of_sq_le_of_one_le2 hUsNormNonneg Q.norm_le_of_boundedBy.2.1 hOneLeQBound
  obtain ⟨o, ho⟩ : ∃ r : ℝ, r = scaleFactor4 * (Q.coords4 + 1) * x ^ 8 + 20 * Q.coords4 ^ 3 * g.β * x ^ 20 := ⟨_, rfl⟩
  obtain ⟨o₁, ho₁⟩ : ∃ r : ℝ, r = (Q.coords4 + 1) * x ^ 8 := ⟨_, rfl⟩
  have hDErrorDef : Q.D.o = 20 * g.β * x ^ 20 := by
    unfold SphereCapData.o
    rw [show (-20 : ℤ) = -((20 : ℕ) : ℤ) by norm_num, hTNegPowEqXPow]
  have hEErrorDef : Q.E.o = 20 * g.β * x ^ 20 := by
    unfold SphereCapData.o
    rw [show (-20 : ℤ) = -((20 : ℕ) : ℤ) by norm_num, hTNegPowEqXPow]
  have hTNegEightEqXPow : sc.T ^ (-8 : ℤ) = x ^ 8 := by rw [show (-8 : ℤ) = -((8 : ℕ) : ℤ) by norm_num, hTNegPowEqXPow]
  have hOneLeQBoundCube : 1 ≤ Q.coords4 ^ 3 := one_le_pow₀ hOneLeQBound
  have hXPowTwentyNonneg : 0 ≤ x ^ 20 := by positivity
  have hXPowEightNonneg : 0 ≤ x ^ 8 := by positivity
  have hDErrorNonneg : 0 ≤ Q.D.o := by rw [hDErrorDef]; positivity
  have hEErrorNonneg : 0 ≤ Q.E.o := by rw [hEErrorDef]; positivity
  have hScaledDErrorLe : A * Q.D.o ≤ o := by
    rw [hDErrorDef, ho]
    have h1 : A * (20 * g.β * x ^ 20) ≤ Q.coords4 ^ 3 * (20 * g.β * x ^ 20) :=
      mul_le_mul_of_nonneg_right hALeQBoundCube (by positivity)
    have h2 : 0 ≤ scaleFactor4 * (Q.coords4 + 1) * x ^ 8 := by positivity
    linarith
  have hScaledEError : A' * Q.E.o ≤ o := by
    rw [hEErrorDef, ho]
    have h1 : A' * (20 * g.β * x ^ 20) ≤ Q.coords4 ^ 3 * (20 * g.β * x ^ 20) :=
      mul_le_mul_of_nonneg_right hAPrimeLeCube (by positivity)
    have h2 : 0 ≤ scaleFactor4 * (Q.coords4 + 1) * x ^ 8 := by positivity
    linarith
  have hDErrorLe : Q.D.o ≤ o := le_trans (le_mul_of_one_le_left hDErrorNonneg hA1) hScaledDErrorLe
  have hEErrorLe : Q.E.o ≤ o := le_trans (le_mul_of_one_le_left hEErrorNonneg hOneLeAPrime) hScaledEError
  have hoNonneg2 : 0 ≤ o := le_trans hDErrorNonneg hDErrorLe
  have hoOneNonneg : 0 ≤ o₁ := by rw [ho₁]; positivity
  have hh : ∀ v, Real.log (1 + NumberField.house (Q.D.ul v : L)) ≤ sc.T ^ 2 := fun v =>
    Auxiliary7.log_one_add_le_sq_of_le_pow hHundredLeT (NumberField.house_nonneg _) (Q.D.houseBound3 v)
  have hTauSmulUlNeCN : ∀ v v', Q.E.transfer16.τ • Q.D.ul v ≠ (Q.E.cur.cN v' : 𝓞 L) := by
    intro v v'
    have := Q.E.off v v'
    rwa [Q.hCoeffEq23] at this
  have hPointwiseEq : ∀ v, Q.E.shiftedX v = Q.D.shiftedX v := fun v => by
    unfold SphereCapData.shiftedX
    rw [Q.X_eq, Q.hCoeffEq23, Q.dataEq]
  have hShiftedEFiltration : ∀ v, Q.E.stepFiber (fun o => (Q.E.shiftedX v o, Q.E.transfer16.T₀ o)) =
      Q.D.stepFiber (fun o => (Q.D.shiftedX v o, Q.D.transfer16.T₀ o)) := fun v => by
    show S.stepFiber _ = S.stepFiber _
    rw [hPointwiseEq, Q.degree_eq]
  have hUniformizationEq : Q.E.stepFiber Q.E.Y = Q.D.stepFiber Q.D.Y := by
    show S.stepFiber _ = S.stepFiber _
    rw [Q.dataEq]
  obtain ⟨B, hB, hBProperty, hBAux⟩ := CapShiftDecomposition.exists_opposite_expansion_for_shifts Q.D
  have hB' : B.Is fun o => (Q.E.transfer16.X o, Q.E.transfer16.T₀ o, Q.E.Y o) := by
    rw [Q.X_eq, Q.degree_eq, Q.dataEq]; exact hB
  choose embedPoint hPointProps2 using Q.exists_common_frobenius_preimage
  have hinj : Function.Injective fun v => ((embedPoint v : algClosureZMod p.1.P) : OnePoint (algClosureZMod p.1.P)) := by
    intro a a' h
    have h1 : Q.D.point2 a = Q.D.point2 a' := by rw [← (hPointProps2 a).1, ← (hPointProps2 a').1]; exact congrArg _ h
    exact Q.D.inj (OnePoint.coe_injective h1)
  obtain ⟨leftInverse, hleft⟩ : ∃ leftInverse : OnePoint (algClosureZMod p.1.P) → C,
      ∀ v, leftInverse ((embedPoint v : algClosureZMod p.1.P) : OnePoint (algClosureZMod p.1.P)) = v :=
    ⟨Function.invFun _, Function.leftInverse_invFun hinj⟩
  obtain ⟨V, hV⟩ : ∃ V : Finset (OnePoint (algClosureZMod p.1.P)),
      V = Finset.univ.image fun v => ((embedPoint v : algClosureZMod p.1.P) : OnePoint (algClosureZMod p.1.P)) := ⟨_, rfl⟩
  have hInftyNotMemV : (OnePoint.infty : OnePoint (algClosureZMod p.1.P)) ∉ V := by
    rw [hV]; simp
  have hcard : V.card = Fintype.card C := by
    rw [hV, Finset.card_image_of_injective _ hinj, Finset.card_univ]
  have hq : 1 ≤ V.card := by rw [hcard]; exact Fintype.card_pos
  have hHiLeCardLoHalf : (HI : ℝ) ≤ V.card * loNNReal / 2 := by
    rw [hHiCast, hLoCast, hcard]; linarith
  obtain ⟨Fs, hFsDef⟩ : ∃ Fs : OnePoint (algClosureZMod p.1.P) → S.R.F,
      Fs = fun z => Q.D.stepFiber (fun o => (Q.D.shiftedX (leftInverse z) o, Q.D.transfer16.T₀ o)) := ⟨_, rfl⟩
  obtain ⟨Φ, hPhiDef2⟩ : ∃ Φ : OnePoint (algClosureZMod p.1.P) → S.R.F, Φ = fun z => S.reduce2 (Q.xs (leftInverse z)) := ⟨_, rfl⟩
  obtain ⟨usDecomp, hUpperUnitDef⟩ : ∃ usDecomp : OnePoint (algClosureZMod p.1.P) → S.R.F, usDecomp = fun z => S.reduce2 (Q.us (leftInverse z)) := ⟨_, rfl⟩
  have hFs : ∀ z ∈ V, Q.D.stepFiber Q.D.Y ⊞₂ Fs z = S.reduce2 (B.top w.W) := by
    intro z hz
    rw [hV] at hz
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hz
    simp only [hFsDef, hleft]
    exact hBAux v
  have hΦ : ∀ z ∈ V, norm2 (Φ z) ^ 2 = xsNormSq := by
    intro z hz
    rw [hV] at hz
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hz
    simp only [hPhiDef2, hleft, hXsNormSqDef, Q.reduced_first_norm_eq_base v]
  have hu : ∀ z ∈ V, norm2 (usDecomp z) ^ 2 = usNormSq := by
    intro z hz
    rw [hV] at hz
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hz
    simp only [hUpperUnitDef, hleft, hUsNormSqDef, Q.reduced_second_norm_eq_base v]
  have he : ∀ z ∈ V, pairing2 (S.reduce2 (Q.xs Q.D.c₀)) (S.reduce2 (Q.us Q.D.c₀)) ≤ pairing2 (Φ z) (usDecomp z) := by
    intro z hz
    rw [hV] at hz
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hz
    simp only [hPhiDef2, hUpperUnitDef, hleft]
    exact le_of_eq (Q.inner_eq_integral_mul v).symm
  have hXsNormSqUpper : norm2 Q.frobeniusIteratedFiltration ^ 2 ≤ xsNormSq + o₁ := by
    obtain ⟨V₀, hLoc19, hpr, hVRel⟩ := Q.zeroWitness Q.D.c₀
    have h := Q.D.norm_sq_le_of_good_combined_point (Q.D.ul Q.D.c₀) (Q.D.off Q.D.c₀) (hh Q.D.c₀) V₀ hLoc19 hpr _ hVRel
    rw [(Q.iterated_coords_norm_and_gram_eq (S.reduce2 (Q.xs Q.D.c₀))).1, hXsNormSqDef, ho₁]
    rw [hTNegEightEqXPow] at h
    have h2 : (norm2 (S.reduce2 (Q.xs Q.D.c₀)) + 1) * x ^ 8 ≤ (Q.coords4 + 1) * x ^ 8 :=
      mul_le_mul_of_nonneg_right (by linarith) hXPowEightNonneg
    linarith
  have hUsNormSqUpper : norm2 Q.secondIteratedCoord ^ 2 ≤ usNormSq + o₁ := by
    obtain ⟨V₀, hLoc19, hpr, hVRel⟩ := Q.witness12 Q.D.c₀
    have h := Q.E.norm_sq_le_of_good_combined_point (Q.D.ul Q.D.c₀) (hTauSmulUlNeCN Q.D.c₀) (hh Q.D.c₀) V₀ hLoc19 hpr _ hVRel
    rw [(Q.iterated_coords_norm_and_gram_eq (S.reduce2 (Q.us Q.D.c₀))).2.1, hUsNormSqDef, ho₁]
    rw [hTNegEightEqXPow] at h
    have h2 : (norm2 (S.reduce2 (Q.us Q.D.c₀)) + 1) * x ^ 8 ≤ (Q.coords4 + 1) * x ^ 8 :=
      mul_le_mul_of_nonneg_right (by linarith) hXPowEightNonneg
    linarith
  have hPairingInftyLower : (HI : ℝ) * Q.D.hDigitSumMem - o ≤ ProjectiveFiltration.localPairing OnePoint.infty (HI • Q.D.stepFiber Q.D.Y) Q.frobeniusIteratedFiltration - Q.frobeniusIteratedFiltration.degree4 := by
    have ht := hcoe HI
    rw [hHiCast] at ht
    have hOneLeDHi : 1 ≤ Q.D.hi := by linarith
    have h1 : (1 : ℝ≥0) ≤ HI / ((((p.1.P : ℕ) ^ Q.b : ℕ)) : ℝ≥0) := by
      rw [← NNReal.coe_le_coe, ht, NNReal.coe_one, le_div_iff₀ (by linarith), one_mul]
      exact (le_mul_of_one_le_right (by linarith) hOneLeDHi).trans hDHiLe
    have h2 : Q.D.hi ≤ ((HI / ((((p.1.P : ℕ) ^ Q.b : ℕ)) : ℝ≥0) : ℝ≥0) : ℝ) := by
      rw [ht, le_div_iff₀ (by linarith)]; linarith
    have h3 : ((HI / ((((p.1.P : ℕ) ^ Q.b : ℕ)) : ℝ≥0) : ℝ≥0) : ℝ) ≤ g.β * sc.T ^ 2 := by
      rw [ht, div_le_iff₀ (by linarith)]
      exact hHiBound.trans (le_mul_of_one_le_right (by positivity) hA1)
    have hc := Q.D.tail_moment_le_pairing_infty_sub_degree _ h1 h2 h3
    have hl := Auxiliary7.localPairing_lower_of_pullback _ hnpos _ hPairingScaleD (s := OnePoint.infty) (ZeroEstimates.Field.LowerBound.frobenius_up_infty (p.1.P : ℕ) Q.b)
      (Q.D.stepFiber Q.D.Y) HI Q.D.hDigitSumMem (Q.D.o - Q.D.projectiveFiltration.degree4) (by linarith)
    rw [hPrimePowCastEqA] at hl
    have third_joint_of_generation_and_bounds : Q.frobeniusIteratedFiltration.degree4 = A * Q.D.projectiveFiltration.degree4 := by rw [hA]; exact Q.degree_frobenius_scaling.1
    rw [third_joint_of_generation_and_bounds]
    linarith
  have hInftyPairingSubDegreeLower : (HI : ℝ) * Q.E.hDigitSumMem - o ≤ ProjectiveFiltration.localPairing OnePoint.infty (HI • Q.D.stepFiber Q.D.Y) Q.secondIteratedCoord - Q.secondIteratedCoord.degree4 := by
    have ht := hDivAPrimeCast HI
    rw [hHiCast] at ht
    have hOneLeEHi : 1 ≤ Q.E.hi := by linarith
    have h1 : (1 : ℝ≥0) ≤ HI / ((((p.1.P : ℕ) ^ Q.b' : ℕ)) : ℝ≥0) := by
      rw [← NNReal.coe_le_coe, ht, NNReal.coe_one, le_div_iff₀ (by linarith), one_mul]
      exact (le_mul_of_one_le_right (by linarith) hOneLeEHi).trans hEHiLe
    have h2 : Q.E.hi ≤ ((HI / ((((p.1.P : ℕ) ^ Q.b' : ℕ)) : ℝ≥0) : ℝ≥0) : ℝ) := by
      rw [ht, le_div_iff₀ (by linarith)]; linarith
    have h3 : ((HI / ((((p.1.P : ℕ) ^ Q.b' : ℕ)) : ℝ≥0) : ℝ≥0) : ℝ) ≤ g.β * sc.T ^ 2 := by
      rw [ht, div_le_iff₀ (by linarith)]
      exact hHiBound.trans (le_mul_of_one_le_right (by positivity) hOneLeAPrime)
    have hc := Q.E.tail_moment_le_pairing_infty_sub_degree _ h1 h2 h3
    rw [hUniformizationEq] at hc
    have hl := Auxiliary7.localPairing_lower_of_pullback _ hPrimePowPos _ hPairingScaleE (s := OnePoint.infty) (ZeroEstimates.Field.LowerBound.frobenius_up_infty (p.1.P : ℕ) Q.b')
      (Q.D.stepFiber Q.D.Y) HI Q.E.hDigitSumMem (Q.E.o - Q.E.projectiveFiltration.degree4) (by linarith)
    rw [hPrimePowCastEqAPrime] at hl
    have third_joint_of_generation_and_bounds : Q.secondIteratedCoord.degree4 = A' * Q.E.projectiveFiltration.degree4 := by rw [hA']; exact Q.degree_frobenius_scaling.2
    rw [third_joint_of_generation_and_bounds]
    linarith
  have hDPairingLower : ∀ z ∈ V, (loNNReal : ℝ) * Q.D.baseAndLeftWeightMass - o ≤ ProjectiveFiltration.localPairing z (loNNReal • Fs z) Q.frobeniusIteratedFiltration := by
    intro z hz
    rw [hV] at hz
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hz
    simp only [hFsDef, hleft]
    have ht := hcoe loNNReal
    rw [hLoCast] at ht
    have h1 : ((loNNReal / ((((p.1.P : ℕ) ^ Q.b : ℕ)) : ℝ≥0) : ℝ≥0) : ℝ) ≤ Q.D.lo := by
      rw [ht, div_le_iff₀ (by linarith)]; linarith
    have hc := Q.D.left_mass_sub_error_le_local_pairing v _ h1
    have hl := Auxiliary7.localPairing_lower_of_pullback _ hnpos _ hPairingScaleD (hPointProps2 v).1 _ loNNReal Q.D.baseAndLeftWeightMass Q.D.o hc
    rw [hPrimePowCastEqA] at hl
    linarith
  have hEPairingLower : ∀ z ∈ V, (loNNReal : ℝ) * Q.E.baseAndLeftWeightMass - o ≤ ProjectiveFiltration.localPairing z (loNNReal • Fs z) Q.secondIteratedCoord := by
    intro z hz
    rw [hV] at hz
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hz
    simp only [hFsDef, hleft]
    have ht := hDivAPrimeCast loNNReal
    rw [hLoCast] at ht
    have h1 : ((loNNReal / ((((p.1.P : ℕ) ^ Q.b' : ℕ)) : ℝ≥0) : ℝ≥0) : ℝ) ≤ Q.E.lo := by
      rw [ht, div_le_iff₀ (by linarith)]; linarith
    have hc := Q.E.left_mass_sub_error_le_local_pairing v _ h1
    rw [hShiftedEFiltration v] at hc
    have hl := Auxiliary7.localPairing_lower_of_pullback _ hPrimePowPos _ hPairingScaleE (hPointProps2 v).2 _ loNNReal Q.E.baseAndLeftWeightMass Q.E.o hc
    rw [hPrimePowCastEqAPrime] at hl
    linarith
  have hPhiPairingLower : ∀ z ∈ V, ((δ * a₀ : ℝ≥0) : ℝ) * xsNormSq - o ≤ ProjectiveFiltration.localPairing z ((δ * a₀) • Φ z) Q.frobeniusIteratedFiltration := by
    intro z hz
    rw [hV] at hz
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hz
    simp only [hPhiDef2, hleft]
    obtain ⟨V₀, hLoc19, hpr, hVRel⟩ := Q.zeroWitness v
    have ht := hcoe (δ * a₀)
    have hDeltaMulScaleCast : ((δ * a₀ : ℝ≥0) : ℝ) = x ^ 2 * scaleFactor4 := by rw [NNReal.coe_mul, hDeltaCast, hScaleFactorCast]
    rw [hDeltaMulScaleCast] at ht
    have hx2 : x ^ 2 ≤ 1 := pow_le_one₀ hx0.le hx1
    have h1 : ((δ * a₀ / ((((p.1.P : ℕ) ^ Q.b : ℕ)) : ℝ≥0) : ℝ≥0) : ℝ) ≤ Q.D.transfer16.betaScale2 := by
      rw [ht, Q.sizeBound4, div_le_iff₀ (by linarith)]
      exact (mul_le_of_le_one_left hScaleFactorPos.le hx2).trans hBaseLeBetaA
    have hc := Q.D.sq_norm_lower_bound_local_pairing_at_model (Q.D.ul v) (Q.D.off v) (hh v) v rfl V₀ hLoc19 hpr (Q.xs v) hVRel _ h1
    rw [Q.reduced_first_norm_eq_base v, hTNegEightEqXPow, ← hXsNormSqDef] at hc
    have hl := Auxiliary7.localPairing_lower_of_pullback _ hnpos _ hPairingScaleD (hPointProps2 v).1 _ (δ * a₀) xsNormSq
      (((δ * a₀ / ((((p.1.P : ℕ) ^ Q.b : ℕ)) : ℝ≥0) : ℝ≥0) : ℝ) * (norm2 (S.reduce2 (Q.xs Q.D.c₀)) + 1) * x ^ 8)
      (by linarith)
    rw [hPrimePowCastEqA, ht, hDeltaMulScaleCast] at hl
    rw [hDeltaMulScaleCast]
    have hE : A * (x ^ 2 * scaleFactor4 / A * (norm2 (S.reduce2 (Q.xs Q.D.c₀)) + 1) * x ^ 8) =
        x ^ 2 * scaleFactor4 * (norm2 (S.reduce2 (Q.xs Q.D.c₀)) + 1) * x ^ 8 := by
      field_simp
    have hb : x ^ 2 * scaleFactor4 * (norm2 (S.reduce2 (Q.xs Q.D.c₀)) + 1) * x ^ 8 ≤ scaleFactor4 * (Q.coords4 + 1) * x ^ 8 := by
      have h5 : x ^ 2 * (norm2 (S.reduce2 (Q.xs Q.D.c₀)) + 1) ≤ Q.coords4 + 1 :=
        (mul_le_of_le_one_left (by linarith) hx2).trans (by linarith)
      have h6 := mul_le_mul_of_nonneg_left h5 (mul_nonneg hScaleFactorPos.le hXPowEightNonneg)
      linarith
    have ho' : scaleFactor4 * (Q.coords4 + 1) * x ^ 8 ≤ o := by
      rw [ho]
      have : 0 ≤ 20 * Q.coords4 ^ 3 * g.β * x ^ 20 := by positivity
      linarith
    linarith
  have hUsPairingLower : ∀ z ∈ V, (a₀ : ℝ) * usNormSq - o ≤ ProjectiveFiltration.localPairing z (a₀ • usDecomp z) Q.secondIteratedCoord := by
    intro z hz
    rw [hV] at hz
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hz
    simp only [hUpperUnitDef, hleft]
    obtain ⟨V₀, hLoc19, hpr, hVRel⟩ := Q.witness12 v
    have ht := hDivAPrimeCast a₀
    rw [hScaleFactorCast] at ht
    have h1 : ((a₀ / ((((p.1.P : ℕ) ^ Q.b' : ℕ)) : ℝ≥0) : ℝ≥0) : ℝ) ≤ Q.E.transfer16.betaScale2 := by
      rw [ht, Q.hActivity, div_le_iff₀ (by linarith)]; linarith
    have hc := Q.E.sq_norm_lower_bound_local_pairing_at_model (Q.D.ul v) (hTauSmulUlNeCN v) (hh v) v (by rw [Q.hCoeffEq23]) V₀ hLoc19 hpr (Q.us v) hVRel _ h1
    rw [Q.reduced_second_norm_eq_base v, hTNegEightEqXPow, ← hUsNormSqDef] at hc
    have hl := Auxiliary7.localPairing_lower_of_pullback _ hPrimePowPos _ hPairingScaleE (hPointProps2 v).2 _ a₀ usNormSq
      (((a₀ / ((((p.1.P : ℕ) ^ Q.b' : ℕ)) : ℝ≥0) : ℝ≥0) : ℝ) * (norm2 (S.reduce2 (Q.us Q.D.c₀)) + 1) * x ^ 8)
      (by linarith)
    rw [hPrimePowCastEqAPrime, ht] at hl
    have hE : A' * (scaleFactor4 / A' * (norm2 (S.reduce2 (Q.us Q.D.c₀)) + 1) * x ^ 8) =
        scaleFactor4 * (norm2 (S.reduce2 (Q.us Q.D.c₀)) + 1) * x ^ 8 := by
      field_simp
    have hb : scaleFactor4 * (norm2 (S.reduce2 (Q.us Q.D.c₀)) + 1) * x ^ 8 ≤ scaleFactor4 * (Q.coords4 + 1) * x ^ 8 := by
      have h5 : norm2 (S.reduce2 (Q.us Q.D.c₀)) + 1 ≤ Q.coords4 + 1 := by linarith
      have h6 := mul_le_mul_of_nonneg_left h5 (mul_nonneg hScaleFactorPos.le hXPowEightNonneg)
      linarith
    have ho' : scaleFactor4 * (Q.coords4 + 1) * x ^ 8 ≤ o := by
      rw [ho]
      have : 0 ≤ 20 * Q.coords4 ^ 3 * g.β * x ^ 20 := by positivity
      linarith
    linarith
  have hHiMulDivLe : ∀ m : ℝ, 0 ≤ m → hiReal * (m / (g.β * sc.T ^ 2)) ≤ m := fun m hm => by
    rw [← mul_div_assoc]
    exact div_le_of_le_mul₀ (by positivity) hm (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hHiBound hm)
  have hPairingNegLower : -(HI : ℝ) * (Q.D.baseAndLeftWeightMass + Q.D.hDigitSumMem) - o ≤
      (HI : ℝ) * pairing2 Q.frobeniusIteratedFiltration (ProjectiveFiltration.constantLift (primeFrobeniusData p.1.P) (S.reduce2 (B.neg2 w.W))) := by
    have hneg := Q.D.gram_constant_lift_neg_lower_bound B hB
    rw [← (Q.iterated_coords_norm_and_gram_eq (S.reduce2 (B.neg2 w.W))).2.2.1] at hneg
    have h1 := mul_le_mul_of_nonneg_left hneg hHiRealPos.le
    have h2 := hHiMulDivLe _ hDErrorNonneg
    rw [hHiCast]
    linarith
  have hNegativeScaleLower : -(HI : ℝ) * (Q.E.baseAndLeftWeightMass + Q.E.hDigitSumMem) - o ≤
      (HI : ℝ) * pairing2 Q.secondIteratedCoord (ProjectiveFiltration.constantLift (primeFrobeniusData p.1.P) (S.reduce2 (B.neg2 w.W))) := by
    have hneg := Q.E.gram_constant_lift_neg_lower_bound B hB'
    rw [← (Q.iterated_coords_norm_and_gram_eq (S.reduce2 (B.neg2 w.W))).2.2.2] at hneg
    have h1 := mul_le_mul_of_nonneg_left hneg hHiRealPos.le
    have h2 := hHiMulDivLe _ hEErrorNonneg
    rw [hHiCast]
    linarith
  have hLoPos : 0 < loNNReal := by rw [← NNReal.coe_pos, hLoCast]; exact hLoRealPos
  have hHiPos : 0 < HI := by rw [← NNReal.coe_pos, hHiCast]; exact hHiRealPos
  have hDeltaPos : 0 < δ := by rw [← NNReal.coe_pos, hDeltaCast]; positivity
  have hδ1 : δ ≤ 1 := by rw [← NNReal.coe_le_coe, hDeltaCast, NNReal.coe_one]; exact pow_le_one₀ hx0.le hx1
  have haZeroPos : 0 < a₀ := by rw [← NNReal.coe_pos, hScaleFactorCast]; exact hScaleFactorPos
  have haZeroLeLo : a₀ ≤ loNNReal := by rw [← NNReal.coe_le_coe, hScaleFactorCast, hLoCast]; exact hBaseLeLo
  have key := gram_lower_of_finite_point_estimates (K := algClosureZMod p.1.P) (M := S.R) (p.1.P : ℕ) V hInftyNotMemV hq loNNReal HI δ a₀ hLoPos hHiPos hHiLeCardLoHalf
    hDeltaPos hδ1 haZeroPos haZeroLeLo hoNonneg2 hoOneNonneg hBProperty Fs Φ usDecomp hFs Q.D.baseAndLeftWeightMass Q.D.hDigitSumMem Q.E.baseAndLeftWeightMass Q.E.hDigitSumMem xsNormSq usNormSq
    (pairing2 (S.reduce2 (Q.xs Q.D.c₀)) (S.reduce2 (Q.us Q.D.c₀))) hΦ hu he Q.iterated_coords_have_finite_degree.1 Q.iterated_coords_have_finite_degree.2 hXsNormSqUpper hUsNormSqUpper
    hPairingInftyLower hInftyPairingSubDegreeLower hDPairingLower hEPairingLower hPhiPairingLower hUsPairingLower hPairingNegLower hNegativeScaleLower
  rw [hDeltaCast, hScaleFactorCast] at key
  rw [ho, ho₁] at key
  rw [← hx]
  have hfin := Auxiliary7.quantitative_error_bound hx0 hx1 hOneLeQBound (by rw [hXsNormSqDef]; positivity) (by rw [hUsNormSqDef]; positivity) hNLeZ hTopLeZ hBetaPos
    hBetaLeScaleFactor Q.hThetaZeroNonneg
  refine le_trans key ?_
  rw [add_assoc, add_assoc]
  exact add_le_add (le_of_eq rfl) (by linarith [hfin])

end ZetaTheory.SmallDigitFold
