/- Reading edition
Discretizes local multiplicities with an explicit cutoff and combines shifted degree
bounds with lower boundedness to obtain effective degree difference estimates.
-/

import P.SurfaceInequalities.B.BmyEffectiveInputStatements
import P.SurfaceInequalities.U.UniformDegreeBoundsFromLocalWeights
import P.SurfaceInequalities.S.ScalarExtensionAndBaseEstimates
import P.SurfaceInequalities.G.GaloisDescentForCurveFieldEmbeddings
import P.SurfaceInequalities.F.FrameEstimatesForSquaredFunctions
import P.SurfaceInequalities.R.RestrictionOfComplexCurveEmbeddings
import P.SurfaceInequalities.C.CurveAndFrameBoundEquivalence

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.HodgeIndexProperty.EffectiveDegreeComparison
open Module ValuedFunctionFields NumberField Coordinates4 TangentFrame IsDedekindDomain Vojta
open scoped Classical

theorem exists_rescaling_with_spread_penalty_le {g : ℕ} (hg : 2 ≤ g) {ε : ℝ} (hε : 0 < ε) {J : ℕ} (hIndexJ : (2 * g - 2 + 3 * dim g 2) / ε ≤ J)
    (ν : ℕ) (m : ℕ → ℕ) (s : ℝ) (hν : ν ≤ dim g 2) (hm : ∀ i, 0 < m i)
    (hs : ∑ i ∈ Finset.range ν, (1 / m i : ℝ) ≤ s) : ∃ κ : SpreadIndex g J, κ.ν = ν ∧ (∀ j < ν, κ.m j ≤ m j) ∧
      κ.rescalingBound ≤ rescalingBound g s + ε := by
  have g2 : (2 : ℝ) ≤ g := by exact_mod_cast hg
  obtain ⟨α, a0, a1, e⟩ := exists_spread_penalty_representation hg s
  have hJSuccPos : (0 : ℝ) < J + 1 := by positivity
  have f1 := Nat.floor_le (mul_nonneg a0 hJSuccPos.le)
  have f2 := Nat.lt_floor_add_one (α * (J + 1))
  obtain ⟨κ, hNuEq, hCoordEq32, hAlphaEq10⟩ : ∃ κ : SpreadIndex g J, κ.ν = ν ∧ (∀ j < ν, κ.m j = min (m j) (J + 1)) ∧
      κ.α * (J + 1) = ⌊α * (J + 1)⌋₊ := by
    refine ⟨(⟨ν, by omega⟩, fun j => ⟨min (m j - 1) J, by omega⟩, ⟨⌊α * (J + 1)⌋₊, ?_⟩), rfl, fun j hj => ?_,
      div_mul_cancel₀ _ hJSuccPos.ne'⟩
    · have : (⌊α * (J + 1)⌋₊ : ℝ) < J + 2 := by nlinarith
      exact_mod_cast this
    · have := hm j
      simp only [SpreadIndex.m, dif_pos (hj.trans_le hν)]
      omega
  refine ⟨κ, hNuEq, fun j hj => hCoordEq32 j hj ▸ min_le_left _ _, ?_⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = 1 / (J + 1) := ⟨_, rfl⟩
  have d0 : 0 < δ := hδ ▸ one_div_pos.2 hJSuccPos
  have hAlphaLe : κ.α ≤ α := le_of_mul_le_mul_right (hAlphaEq10 ▸ f1) hJSuccPos
  have hAlphaDiffLe : α - κ.α ≤ δ := by rw [hδ, le_div_iff₀ hJSuccPos]; linarith
  have hInvSumLe : ∑ i ∈ Finset.range ν, (1 / κ.m i : ℝ) ≤ s + dim g 2 * δ := by
    refine (Finset.sum_le_sum (g := fun i => 1 / (m i : ℝ) + δ) fun i hi => ?_).trans ?_
    · rw [hCoordEq32 i (Finset.mem_range.1 hi)]
      rcases min_choice (m i) (J + 1) with h | h <;> rw [h]
      · linarith
      · rw [hδ, Nat.cast_succ]
        exact le_add_of_nonneg_left (by positivity)
    · rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      exact add_le_add hs (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hν) d0.le)
  have hZLe : κ.z ≤ α ^ 2 * (s + dim g 2 * δ) :=
    mul_le_mul (pow_le_pow_left₀ κ.alpha_nonneg2 hAlphaLe 2) (hNuEq ▸ hInvSumLe) (by positivity) (by positivity)
  have hAlphaSqMulLe : α ^ 2 * (dim g 2 * δ) ≤ dim g 2 * δ := mul_le_of_le_one_left (by positivity) (pow_le_one₀ a0 a1)
  have hDeltaErrLe : (2 * g - 2 + 3 * dim g 2) * δ ≤ ε := by
    rw [hδ, mul_one_div, div_le_iff₀' hJSuccPos]
    rw [div_le_iff₀ hε] at hIndexJ
    linarith
  have hScaledLe := mul_le_mul_of_nonneg_left hAlphaDiffLe (by linarith : (0 : ℝ) ≤ 2 * g - 2)
  rw [e, SpreadIndex.rescalingBound]
  linarith

def EffectiveShiftedDegreeBounds : Prop := ∃ c : ℕ × ℕ × ℕ × RealWithInverse → ℝ, ShiftChainCondition c ∧ ∀ (g d m : ℕ) (ε : ℝ), 2 ≤ g → 2 ≤ m → 0 < ε →
  ∃ A : ℝ, A = c (g, d, m, ofReal2 ε) ∧ ∀ (F : Type) [Field F]
  [NumberField F] (C : SmoothCurveData F) (S : Finset (HeightOneSpectrum (𝓞 F))) (r : HeightOneSpectrum (𝓞 F) → ℝ),
  finrank ℚ F ≤ d → C.genus2 = g → C.IsGoodOutside2 S →
  (∀ l ∈ S, 2 * g - 2 ≤ r l ∨ ∃ s, HasModelWithSingularMass C (l.valuation F).valuationSubring s ∧ rescalingBound g s ≤ r l) → ∃ V : ℝ,
    (∀ h ∈ uniformCurveBounds C 1, V ≤ h) ∧
    V + (m * (m - 1) / 2 * (∑ l ∈ S, (r l + 2 * ε) * Real.log (Ideal.absNorm l.asIdeal) +
      (2 * g - 2 + ε) * Real.log |(discr F : ℝ)|) + A) ∈ uniformCurveBounds C m

theorem degree_bound_of_presentation_bound (hGoodModel : Scheme.GoodReductionHasModel) (hMassTrace : MassImpliesTraceIntegralBound) (hTranslationAut : CurveFrameVolumeBoundEquivalence) (hBase2 : Base)
    (hLocalMult : LocalMultiplicityData) (hIndepExt4 : PresentationPreservedUnderBaseChange) (hPhiLemma : FirstPluriformHeightBound) (hSP : PlaneModelHeightBound) (hPluriVolume : PluricanonicalVolumeBound) : EffectiveShiftedDegreeBounds := by
  obtain ⟨cn, hCnSpec, hCnBound, ta, hSP⟩ := hSP
  obtain ⟨cN, c₀, cf, hIsTermBinary, t₀, hComparison, hPluriVolume⟩ := hPluriVolume
  obtain ⟨cc, hShiftChain6, hPhiLemma⟩ := hPhiLemma
  obtain ⟨chainFn, hShiftChain, hChainSpec⟩ : ∃ c : ℕ × ℕ × ℕ × RealWithInverse → ℕ, ShiftChainCondition c ∧ ∀ p,
      c p = ⌈(2 * p.1 - 2 + 3 * ((2 * 2 - 1) * (p.1 - 1) : ℕ) : ℝ) / p.2.2.2.val⌉₊ :=
    ⟨_, (ShiftChainCondition.bounded_div_val (by fun_prop) (by fun_prop)).nat_ceil, fun _ => rfl⟩
  obtain ⟨c1, t1, e1⟩ : ∃ c : ℕ × ℕ × ℕ × RealWithInverse → RealWithInverse, ShiftChainCondition c ∧ ∀ p,
      c p = ofReal2 (p.2.2.2.val / (4 * (|hCnSpec (p.1, p.2.1)| + 1))) :=
    ⟨_, ShiftChainCondition.bounded_mk_div (by fun_prop) (by fun_prop) fun p => by linarith [abs_nonneg (hCnSpec (p.1, p.2.1))], fun _ => rfl⟩
  obtain ⟨c2, t2, e2⟩ : ∃ c : ℕ × ℕ × ℕ × RealWithInverse → RealWithInverse, ShiftChainCondition c ∧ ∀ p,
      c p = ofReal2 (p.2.2.2.val / (4 * ((|c₀ (p.1, cn (p.1, p.2.1))| + 1) * (|hCnSpec (p.1, p.2.1)| + 1)))) :=
    ⟨_, ShiftChainCondition.bounded_mk_div (by fun_prop) (by fun_prop) fun p => by
      nlinarith [abs_nonneg (hCnSpec (p.1, p.2.1)), abs_nonneg (c₀ (p.1, cn (p.1, p.2.1)))], fun _ => rfl⟩
  refine ⟨fun p => (p.2.2.1 : ℝ) * ((p.2.2.1 : ℝ) - 1) / 2 * p.2.2.2.val + p.2.2.2.val * p.2.1 +
    p.2.1 * |cc (cN (p.1, cn (p.1, p.2.1)), p.1, c2 p)| +
    p.2.1 * |cf (p.1, cn (p.1, p.2.1), chainFn p, p.2.1, p.2.2.1, c1 p)|, by fun_prop, fun g d m ε hg hm hε => ?_⟩
  obtain ⟨n, bZero, en, hCommuteProj, homogeneousSpan⟩ := hSP g d hg
  obtain ⟨N₀, A₀, inverseTolBound, e₀, hfb⟩ := hPluriVolume g n hg
  obtain ⟨J, hJEq3⟩ : ∃ J, J = chainFn (g, d, m, ofReal2 ε) := ⟨_, rfl⟩
  have hIndexJ := exists_rescaling_with_spread_penalty_le hg hε (J := J) (by rw [hJEq3, hChainSpec]; exact Nat.le_ceil _)
  have hpa : |bZero| + 1 ≠ 0 := by positivity
  have hProdNeZero : (|A₀| + 1) * (|bZero| + 1) ≠ 0 := by positivity
  have he1 : ε / (4 * (|bZero| + 1)) * (|bZero| + 1) = ε / 4 := by field_simp
  have hEpsCancel : ε / (4 * ((|A₀| + 1) * (|bZero| + 1))) * ((|A₀| + 1) * (|bZero| + 1)) = ε / 4 := by
    field_simp
  have hEpsDivPos : 0 < ε / (4 * (|bZero| + 1)) := by positivity
  have hEpsProdDivPos : 0 < ε / (4 * ((|A₀| + 1) * (|bZero| + 1))) := by positivity
  obtain ⟨firstConst, hBracketImage, hLinearApproach⟩ := hfb J d m _ hm hEpsDivPos
  obtain ⟨phiConst, hPhiSpec, hc⟩ := hPhiLemma N₀ g _ hEpsProdDivPos
  refine ⟨(m : ℝ) * ((m : ℝ) - 1) / 2 * ε + ε * d + d * |phiConst| + d * |firstConst|, by
    simp only [e1, e2, hBracketImage, hPhiSpec, hJEq3, inverseTolBound, e₀, en, hCommuteProj], ?_⟩
  clear hBracketImage hPhiSpec hJEq3 inverseTolBound e₀ en hCommuteProj e1 e2 hChainSpec
  intro F _ _ C S r hd hgen hLocalCond2 hS
  obtain ⟨z, G, hLabelBound, hGSpec⟩ := homogeneousSpan F C S hd hgen hLocalCond2
  obtain ⟨K, _, _, _, _, j, P, hExistsX, hGenusAux, hH, hHNonneg, hLogHeightLe⟩ := hBase2 F C n z G hLabelBound
  have hg' : genus2 Qbar K = g := hGenusAux.trans hgen
  obtain ⟨Y, s, b, V, hYProp, hLogBound, hVolumeBound, hvol⟩ := hLinearApproach F K P hd hg'
  have hYxInputs : P.IsDefinedOver F Y.x := hYProp.rat
  have hcmp := hc F K C j hExistsX n P Y s b V hLogHeightLe hYProp hVolumeBound
  have hg2 : 2 ≤ genus2 Qbar K := hg' ▸ hg
  have hFinrankPos : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hFinrankLeD : (finrank ℚ F : ℝ) ≤ d := by exact_mod_cast hd
  have hL : 0 ≤ ∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal) :=
    Finset.sum_nonneg fun l _ => Real.log_natCast_nonneg _
  have hD : 0 ≤ Real.log |(discr F : ℝ)| := by
    rw [← Int.cast_abs]
    exact Real.log_intCast_nonneg _
  obtain ⟨R, hRBound, hRCardLe⟩ := slot_optional_label_card_le S fun l => r l + ε
  have hSlotProp : ∀ l, SpreadPenaltyBound P Y g l J (R l) := fun l => by
    have link := fun s h => hg' ▸ hLocalMult F K C j hExistsX n P Y l s hg2 hLogHeightLe hYxInputs h
    rw [hRBound]
    split_ifs with hl
    · rcases hS _ hl with h | ⟨s, hs, h⟩
      · exact .inl (by linarith)
      · obtain ⟨ν, m, h1, h2, h3, h4⟩ := link s hs
        obtain ⟨κ, rfl, hCoordEq32, hAlphaEq10⟩ := hIndexJ ν m s h1 h2 h3
        exact .inr ⟨κ, local_data_of_multiplicities_le h4 hCoordEq32, by linarith⟩
    · obtain ⟨ν, m, -, h2, h3, h4⟩ := link _ (weighted_model_of_unweighted_model (hGoodModel F C _ (degree_difference_of_relative_volume.valuation_subring_ne_top4 _) (hLocalCond2 _ hl)))
      exact integral_decomp_of_reciprocal_sum_zero J h4 h2 (by simpa using h3)
  have hQ : finrank ℚ F * P.H ≤ |bZero| * (∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal) + Real.log |(discr F : ℝ)| + 1) := by
    unfold SmoothCurveData.bound at hGSpec
    have h1 := mul_le_mul_of_nonneg_right (le_abs_self bZero) hL
    have h2 := mul_le_mul_of_nonneg_right (le_abs_self bZero) hD
    have h3 := le_abs_self bZero
    linarith
  have hb := hLogBound.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith))
  refine ⟨_, fun h hh => sub_le_iff_le_add.2 (hcmp h hh), ?_⟩
  intro E _ _ _ C' p hp
  have : Algebra.IsAlgebraic ℚ E := NumberField.isAlgebraic E
  have : Algebra.IsAlgebraic F E := Algebra.IsAlgebraic.tower_top (K := ℚ) F
  let φ : E →ₐ[F] Qbar := IsAlgClosed.lift
  let _ : Algebra E Qbar := φ.toRingHom.toAlgebra
  have hcomp : ∀ a : F, up (algebraMap F E a) = up a := fun a => φ.commutes a
  obtain ⟨j', hJPrimeEmb, hRangeIff⟩ := hIndepExt4 F K C j hExistsX n P hLogHeightLe E C' p hcomp hp
  have hInputsBaseChange : ∀ y, P.IsDefinedOver F y → P.IsDefinedOver E y := fun y hy γ _ => hy γ fun a => γ.commutes a
  have hInputsInRange : ∀ y, P.IsDefinedOver F y → y ∈ Set.range j' := fun y hy => (hRangeIff y).1 (hInputsBaseChange y hy)
  refine (hTranslationAut E K C' j' hJPrimeEmb Y m _ (hInputsInRange _ hYxInputs) (by omega)).2 ?_
  intro N f γ γ' hF
  have hIn : IsInBaseField F ≤ IsInBaseField E := by
    rintro _ ⟨c, rfl⟩
    exact ⟨algebraMap F E c, hcomp c⟩
  have hN : TangentFrame.AdmissibleLocalBasisMatrices P Y m f γ γ' := by
    refine ⟨fun v => ⟨(hF.inf v).1, fun i σ hσ => ?_⟩,
      fun v => ⟨(hF.fin v).1, fun i v' V hv' hV => ?_⟩, hF.unit⟩
    · exact (hMassTrace E K C' j' hJPrimeEmb F n P Y σ m hInputsInRange hYxInputs _
        (degree_difference_of_relative_volume.sum_smul_mem_embedding_range C' j' hJPrimeEmb _ _ hF.mem) ((hF.inf v).2 i σ hσ)).1 hm
    · obtain ⟨c, hc, u, -, he⟩ := (hF.fin v).2 i v' V hv' hV
      exact ⟨c, hc, u, he⟩
  have hVolApp := hvol E R N f γ γ' hIn hSlotProp hF.basis.1 hF.basis.2 hN
  have hEF : (finrank ℚ E : ℝ) = finrank ℚ F * finrank F E := by
    exact_mod_cast (Module.finrank_mul_finrank ℚ F E).symm
  have hTwoLeM : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hc1 : (1 : ℝ) ≤ m * (m - 1) / 2 := by nlinarith
  refine degree_difference_of_relative_volume.le_mul_of_factorization hVolApp hEF (Nat.cast_nonneg _) ?_
  refine degree_difference_of_relative_volume.degree_error_bound_of_auxiliary_bounds hc1 hε hL hD hFinrankPos hFinrankLeD (abs_nonneg _) (abs_nonneg _) he1 hEpsCancel
    hEpsDivPos.le hEpsProdDivPos.le hQ hb (sub_add_cancel _ _).ge hRCardLe.le ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l _ => by ring

theorem degree_difference_bound (h : EffectiveShiftedDegreeBounds) (hF : DegreeBoundsNonemptyAndBoundedBelow) : DegreeDifferenceBound := by
  obtain ⟨c, hShiftChain6, h⟩ := h
  have t : ShiftChainCondition fun p : ℕ × ℕ × ℕ × RealWithInverse => ofReal2 (p.2.2.2.val / 2) :=
    ShiftChainCondition.bounded_mk_div (by fun_prop) (by fun_prop) fun _ => one_le_two
  refine ⟨fun p => c (p.1, p.2.1, p.2.2.1, ofReal2 (p.2.2.2.val / 2)),
    hShiftChain6.comp (.pair2 (by fun_prop) (.pair2 (by fun_prop) (.pair2 (by fun_prop) t))), fun g d m ε hg hm hε => ?_⟩
  obtain ⟨A, eA, h⟩ := h g d m (ε / 2) hg hm (half_pos hε)
  refine ⟨A, eA, fun F _ _ C S r hd hgen hLocalCond2 hS => ?_⟩
  obtain ⟨V, h1, h2⟩ := h F C S r hd hgen hLocalCond2 hS
  have e1 : V ≤ degree3 C 1 := le_csInf (hF F C 1 (hgen ▸ hg) one_pos).1 h1
  have e2 : degree3 C m ≤ _ := csInf_le (hF F C m (hgen ▸ hg) (by omega)).2 h2
  have hTwoLeM : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hTermNonneg := mul_nonneg (show (0 : ℝ) ≤ m * (m - 1) / 2 by nlinarith) (mul_nonneg (half_pos hε).le (log_abs_discr_nonneg44 F))
  rw [mul_div_cancel₀ _ two_ne_zero] at e2
  linarith

end ArithmeticCore.BogomolovMiyaokaYauTheory.HodgeIndexProperty.EffectiveDegreeComparison

namespace ArithmeticCore.Vojta
open BogomolovMiyaokaYauTheory HodgeIndexProperty

theorem effective_local_weight_degree_bound : DegreeDifferenceReduction := fun g l f c p b =>
  have hSchemeApp := embedding_sum_eq_of_restriction g.scheme_inputs_hold
  EffectiveDegreeComparison.degree_difference_bound (EffectiveDegreeComparison.degree_bound_of_presentation_bound g.good_reduction_has_model (frame_estimates_of_mass_le_one g.saturated_of_lift_base g.scheme_inputs_hold g.schemeData2 g.schemeComparison hSchemeApp)
    (curve_bound_iff_frame_bound g.saturated_of_lift_base g.place g.scheme_inputs_hold g.schemeData2 g.isGalois2 g.varietyData g.varietyBounds g.valuationExtension g.schemeExtension hSchemeApp)
    (base_estimates_of_scheme_inputs g.scheme_inputs_hold g.schemeData2 g.isGalois2 g.varietyBounds g.towerInput3 g.expTower) l (curve_field_embedding_after_base_change g.scheme_inputs_hold g.place) c p b) f

end ArithmeticCore.Vojta
