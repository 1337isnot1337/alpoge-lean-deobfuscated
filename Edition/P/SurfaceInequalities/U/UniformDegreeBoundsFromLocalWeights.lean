/- Reading edition
Combines local multiplicity and lattice estimates to construct uniform degree bounds and
derive degree difference and large exponent inequalities.
-/

import P.SurfaceInequalities.L.LocalMultiplicityDiscretization
import P.SurfaceInequalities.L.LocalWeightDegreeDifferenceAssembly
import P.SurfaceInequalities.P.ProofPlanStatementsForCurveBounds

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.HodgeIndexProperty

open Module ValuedFunctionFields NumberField Coordinates4 TangentFrame IsDedekindDomain
open scoped Classical

def UniformShiftedDegreeBounds : Prop := ∀ g d : ℕ, 2 ≤ g → ∃ B : ℝ, ∀ (m : ℕ) (ε : ℝ), 2 ≤ m → 0 < ε → ∃ A A' : ℝ, ∀ (F : Type) [Field F]
  [NumberField F] (C : SmoothCurveData F) (S : Finset (HeightOneSpectrum (𝓞 F))) (r : HeightOneSpectrum (𝓞 F) → ℝ),
  finrank ℚ F ≤ d → C.genus2 = g → C.IsGoodOutside2 S →
  (∀ l ∈ S, 2 * g - 2 ≤ r l ∨ ∃ s, HasModelWithSingularMass C (l.valuation F).valuationSubring s ∧ rescalingBound g s ≤ r l) → ∃ V : ℝ,
    V ≤ B * (∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal) + Real.log |(discr F : ℝ)|) + A' ∧ (∀ h ∈ uniformCurveBounds C 1, V ≤ h) ∧
    V + (m * (m - 1) / 2 * (∑ l ∈ S, (r l + 2 * ε) * Real.log (Ideal.absNorm l.asIdeal) +
      (2 * g - 2 + ε) * Real.log |(discr F : ℝ)|) + A) ∈ uniformCurveBounds C m

theorem slot_optional_label_card_le {F : Type} [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F)))
    (r : HeightOneSpectrum (𝓞 F) → ℝ) : ∃ R : FinitePlace F →₀ ℝ,
      (∀ l, R l = if l.maximalIdeal ∈ S then r l.maximalIdeal else 0) ∧
      R.sum (fun l k => k * logAbsNorm l) = ∑ l ∈ S, r l * Real.log (Ideal.absNorm l.asIdeal) := by
  refine ⟨.onFinset (S.image FinitePlace.mk) (fun l => if l.maximalIdeal ∈ S then r l.maximalIdeal else 0) fun l hl =>
    Finset.mem_image.2 ⟨_, by_contra fun h => hl (if_neg h), FinitePlace.mk_maximalIdeal l⟩, fun l => rfl, ?_⟩
  rw [Finsupp.onFinset_sum _ (fun _ => by simp), Finset.sum_image fun a _ b _ h => FinitePlace.mk_eq_iff.1 h]
  exact Finset.sum_congr rfl fun l hl => by simp [logAbsNorm, FinitePlace.maximalIdeal_mk, hl]

theorem degree_bound_of_presentation_bound (pl : PlaceProperties) (hGoodModel : Scheme.GoodReductionHasModel) (hMassTrace : MassImpliesTraceIntegralBound) (hTranslationAut : CurveFrameVolumeBoundEquivalence) (hBase2 : Base)
    (hLocalMult : LocalMultiplicityData) (hIndepExt4 : PresentationPreservedUnderBaseChange) (hPhiLemma : FrameHeightBounds) (hScaleBound46 : CyclicGraphData.LatticeEstimates)
    (hSP : ∀ g, 2 ≤ g → SmoothCurveData.UniformPlanePresentationBound g) (hPluriVolume : UniformWeightedVolumeBound) : UniformShiftedDegreeBounds := by
  intro g d hg
  obtain ⟨n, hnPos, hHomogeneous⟩ := hSP g hg d
  obtain ⟨N₀, A₀, hfb⟩ := hPluriVolume g n hg
  obtain ⟨scaleBound5, hLower24, hScale⟩ := hScaleBound46 g ((N₀ + 1) ^ 2)
  refine ⟨scaleBound5 * (|A₀| * |hnPos|), fun m ε hm hε => ?_⟩
  obtain ⟨J, hJ⟩ := exists_rescaling_with_spread_penalty_le hg hε
  have hpa : |hnPos| + 1 ≠ 0 := by positivity
  have hProdNeZero : (|A₀| + 1) * (|hnPos| + 1) ≠ 0 := by positivity
  have he1 : ε / (4 * (|hnPos| + 1)) * (|hnPos| + 1) = ε / 4 := by field_simp
  have hEpsCancel : ε / (4 * ((|A₀| + 1) * (|hnPos| + 1))) * ((|A₀| + 1) * (|hnPos| + 1)) = ε / 4 := by
    field_simp
  have hEpsDivPos : 0 < ε / (4 * (|hnPos| + 1)) := by positivity
  have hEpsProdDivPos : 0 < ε / (4 * ((|A₀| + 1) * (|hnPos| + 1))) := by positivity
  obtain ⟨hFirstBound, hFbAux⟩ := hfb J d m _ hm hEpsDivPos
  obtain ⟨lemmaConst, hc⟩ := hPhiLemma N₀ g _ hEpsProdDivPos
  refine ⟨(m : ℝ) * ((m : ℝ) - 1) / 2 * ε + ε * d + d * |lemmaConst| + d * |hFirstBound|,
    scaleBound5 * (|A₀| * |hnPos| + |A₀| * d + d) + d * |lemmaConst|, ?_⟩
  intro F _ _ C S r hd hgen hLocalCond2 hS
  obtain ⟨z, G, hLabelBound, hGSpec⟩ := hHomogeneous F C S hd hgen hLocalCond2
  obtain ⟨K, _, _, _, _, j, P, hExistsX, hGenusAux, hH, hHNonneg, hLogHeightLe⟩ := hBase2 F C n z G hLabelBound
  have hg' : genus2 Qbar K = g := hGenusAux.trans hgen
  obtain ⟨Y, s, b, V, hYProp, hLogBound, hVolumeBound, hvol⟩ := hFbAux F K P hd hg'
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
        obtain ⟨κ, rfl, hTorus, hTorusAux⟩ := hJ ν m s h1 h2 h3
        exact .inr ⟨κ, local_data_of_multiplicities_le h4 hTorus, by linarith⟩
    · obtain ⟨ν, m, -, h2, h3, h4⟩ := link _ (weighted_model_of_unweighted_model (hGoodModel F C _ (degree_difference_of_relative_volume.valuation_subring_ne_top4 _) (hLocalCond2 _ hl)))
      exact integral_decomp_of_reciprocal_sum_zero J h4 h2 (by simpa using h3)
  have hQ : finrank ℚ F * P.H ≤ |hnPos| * (∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal) + Real.log |(discr F : ℝ)| + 1) := by
    unfold SmoothCurveData.bound at hGSpec
    have h1 := mul_le_mul_of_nonneg_right (le_abs_self hnPos) hL
    have h2 := mul_le_mul_of_nonneg_right (le_abs_self hnPos) hD
    have h3 := le_abs_self hnPos
    linarith
  have hb := hLogBound.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith))
  have hHtNonneg : 0 ≤ ht b := (pl.part.1 _ _ b b fun j => .inr (.inr ⟨j, rfl⟩)).1
  refine ⟨_, ?_, fun h hh => sub_le_iff_le_add.2 (hcmp h hh), ?_⟩
  · have c1 := mul_le_mul_of_nonneg_left (hScale K Y s b V hYProp.branch (by
      have := hYProp.le
      have := Nat.mul_le_mul (show s ≤ N₀ by omega) (show indexWeight Y ≤ N₀ by omega)
      rw [CyclicGraphData.IsEvaluationBound]
      nlinarith) hVolumeBound) hFinrankPos.le
    have c2 := mul_le_mul_of_nonneg_left hb hFinrankPos.le
    have hMulQ := mul_le_mul_of_nonneg_left hQ (abs_nonneg A₀)
    have hMulFinrank := mul_le_mul_of_nonneg_left hFinrankLeD (abs_nonneg A₀)
    have hScaleBound : scaleBound5 * (finrank ℚ F * (ht b + 1)) ≤ scaleBound5 * (|A₀| * (|hnPos| * (∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal) +
        Real.log |(discr F : ℝ)| + 1)) + |A₀| * d + d) := mul_le_mul_of_nonneg_left (by linarith) hLower24
    have hMulNeg := mul_le_mul hFinrankLeD (neg_le_abs lemmaConst)
    have hNegBound := (mul_le_mul_of_nonneg_left (neg_le_abs lemmaConst) hFinrankPos.le).trans (mul_le_mul_of_nonneg_right hFinrankLeD (abs_nonneg _))
    have hProdNonneg := mul_nonneg hFinrankPos.le (mul_nonneg hEpsProdDivPos.le hHtNonneg)
    linarith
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

theorem log_abs_discr_nonneg44 (F : Type) [Field F] [NumberField F] : 0 ≤ Real.log |(discr F : ℝ)| := by
  rw [← Int.cast_abs]
  exact Real.log_intCast_nonneg _

theorem degree_difference_bound (h : UniformShiftedDegreeBounds) (hF : DegreeBoundsNonemptyAndBoundedBelow) : DegreeGapBoundOfLocalWeights := by
  intro g d m ε hg hm hε
  obtain ⟨B, h⟩ := h g d hg
  obtain ⟨A, A', h⟩ := h m (ε / 2) hm (half_pos hε)
  refine ⟨A, fun F _ _ C S r hd hgen hLocalCond2 hS => ?_⟩
  obtain ⟨V, -, h1, h2⟩ := h F C S r hd hgen hLocalCond2 hS
  have e1 : V ≤ degree3 C 1 := le_csInf (hF F C 1 (hgen ▸ hg) one_pos).1 h1
  have e2 : degree3 C m ≤ _ := csInf_le (hF F C m (hgen ▸ hg) (by omega)).2 h2
  have hTwoLeM : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hTermNonneg := mul_nonneg (show (0 : ℝ) ≤ m * (m - 1) / 2 by nlinarith) (mul_nonneg (half_pos hε).le (log_abs_discr_nonneg44 F))
  rw [mul_div_cancel₀ _ two_ne_zero] at e2
  linarith

theorem degree_difference_bound_base_change (h : UniformShiftedDegreeBounds) : BaseChangeVolumeBound := by
  intro g d ε hg hε
  obtain ⟨B, h⟩ := h g d hg
  obtain ⟨m₀, hm₀⟩ := exists_nat_ge (B / (ε / 2))
  refine ⟨m₀ + 2, fun m hm => ?_⟩
  obtain ⟨A, A', h⟩ := h m (ε / 4) (by omega) (by positivity)
  refine ⟨A + A', fun F E _ _ _ _ _ C C' p S r hd hgen hp hLocalCond2 hS n t s γ γ' a1 a2 a3 hIterTwoPowAck hIterAckFive hIterAckSix => ?_⟩
  obtain ⟨V, h1, -, h2⟩ := h F C S r hd hgen hLocalCond2 hS
  refine (h2 E C' p hp n t s γ γ' a1 a2 a3 hIterTwoPowAck hIterAckFive hIterAckSix).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  have g2 : (2 : ℝ) ≤ g := by exact_mod_cast hg
  have hmLower : (m₀ + 2 : ℝ) ≤ m := by exact_mod_cast hm
  have m0 : (0 : ℝ) ≤ m₀ := m₀.cast_nonneg
  have hD := log_abs_discr_nonneg44 F
  have hL : 0 ≤ ∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal) := Finset.sum_nonneg fun l _ => Real.log_natCast_nonneg _
  have hR : 0 ≤ ∑ l ∈ S, r l * Real.log (Ideal.absNorm l.asIdeal) := Finset.sum_nonneg fun l hl => mul_nonneg
    ((hS l hl).elim (fun h => by linarith) fun ⟨s, h, h'⟩ => (spread_penalty_nonneg hg (bound_nonneg_of_model h)).trans h')
    (Real.log_natCast_nonneg _)
  simp only [add_mul _ _ (Real.log (Ideal.absNorm _)), Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [div_le_iff₀ (half_pos hε)] at hm₀
  have hBLe : B ≤ m ^ 2 / 2 * (ε / 2) := hm₀.trans (mul_le_mul_of_nonneg_right (by nlinarith) (half_pos hε).le)
  have hMulRight := mul_le_mul_of_nonneg_right hBLe (add_nonneg hL hD)
  have hNonnegHalf := mul_nonneg (show (0 : ℝ) ≤ m / 2 by positivity) (add_nonneg (add_nonneg hR (mul_nonneg (half_pos hε).le hL))
    (mul_nonneg (show (0 : ℝ) ≤ 2 * g - 2 + ε / 4 by linarith) hD))
  have hSqNonneg := mul_nonneg (sq_nonneg (m : ℝ)) (mul_nonneg hε.le hD)
  linarith

theorem inequality_of_large_exponent_bound (h : BaseChangeVolumeBound) : UniformCurveHeightEstimate := fun g d ε hg hε => (h g d ε hg hε).imp fun _ h m hm =>
  (h m hm).imp fun _ h F E _ _ _ _ _ C C' p S r hd hgen hp hLocalCond2 hS => h F E C C' p S (fun l => r l) hd hgen hp hLocalCond2
    fun l hl => (hS l hl).imp (fun h => by
      have : (2 * g : ℝ) ≤ r l + 2 := by exact_mod_cast (by omega : 2 * g ≤ r l + 2)
      linarith) fun ⟨ν, h, h'⟩ => ⟨ν, weighted_model_of_unweighted_model h, (spread_penalty_le_three_mul hg _).trans (by exact_mod_cast h')⟩

end ArithmeticCore.BogomolovMiyaokaYauTheory.HodgeIndexProperty
