/- Reading edition
Proves `e_mul_T_sq_le_inv_Z_pow`: if `E.withinBounds (K + 2)`, then `E.sc.e * E.sc.T ^ 2 ≤ (E.Z
^ K)⁻¹`. Proves `gram_add_coupling_lower`: for each `k`, there are `k'` and `c` such that the
lower bound below holds for every `E` with `E.withinBounds c`. The hypotheses bound `m` and `r`,
require `GaloisWeightFamily.On2 E.g m a` and `GaloisWeightFamily.On2 E.g m s`, require `a τ j μ
≤ s τ j μ` for all `τ j μ`, and assume `E.liftStable m r (E.Z ^ k')⁻¹ s` and
`E.AdmissibleModulus m r E.top`. They also assume `Uniform2 D`, `Uniform2 (pair2 W D')`, and
`Uniform2 A`. Two `prob` hypotheses bound disagreement of `E.upper_companion` values and failure
of the `E.w.galoisIntegerLift` additive relation by `E.sc.τ / 8`. The conclusion is
`totalCrossEnergy m a a - (E.Z ^ k)⁻¹ ≤ pairing2 (E.restrictedGather a (E.complementModulus E.υ)
W ⊞₂ E.restrictedGather s E.top D) (E.restrictedGather a E.top A)`. The proof uses imported
bounds including `size_params_top`, `norm_rows_sq_le_self_pairing_add`, and
`profile_self_pairing_le_cube`. Warning: `hHouseNonneg` is not a nonnegativity statement,
`hImageAdmissible` concerns `E.complementModulus E.υ` rather than an image, and `hWitness` is a
defining equation rather than a witness.
-/

module

public import P.Zeta.G.GatherConcentrationEstimates
public import P.Zeta.T.TopAndReducedModulusSizeParams
public import P.Zeta.G.GatheredRowAndSumNormBounds
public import P.Zeta.T.TopModulusProfileSizeBounds
public import P.Zeta.G.GatheredProfileGeometry
public import P.Zeta.D.DominatedProfileSignedShiftStability
public import P.Zeta.G.GramLeftDifferenceBound
public import P.Zeta.R.ReductionGramMonotonicity
public import P.PrimeCoordinates.B.BoxSumAndControlledApproxCalculus

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.AdditiveCouplingBounds
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem e_mul_T_sq_le_inv_Z_pow (E : ZeroDensityData2 L) (K : ℕ) (hE : E.withinBounds (K + 2)) : E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ K)⁻¹ := by
  have he : E.sc.e ≤ (E.sc.T ^ E.depth6)⁻¹ := E.width_params_exist.1.1.1
  have hT : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.hundred_le_T
  have hTPos : 0 < E.sc.T := lt_of_lt_of_le one_pos hT
  have hOneLeZ : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hundred_le
  have hcR : K + 2 ≤ E.depth6 := hE.1
  have hZT : E.Z ≤ E.sc.T := le_trans (le_self_pow₀ hOneLeZ (by omega)) hE.2.1
  have hsplit : E.sc.T ^ E.depth6 = E.sc.T ^ (E.depth6 - 2) * E.sc.T ^ 2 := by
    rw [← pow_add]; congr 1; omega
  have h1 : E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ E.depth6)⁻¹ * E.sc.T ^ 2 :=
    mul_le_mul_of_nonneg_right he (by positivity)
  rw [hsplit, mul_inv, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one] at h1
  refine h1.trans ((inv_anti₀ (by positivity) (pow_le_pow_right₀ hT (by omega : K ≤ E.depth6 - 2))).trans ?_)
  exact inv_anti₀ (pow_pos (lt_of_lt_of_le one_pos hOneLeZ) _) (pow_le_pow_left₀ (by linarith) hZT K)


set_option maxHeartbeats 400000 in
theorem gram_add_coupling_lower : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ (m r : ℕ) (a s : GaloisWeightFamily L), 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → GaloisWeightFamily.On2 E.g m a → GaloisWeightFamily.On2 E.g m s →
      (r : ℝ) ≤ E.Z ^ 3 → (∀ τ j μ, a τ j μ ≤ s τ j μ) → E.liftStable m r (E.Z ^ k')⁻¹ s → E.AdmissibleModulus m r E.top →
      ∀ (D D' A : SampleDomain → ResidueVector E.w.D E.top) (W : SampleDomain → ResidueVector E.w.D (E.complementModulus E.υ)),
        Uniform2 D → Uniform2 (pair2 W D') → Uniform2 A → prob (fun ω => E.upper_companion r D ω ≠ E.upper_companion r D' ω) ≤ E.sc.τ / 8 →
        prob (fun ω => E.w.galoisIntegerLift 1 A ω ≠ E.w.galoisIntegerLift 1 W ω + 1 * E.w.galoisIntegerLift 1 D' ω) ≤ E.sc.τ / 8 →
        totalCrossEnergy m a a - (E.Z ^ k)⁻¹ ≤ pairing2 (E.restrictedGather a (E.complementModulus E.υ) W ⊞₂ E.restrictedGather s E.top D) (E.restrictedGather a E.top A) := by
  intro k
  obtain ⟨cF, hF⟩ := size_params_top (L := L)
  obtain ⟨c1, h1⟩ := ZetaTheory.ZeroDensityData2.dist_mapRefl_gatheredSum_tagged_le (L := L) 1 (k + 3)
  obtain ⟨cN, hN⟩ := ZetaTheory.ZeroDensityData2.ExistenceBounds.norm_rows_sq_le_self_pairing_add (L := L)
  obtain ⟨cG, hG⟩ := ZetaTheory.ZeroDensityData2.ExistenceBounds.profile_self_pairing_le_cube (L := L)
  refine ⟨k + 3, cF + c1 + cN + cG + k + 5, ?_⟩
  intro E hE m r a s hm1 hmLeZ hmn haHyp hsHyp hr hle hGood hValid D D' A W hD hDomainAux hA hres hFormula
  have hHundredLeZ : (100 : ℝ) ≤ E.Z := E.hundred_le
  have hOneLeZ : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) hHundredLeZ
  have hZPos : 0 < E.Z := by linarith
  have hOneLeExponent : 1 ≤ E.depth6 := le_trans (by omega) hE.1
  have hTwoLeExponent : 2 ≤ E.depth6 := le_trans (by omega) hE.1
  have hErrorTSqLeInvZPow : E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ (k + 3))⁻¹ := e_mul_T_sq_le_inv_Z_pow E (k + 3) (hE.mono (by omega))
  obtain ⟨aWitness, hASizeParamsComplement⟩ := hF E (hE.mono (by omega)) m r a hm1 hmLeZ hmn haHyp hr hValid
  obtain ⟨sWitness, hSSizeParamsComplement⟩ := hF E (hE.mono (by omega)) m r s hm1 hmLeZ hmn hsHyp hr hValid
  have htA : ShiftChainCondition E.w E.sc E.depth6 E.B m a := ⟨hm1, hmn, E.g, E.width_params_exist, E.hAdmit, haHyp⟩
  have htS : ShiftChainCondition E.w E.sc E.depth6 E.B m s := ⟨hm1, hmn, E.g, E.width_params_exist, E.hAdmit, hsHyp⟩
  have hTopAdmissible2 : IsAdmissibleExtension E.w E.sc m E.top := aWitness.2.2.2.2
  have hImageAdmissible : IsAdmissibleExtension E.w E.sc m (E.complementModulus E.υ) := hASizeParamsComplement.2.2.2.2
  have hD' : Uniform2 D' := hDomainAux.snd
  set ε : ℝ := (E.Z ^ (k + 3))⁻¹ with hε
  have hε0 : 0 ≤ ε := by positivity
  have hEpsilonLeOne : ε ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hOneLeZ)
  have hInvZPowEqEpsilonMulCube : (E.Z ^ k)⁻¹ = ε * E.Z ^ 3 := by
    rw [hε, pow_add, mul_inv, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]
  have s1 : dist (E.restrictedGather s E.top D) (E.restrictedGather s E.top D') ≤ ε := hGood E.top E.top D D' hValid hValid hD hD' hres
  let boolModulus : Bool → ℕ := fun b => cond b E.top (E.complementModulus E.υ)
  have hq : ∀ b, NeZero (boolModulus b) := fun b => by
    cases b
    · exact E.complementModulus_neZero _
    · exact E.top_neZero
  let residueMapOfBool : ∀ b, SampleDomain → ResidueVector E.w.D (boolModulus b) := fun b => Bool.rec (motive := fun b => SampleDomain → ResidueVector E.w.D (boolModulus b)) W D' b
  let weightFamilyOfBool : Bool → GaloisWeightFamily L := fun b => cond b s a
  have hSizeParams : ∀ b, E.SizeParams m (weightFamilyOfBool b) (boolModulus b) := fun b => by
    cases b
    · exact hASizeParamsComplement
    · exact sWitness
  have hCombined : E.jointlyNondegenerate residueMapOfBool := by
    let e : (ResidueVector E.w.D (E.complementModulus E.υ) × ResidueVector E.w.D E.top) ≃ (∀ b, ResidueVector E.w.D (boolModulus b)) :=
      { toFun := fun p b => Bool.rec (motive := fun b => ResidueVector E.w.D (boolModulus b)) p.1 p.2 b
        invFun := fun f => (f false, f true)
        left_inv := fun p => rfl
        right_inv := fun f => funext fun b => by cases b <;> rfl }
    have := Locality.nondegenerate_comp_equiv hDomainAux e
    unfold ZeroDensityData2.jointlyNondegenerate
    convert this using 1
    funext o b
    cases b <;> rfl
  have hcard : (Fintype.card Bool : ℝ) ≤ E.Z ^ 1 := by simp; linarith
  have s2 := h1 E (hE.mono (by omega)) m weightFamilyOfBool boolModulus residueMapOfBool hcard hSizeParams hCombined
  have hBoolMetric : ∀ {X : Type} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] (u : Bool → X),
      coneSum Finset.univ u = u false ⊞₂ u true := by
    intro X _ _ _ u
    rw [Fintype.univ_bool, AuxiliaryTheory.PrimeCoordinates.DigitPartitions.finsetBoxSum_pair (by decide) u, AuxiliaryTheory.MetricCone.box_comm]
  rw [ZeroDensityData2.combinedOutput, hBoolMetric, hBoolMetric] at s2
  change dist (E.S.reduce2 (E.ℛ.evalOrZero a (E.complementModulus E.υ) W ⊞₂ E.ℛ.evalOrZero s E.top D'))
    (E.restrictedGather a (E.complementModulus E.υ) W ⊞₂ E.restrictedGather s E.top D') ≤ ε at s2
  have hTransferBound := ZetaTheory.RealizationSystem.dist_shift_box_add_of_profile_le E.ℛ hOneLeExponent htA htS hle hImageAdmissible hTopAdmissible2 hTopAdmissible2 hDomainAux hA 1 (Or.inl rfl) hFormula
  have hChain := (ZetaTheory.ImportedHeightTransferSite.ReductionIndependence.dist_reduce_le E.S _ _).trans hTransferBound
  set u := E.ℛ.evalOrZero a E.top A with hu
  set v := E.ℛ.evalOrZero s E.top D' with hWitness
  set x := E.ℛ.evalOrZero a (E.complementModulus E.υ) W with hx
  set combinedRows := E.restrictedGather a (E.complementModulus E.υ) W ⊞₂ E.restrictedGather s E.top D with hV0
  set Y := E.S.reduce2 (u ⊞₂ v) with hY
  set U := E.restrictedGather a E.top A with hU
  have d1 : dist combinedRows (E.restrictedGather a (E.complementModulus E.υ) W ⊞₂ E.restrictedGather s E.top D') ≤ ε := by
    have := AuxiliaryTheory.MetricCone.dist_box_eq_of_compatible (E.restrictedGather a (E.complementModulus E.υ) W) (E.restrictedGather s E.top D) (E.restrictedGather a (E.complementModulus E.υ) W)
      (E.restrictedGather s E.top D')
    rw [dist_self, zero_add] at this
    exact this.trans s1
  have d2 : dist (E.restrictedGather a (E.complementModulus E.υ) W ⊞₂ E.restrictedGather s E.top D') (E.S.reduce2 (x ⊞₂ v)) ≤ ε := by
    rw [dist_comm]; exact s2
  have d3 : dist (E.S.reduce2 (x ⊞₂ v)) Y ≤ ε := by
    rw [dist_comm]; exact hChain.trans hErrorTSqLeInvZPow
  have hDistLe : dist combinedRows Y ≤ 3 * ε := by
    have t1 := dist_triangle combinedRows (E.restrictedGather a (E.complementModulus E.υ) W ⊞₂ E.restrictedGather s E.top D') (E.S.reduce2 (x ⊞₂ v))
    have t2 := dist_triangle combinedRows (E.S.reduce2 (x ⊞₂ v)) Y
    linarith
  have g1 : norm2 u ^ 2 + pairing2 u v ≤ pairing2 Y U := norm_sq_add_gram_le_gram_reduce_box E.S u v
  have g2 := ZetaTheory.RealizationSystem.abs_gram_gather_sub_profile_gram_le E.ℛ hOneLeExponent hTwoLeExponent htA htA hTopAdmissible2 hA
  rw [AuxiliaryTheory.MetricCone.inner_self] at g2
  have hImportedBound := ZetaTheory.RealizationSystem.gram_gather_gather_lower_bound E.ℛ hOneLeExponent htA htS hTopAdmissible2 hTopAdmissible2 hA hD'
  have hGramLower : totalCrossEnergy m a a - 3 * ε ≤ pairing2 Y U := by
    have := (abs_le.mp g2).1
    linarith
  have hTi : (E.sc.T)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (le_trans (by norm_num) E.sc.hundred_le_T)
  have hZCubeLe : E.Z ^ 3 + 1 ≤ (E.Z ^ 2) ^ 2 := by nlinarith
  have hNormULe : norm2 U ≤ E.Z ^ 2 := by
    have n1 := hN E (hE.mono (by omega)) m E.top a A aWitness hA
    have hHouseNonneg := hG E (hE.mono (by omega)) m a haHyp hmLeZ
    have h0 : 0 ≤ norm2 U := dist_nonneg
    exact (pow_le_pow_iff_left₀ h0 (by positivity) two_ne_zero).mp (by linarith)
  have hNormRowsLe : norm2 (E.restrictedGather s E.top D') ≤ E.Z ^ 2 := by
    have n1 := hN E (hE.mono (by omega)) m E.top s D' sWitness hD'
    have hHouseNonneg := hG E (hE.mono (by omega)) m s hsHyp hmLeZ
    have h0 : 0 ≤ norm2 (E.restrictedGather s E.top D') := dist_nonneg
    exact (pow_le_pow_iff_left₀ h0 (by positivity) two_ne_zero).mp (by linarith)
  have hNormEvalOrZeroULe : norm2 u ≤ E.Z ^ 2 := by rw [← ZetaTheory.ImportedHeightTransferSite.ReductionIndependence.norm_from_zero_restrict E.S u]; exact hNormULe
  have hNormEvalOrZeroVLe : norm2 v ≤ E.Z ^ 2 := by rw [← ZetaTheory.ImportedHeightTransferSite.ReductionIndependence.norm_from_zero_restrict E.S v]; exact hNormRowsLe
  have hNormYLe : norm2 Y ≤ 2 * E.Z ^ 2 := by
    rw [hY, ZetaTheory.ImportedHeightTransferSite.ReductionIndependence.norm_from_zero_restrict E.S]
    have := AuxiliaryTheory.MetricCone.dist_box_eq_of_compatible u v 0 0
    rw [AuxiliaryTheory.MetricCone.zero_box] at this
    unfold norm2 at hNormEvalOrZeroULe hNormEvalOrZeroVLe ⊢
    linarith
  have hNormLeAddDist : norm2 combinedRows ≤ norm2 Y + dist combinedRows Y := by
    unfold norm2
    have := dist_triangle combinedRows Y 0
    linarith
  have Lp := abs_gram_sub_le_dist_mul_norms combinedRows Y U
  have hNormSumLe : norm2 combinedRows + norm2 Y + norm2 U ≤ 5 * E.Z ^ 2 + 3 * ε := by linarith
  have hNormSumNonneg : 0 ≤ norm2 combinedRows + norm2 Y + norm2 U :=
    add_nonneg (add_nonneg dist_nonneg dist_nonneg) dist_nonneg
  have hDistMulNormSum : dist combinedRows Y * (norm2 combinedRows + norm2 Y + norm2 U) ≤ 3 * ε * (5 * E.Z ^ 2 + 3 * ε) :=
    mul_le_mul hDistLe hNormSumLe hNormSumNonneg (by positivity)
  have hL := (abs_le.mp Lp).1
  have hz : 3 + 15 * E.Z ^ 2 + 9 ≤ E.Z ^ 3 := by nlinarith
  have hZCubeLarge : 3 + 15 * E.Z ^ 2 + 9 * ε ≤ E.Z ^ 3 := by linarith
  have key : 3 * ε + 3 * ε * (5 * E.Z ^ 2 + 3 * ε) ≤ ε * E.Z ^ 3 :=
    calc 3 * ε + 3 * ε * (5 * E.Z ^ 2 + 3 * ε) = ε * (3 + 15 * E.Z ^ 2 + 9 * ε) := by ring
      _ ≤ ε * E.Z ^ 3 := mul_le_mul_of_nonneg_left hZCubeLarge hε0
  rw [hInvZPowEqEpsilonMulCube]
  linarith

end ZetaTheory.ZeroDensityData2.AdditiveCouplingBounds

end
