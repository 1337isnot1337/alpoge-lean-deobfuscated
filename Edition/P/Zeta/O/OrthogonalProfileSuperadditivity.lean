/- Reading edition
Combines section mass defect estimates and elementary algebraic inequalities to prove
approximate superadditivity of the pairing for orthogonal profiles with small Gram inner
product.
-/

module

public import P.Zeta.L.LocalSequenceCoverStructure
public import P.Zeta.N.NormBoundsForGatheredProfiles
public import P.Zeta.R.ReductionAndSectionDefectBounds
public import P.Zeta.H.HeightTransferSiteEquivariance
public import P.Zeta.G.GatheredProfileGeometry
public import P.ZeroEstimates.R.ReductionOfFiltrationOperations
public import P.ZeroEstimates.C.CenteredBusemannDefectBounds
public import P.Auxiliary.B.BoundedStepProfilesAndIntegrals
public import P.Auxiliary.C.ConeMetricInnerProductLemmas
public import P.Auxiliary.M.MetricConeGramBasics

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.SliceDecomposition
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem section_mass_defect_scaled_le (E : ZeroDensityData2 L) {y z : E.w.W.M.F} (hy : y.mean2 = 0) (hz : z.mean2 = 0) (t : ℝ≥0) :
    ZeroEstimates.sectionMassDefect E.S.stageFactor ((2 * t) • y) ((2 * t) • z) ≤
      (2 * (t : ℝ)) ^ 2 * (pairing2 (E.S.reduce2 y) (E.S.reduce2 z) - pairing2 y z) + 2 * (2 * (t : ℝ)) * norm2 y := by
  have hb := ZetaTheory.ImportedHeightTransferSite.b_nu_smul_le_gram_centered E.S ((2 * t) • y) z (2 * t)
  have hTransformEq6 : (E.S.reduce2 ((2 * t) • y)).center2 = (2 * t) • E.S.reduce2 y := by
    show (E.S.res.restrictValue ((2 * t) • y)).center2 = (2 * t) • E.S.res.restrictValue y
    rw [ZeroEstimates.Field.ReductionData6.reduce_smul, Filtration2.truncation_smul, ← ZeroEstimates.Field.ReductionData6.reduce_centered, ZeroEstimates.centered_of_first_moment_zero hy]
  have hCenteredReductionEq : (E.S.reduce2 z).center2 = E.S.reduce2 z := by
    show (E.S.res.restrictValue z).center2 = E.S.res.restrictValue z
    rw [← ZeroEstimates.Field.ReductionData6.reduce_centered, ZeroEstimates.centered_of_first_moment_zero hz]
  have hyc : norm2 ((2 * t) • y).center2 = ((2 * t : ℝ≥0) : ℝ) * norm2 y := by
    rw [Filtration2.truncation_smul, ZeroEstimates.centered_of_first_moment_zero hy, normOf_smul]
  rw [hTransformEq6, hCenteredReductionEq, inner_smul_left2, hyc] at hb
  have e : ZeroEstimates.sectionMassDefect E.S.stageFactor ((2 * t) • y) ((2 * t) • z) =
      E.S.b ((2 * t) • y) (E.S.nu2 ((2 * t) • z)) - ((2 * t : ℝ≥0) : ℝ) * ((2 * t : ℝ≥0) : ℝ) * pairing2 y z := by
    unfold ZeroEstimates.sectionMassDefect
    rw [inner_smul_smul]
    try rfl
  rw [e]
  push_cast at hb ⊢
  nlinarith [hb]

theorem quad_term_le_div_hundred {Z P Q d : ℝ} (hDataZ : 100 ≤ Z) (hP1 : 1 ≤ P) (hQPos10 : 0 < Q) (hPowDvdPow : 0 ≤ d)
    (hd : d ≤ Q * P * Z * Z ^ 2) : d ^ 2 / (2 * (Q * P * (P * Z ^ 7))) ≤ Q / 100 := by
  have hZPos : 0 < Z := by linarith
  have hP0 : 0 < P := by linarith
  have hScalarCondition : 0 < Q * P * (P * Z ^ 7) := mul_pos (mul_pos hQPos10 hP0) (mul_pos hP0 (pow_pos hZPos 7))
  rw [div_le_iff₀ (by linarith)]
  have hdSqLe : d ^ 2 ≤ (Q * P * Z * Z ^ 2) ^ 2 := pow_le_pow_left₀ hPowDvdPow hd 2
  have hh : 0 ≤ Q ^ 2 * P ^ 2 * Z ^ 6 * (Z / 50 - 1) := mul_nonneg (by positivity) (by linarith)
  linarith [hdSqLe, hh]

theorem defect_sum_le_poly_bound {Z P Q ε ny nz Δ : ℝ} (hDataZ : 100 ≤ Z) (hP1 : 1 ≤ P) (hQPos10 : 0 < Q)
    (hε : ε ≤ 2 / (P ^ 4 * Z ^ 24)) (hny : ny ≤ Z) (hnz : nz ≤ Z)
    (hΔ : Δ ≤ (2 * (Q * P * (P * Z ^ 7))) ^ 2 * ε + 2 * (2 * (Q * P * (P * Z ^ 7))) * ny +
      ((2 * (Q * P * (P * Z ^ 7))) ^ 2 * ε + 2 * (2 * (Q * P * (P * Z ^ 7))) * nz)) :
    Δ ≤ 16 * (Q ^ 2 / Z ^ 10) + 8 * (Q * P ^ 2 * Z ^ 8) := by
  have hZPos : 0 < Z := by linarith
  have hP0 : 0 < P := by linarith
  have hZ' : Z ≠ 0 := hZPos.ne'
  have hP' : P ≠ 0 := hP0.ne'
  have hScalarCondition : 0 < Q * P * (P * Z ^ 7) := mul_pos (mul_pos hQPos10 hP0) (mul_pos hP0 (pow_pos hZPos 7))
  have h1 : (2 * (Q * P * (P * Z ^ 7))) ^ 2 * ε ≤ (2 * (Q * P * (P * Z ^ 7))) ^ 2 * (2 / (P ^ 4 * Z ^ 24)) :=
    mul_le_mul_of_nonneg_left hε (by positivity)
  have h2 : 2 * (2 * (Q * P * (P * Z ^ 7))) * ny ≤ 2 * (2 * (Q * P * (P * Z ^ 7))) * Z :=
    mul_le_mul_of_nonneg_left hny (by linarith)
  have h3 : 2 * (2 * (Q * P * (P * Z ^ 7))) * nz ≤ 2 * (2 * (Q * P * (P * Z ^ 7))) * Z :=
    mul_le_mul_of_nonneg_left hnz (by linarith)
  have e1 : (2 * (Q * P * (P * Z ^ 7))) ^ 2 * (2 / (P ^ 4 * Z ^ 24)) = 8 * (Q ^ 2 / Z ^ 10) := by
    field_simp; ring
  have e2 : 2 * (2 * (Q * P * (P * Z ^ 7))) * Z = 4 * (Q * P ^ 2 * Z ^ 8) := by ring
  rw [e1] at h1
  rw [e2] at h2 h3
  linarith [h1, h2, h3, hΔ]

theorem defect_div_scale_le_div_fifty {Z P Q Δ : ℝ} (hDataZ : 100 ≤ Z) (hP1 : 1 ≤ P) (hQ : P ^ 3 * Z ^ 30 ≤ Q)
    (hΔ : Δ ≤ 16 * (Q ^ 2 / Z ^ 10) + 8 * (Q * P ^ 2 * Z ^ 8)) : Δ / (4 * (Q * P * (P * Z ^ 7))) ≤ Q / 50 := by
  have hZPos : 0 < Z := by linarith
  have hP0 : 0 < P := by linarith
  have hQPos10 : 0 < Q := lt_of_lt_of_le (mul_pos (pow_pos hP0 3) (pow_pos hZPos 30)) hQ
  have hScalarCondition : 0 < Q * P * (P * Z ^ 7) := mul_pos (mul_pos hQPos10 hP0) (mul_pos hP0 (pow_pos hZPos 7))
  have hSixteenHundredLeZPowTen : 1600 ≤ Z ^ 10 := by
    have := pow_le_pow_left₀ (by norm_num) hDataZ 10; norm_num at this; linarith
  have hTwoHundredLeZPow : 200 ≤ Z ^ 29 := by
    have := pow_le_pow_left₀ (by norm_num) hDataZ 29; norm_num at this; linarith
  have hPCubeLower : 1 ≤ P ^ 3 := one_le_pow₀ hP1
  have hOneLePSqMulZPow : 1 ≤ P ^ 2 * Z ^ 7 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hP1) (one_le_pow₀ (by linarith))
  have hTwoHundredZLeQ : 200 * Z ≤ Q := by
    have ha : 1 * Z ^ 30 ≤ P ^ 3 * Z ^ 30 := mul_le_mul_of_nonneg_right hPCubeLower (pow_nonneg hZPos.le 30)
    have hb : Z * 200 ≤ Z * Z ^ 29 := mul_le_mul_of_nonneg_left hTwoHundredLeZPow hZPos.le
    have e : Z * Z ^ 29 = Z ^ 30 := by ring
    linarith
  rw [div_le_iff₀ (by linarith)]
  have hScaledQSqDivLe : 16 * (Q ^ 2 / Z ^ 10) ≤ Q ^ 2 / 100 := by
    have := div_le_div_of_nonneg_left (sq_nonneg Q) (by norm_num : (0 : ℝ) < 1600) hSixteenHundredLeZPowTen
    linarith
  have hA : Q ^ 2 / 100 ≤ 2 / 50 * (Q ^ 2 * P ^ 2 * Z ^ 7) := by
    have h := mul_le_mul_of_nonneg_left hOneLePSqMulZPow (sq_nonneg Q)
    have := sq_nonneg Q
    have e : Q ^ 2 * (P ^ 2 * Z ^ 7) = Q ^ 2 * P ^ 2 * Z ^ 7 := by ring
    linarith
  have hB : 8 * (Q * P ^ 2 * Z ^ 8) ≤ 2 / 50 * (Q ^ 2 * P ^ 2 * Z ^ 7) := by
    have h0 : 0 ≤ Q * P ^ 2 * Z ^ 7 := by positivity
    have h := mul_nonneg h0 (sub_nonneg.2 hTwoHundredZLeQ)
    have e : Q * P ^ 2 * Z ^ 7 * (Q - 200 * Z) = Q ^ 2 * P ^ 2 * Z ^ 7 - 200 * (Q * P ^ 2 * Z ^ 8) := by ring
    linarith
  have hProductRearrange : Q / 50 * (4 * (Q * P * (P * Z ^ 7))) = 4 / 50 * (Q ^ 2 * P ^ 2 * Z ^ 7) := by ring
  rw [hProductRearrange]
  linarith

theorem norm_mul_sqrt_defect_le_div_25 {Z P Q Δ scaleFactor13 : ℝ} (hDataZ : 100 ≤ Z) (hP1 : 1 ≤ P) (hQ : P ^ 3 * Z ^ 30 ≤ Q)
    (hΔ : Δ ≤ 16 * (Q ^ 2 / Z ^ 10) + 8 * (Q * P ^ 2 * Z ^ 8)) (hns : scaleFactor13 ≤ 2 * Z) :
    scaleFactor13 * √(Δ / 2) ≤ Q / 25 := by
  have hZPos : 0 < Z := by linarith
  have hP0 : 0 < P := by linarith
  have hZ' : Z ≠ 0 := hZPos.ne'
  have hQPos10 : 0 < Q := lt_of_lt_of_le (mul_pos (pow_pos hP0 3) (pow_pos hZPos 30)) hQ
  have hFortyThousandLeZPowEight : 40000 ≤ Z ^ 8 := by
    have := pow_le_pow_left₀ (by norm_num) hDataZ 8; norm_num at this; linarith
  have hTwentyThousandLeZPowTwenty : 20000 ≤ Z ^ 20 := by
    have := pow_le_pow_left₀ (by norm_num) hDataZ 20; norm_num at this; linarith
  have hPCubeLower : P ^ 2 ≤ P ^ 3 := pow_le_pow_right₀ hP1 (by norm_num)
  have hScaledPSqZPowLeQ : 20000 * P ^ 2 * Z ^ 10 ≤ Q := by
    have ha : P ^ 2 * Z ^ 30 ≤ P ^ 3 * Z ^ 30 := mul_le_mul_of_nonneg_right hPCubeLower (pow_nonneg hZPos.le 30)
    have hb : P ^ 2 * Z ^ 10 * 20000 ≤ P ^ 2 * Z ^ 10 * Z ^ 20 :=
      mul_le_mul_of_nonneg_left hTwentyThousandLeZPowTwenty (by positivity)
    have e : P ^ 2 * Z ^ 10 * Z ^ 20 = P ^ 2 * Z ^ 30 := by ring
    linarith
  have hsq : √(Δ / 2) ≤ Q / (50 * Z) := by
    rw [Real.sqrt_le_iff]
    refine ⟨div_nonneg hQPos10.le (by linarith), ?_⟩
    have hEightQSqDivBound : 8 * (Q ^ 2 / Z ^ 10) ≤ Q ^ 2 / (5000 * Z ^ 2) := by
      have hz : 40000 * Z ^ 2 ≤ Z ^ 10 := by
        have := mul_le_mul_of_nonneg_left hFortyThousandLeZPowEight (sq_nonneg Z)
        have e : Z ^ 2 * Z ^ 8 = Z ^ 10 := by ring
        linarith
      have := div_le_div_of_nonneg_left (sq_nonneg Q) (by positivity : (0 : ℝ) < 40000 * Z ^ 2) hz
      have e : 8 * (Q ^ 2 / (40000 * Z ^ 2)) = Q ^ 2 / (5000 * Z ^ 2) := by ring
      linarith
    have h4 : 4 * (Q * P ^ 2 * Z ^ 8) ≤ Q ^ 2 / (5000 * Z ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      have hh : 0 ≤ Q * (Q - 20000 * P ^ 2 * Z ^ 10) := mul_nonneg hQPos10.le (by linarith)
      have e : Q * (Q - 20000 * P ^ 2 * Z ^ 10) = Q ^ 2 - 20000 * (Q * P ^ 2 * Z ^ 10) := by ring
      have e' : 4 * (Q * P ^ 2 * Z ^ 8) * (5000 * Z ^ 2) = 20000 * (Q * P ^ 2 * Z ^ 10) := by ring
      linarith
    have hQDivSqEq : (Q / (50 * Z)) ^ 2 = 2 * (Q ^ 2 / (5000 * Z ^ 2)) := by field_simp; ring
    rw [hQDivSqEq]
    linarith
  calc scaleFactor13 * √(Δ / 2) ≤ 2 * Z * (Q / (50 * Z)) :=
        mul_le_mul hns hsq (Real.sqrt_nonneg _) (by linarith)
    _ = Q / 25 := by field_simp; ring

theorem pairing_superadditive_of_small_gram : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ (m q : ℕ) [NeZero q] (a b : GaloisWeightFamily L) (X : SampleDomain → ResidueVector E.w.D q) (n : E.S.X), E.SizeParams m a q → E.SizeParams m b q →
      Uniform2 X → totalCrossEnergy m a b = 0 → pairing2 (E.restrictedGather a q X) (E.restrictedGather b q X) ≤ (E.Z ^ k')⁻¹ → E.S.volume3 n = 0 →
      dist n ImportedChain.o ≤ E.A * E.Z ^ 2 →
      E.S.b (E.ℛ.evalOrZero a q X) n + E.S.b (E.ℛ.evalOrZero b q X) n - E.g.β * (E.Z ^ k)⁻¹ ≤
        E.S.b (E.ℛ.evalOrZero a q X ⊞₂ E.ℛ.evalOrZero b q X) n := by
  intro k
  obtain ⟨c₀, hc₀⟩ := norm_gather_sq_le (L := L)
  refine ⟨4 * k + 24, max c₀ (4 * k + 30), fun E hE m q _ a b X n ha hb hX hn hTransformEq6 hvol hdist => ?_⟩
  have hEBase : E.withinBounds c₀ := hE.mono (le_max_left _ _)
  have hcR : 4 * k + 30 ≤ E.depth6 := (le_max_right _ _).trans hE.1
  have hDataZ := E.hundred_le
  have hZPos : 0 < E.Z := by linarith
  have hOneLeZ : 1 ≤ E.Z := by linarith
  have hZT : E.Z ^ (4 * k + 30) ≤ E.sc.T :=
    (pow_le_pow_right₀ hOneLeZ (le_max_right c₀ (4 * k + 30))).trans hE.2.1
  have hOneLeT : 1 ≤ E.sc.T := (one_le_pow₀ hOneLeZ).trans hZT
  have hTPos : 0 < E.sc.T := by linarith
  have hTPowLeBeta : E.sc.T ^ E.depth6 ≤ E.g.β := E.width_params_exist.1.2.2.2.1
  have he : E.sc.e ≤ (E.sc.T ^ E.depth6)⁻¹ := E.width_params_exist.1.1.1
  have hβ : E.Z ^ (4 * k + 30) ≤ E.g.β := hZT.trans ((le_self_pow₀ hOneLeT (by omega)).trans hTPowLeBeta)
  have hBetaPos : 0 < E.g.β := lt_of_lt_of_le (pow_pos hZPos _) hβ
  have hmem : ∀ {a' : GaloisWeightFamily L}, E.SizeParams m a' q → (E.ℛ.evalOrZero a' q X, E.ℛ.evalOrZero a' q X) ∈ gatheredPairSet E.ℛ E.g :=
    fun hF => ⟨m, q, inferInstance, _, _, X, hF.1, hF.2.1, hF.2.2.2.1, hF.2.2.2.1, hF.2.2.2.2, hX, rfl⟩
  have hFirstMomentAZero : (E.ℛ.evalOrZero a q X).mean2 = 0 := (E.indep.size _ _ (hmem ha)).1.1
  have hFirstMomentBZero : (E.ℛ.evalOrZero b q X).mean2 = 0 := (E.indep.size _ _ (hmem hb)).1.1
  have sq_le : ∀ {x y : ℝ}, 0 ≤ x → 0 ≤ y → x ^ 2 ≤ y ^ 2 → x ≤ y := fun hx hy h => by
    have := Real.sqrt_le_sqrt h
    rwa [Real.sqrt_sq hx, Real.sqrt_sq hy] at this
  have hGatherNormLeZ : ∀ {a' : GaloisWeightFamily L}, E.SizeParams m a' q → norm2 (E.ℛ.evalOrZero a' q X) ≤ E.Z := fun hF =>
    sq_le (normOf_nonneg _) hZPos.le (hc₀ E hEBase m q _ X hF hX)
  have hShiftChainA : ShiftChainCondition E.w E.sc E.depth6 E.B m a := ⟨ha.1, ha.2.1, E.g, E.width_params_exist, E.hAdmit, ha.2.2.2.1⟩
  have hShiftChainB : ShiftChainCondition E.w E.sc E.depth6 E.B m b := ⟨hb.1, hb.2.1, E.g, E.width_params_exist, E.hAdmit, hb.2.2.2.1⟩
  have hip := RealizationSystem.abs_gram_gather_sub_profile_gram_le E.ℛ (by omega) (by omega) hShiftChainA hShiftChainB ha.2.2.2.2 hX
  rw [hn, sub_zero] at hip
  have hErrorTSqLeInvZPow : E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ (4 * k + 24))⁻¹ := by
    have hT' : E.sc.T ≠ 0 := hTPos.ne'
    calc E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ E.depth6)⁻¹ * E.sc.T ^ 2 :=
          mul_le_mul_of_nonneg_right he (pow_nonneg hTPos.le 2)
      _ ≤ (E.sc.T ^ 3)⁻¹ * E.sc.T ^ 2 :=
          mul_le_mul_of_nonneg_right (inv_anti₀ (pow_pos hTPos 3) (pow_le_pow_right₀ hOneLeT (by omega)))
            (pow_nonneg hTPos.le 2)
      _ = E.sc.T⁻¹ := by field_simp; try ring
      _ ≤ (E.Z ^ (4 * k + 30))⁻¹ := inv_anti₀ (pow_pos hZPos _) hZT
      _ ≤ (E.Z ^ (4 * k + 24))⁻¹ := inv_anti₀ (pow_pos hZPos _) (pow_le_pow_right₀ hOneLeZ (by omega))
  have hInvZPowLeOne : (E.Z ^ (4 * k + 24))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hOneLeZ)
  have hAbsGramLe : |pairing2 (E.ℛ.evalOrZero a q X) (E.ℛ.evalOrZero b q X)| ≤ (E.Z ^ (4 * k + 24))⁻¹ := hip.trans hErrorTSqLeInvZPow
  have hny := hGatherNormLeZ ha
  have hnz := hGatherNormLeZ hb
  have hns : norm2 (E.ℛ.evalOrZero a q X ⊞₂ E.ℛ.evalOrZero b q X) ≤ 2 * E.Z := by
    have h1 := normOf_box_sq (E.ℛ.evalOrZero a q X) (E.ℛ.evalOrZero b q X)
    have h0 := normOf_nonneg (E.ℛ.evalOrZero a q X ⊞₂ E.ℛ.evalOrZero b q X)
    have h2 := pow_le_pow_left₀ (normOf_nonneg _) hny 2
    have h3 := pow_le_pow_left₀ (normOf_nonneg _) hnz 2
    have h4 := (le_abs_self _).trans (hAbsGramLe.trans hInvZPowLeOne)
    exact sq_le h0 (by linarith) (by nlinarith)
  obtain ⟨P, hP⟩ : ∃ P, P = E.Z ^ k := ⟨_, rfl⟩
  have hP1 : 1 ≤ P := by rw [hP]; exact one_le_pow₀ hOneLeZ
  have hP0 : 0 < P := by linarith
  obtain ⟨Q, hQDef⟩ : ∃ Q, Q = E.g.β * P⁻¹ := ⟨_, rfl⟩
  have hBetaEqQP : E.g.β = Q * P := by rw [hQDef, mul_assoc, inv_mul_cancel₀ hP0.ne', mul_one]
  have hPCubeZPowLeQ : P ^ 3 * E.Z ^ 30 ≤ Q := by
    have hZPowFactor : E.Z ^ (4 * k + 30) = P ^ 3 * E.Z ^ 30 * P := by
      rw [pow_add, mul_comm 4 k, pow_mul, ← hP]; ring
    rw [hZPowFactor, hBetaEqQP] at hβ
    exact le_of_mul_le_mul_right hβ hP0
  have hBetaZPowFactor : E.g.β * E.Z ^ (k + 7) = Q * P * (P * E.Z ^ 7) := by rw [hBetaEqQP, pow_add, ← hP]
  have hZPowEqPFourZPow : E.Z ^ (4 * k + 24) = P ^ 4 * E.Z ^ 24 := by rw [pow_add, mul_comm 4 k, pow_mul, ← hP]
  set t : ℝ≥0 := (E.g.β * E.Z ^ (k + 7)).toNNReal with ht
  have hTCastEq : (t : ℝ) = Q * P * (P * E.Z ^ 7) := by
    rw [ht, Real.coe_toNNReal _ (mul_nonneg hBetaPos.le (pow_nonneg hZPos.le _)), hBetaZPowFactor]
  have hScalarCondition : 0 < t := by
    rw [← NNReal.coe_pos, hTCastEq]
    exact mul_pos (mul_pos (lt_of_lt_of_le (mul_pos (pow_pos hP0 3) (pow_pos hZPos 30)) hPCubeZPowLeQ) hP0)
      (mul_pos hP0 (pow_pos hZPos 7))
  have hMomentTransfer := ZetaTheory.ImportedHeightTransferSite.b_box_add_lower_bound_of_section_defect E.S.stageFactor hFirstMomentAZero hFirstMomentBZero n hvol hScalarCondition
  have hD1 := section_mass_defect_scaled_le E hFirstMomentAZero hFirstMomentBZero t
  have hInnerEstimate := section_mass_defect_scaled_le E hFirstMomentBZero hFirstMomentAZero t
  rw [inner_comm (E.S.reduce2 (E.ℛ.evalOrZero b q X)), inner_comm (E.ℛ.evalOrZero b q X)] at hInnerEstimate
  try push_cast at hMomentTransfer
  rw [hTCastEq] at hMomentTransfer hD1 hInnerEstimate
  have hMappedGramLe : pairing2 (E.S.reduce2 (E.ℛ.evalOrZero a q X)) (E.S.reduce2 (E.ℛ.evalOrZero b q X)) ≤ (E.Z ^ (4 * k + 24))⁻¹ := hTransformEq6
  have hε : pairing2 (E.S.reduce2 (E.ℛ.evalOrZero a q X)) (E.S.reduce2 (E.ℛ.evalOrZero b q X)) - pairing2 (E.ℛ.evalOrZero a q X) (E.ℛ.evalOrZero b q X) ≤
      2 / (P ^ 4 * E.Z ^ 24) := by
    rw [← hZPowEqPFourZPow, div_eq_mul_inv]
    linarith [neg_abs_le (pairing2 (E.ℛ.evalOrZero a q X) (E.ℛ.evalOrZero b q X))]
  have hd : dist n ImportedChain.o ≤ Q * P * E.Z * E.Z ^ 2 := by
    have hA : (E.A : ℝ) = E.g.β * E.Z := Real.coe_toNNReal _ (mul_nonneg hBetaPos.le hZPos.le)
    rw [hA, hBetaEqQP] at hdist
    exact hdist
  have hSmulAMomentZero : ((2 * t) • E.ℛ.evalOrZero a q X).mean2 = 0 := by rw [Filtration2.degree_smul, hFirstMomentAZero, mul_zero]
  have hSmulBMomentZero : ((2 * t) • E.ℛ.evalOrZero b q X).mean2 = 0 := by rw [Filtration2.degree_smul, hFirstMomentBZero, mul_zero]
  have hDefectSumNonneg := add_nonneg (ZeroEstimates.section_mass_defect_nonneg E.S.stageFactor hSmulAMomentZero hSmulBMomentZero) (ZeroEstimates.section_mass_defect_nonneg E.S.stageFactor hSmulBMomentZero hSmulAMomentZero)
  have hQPos10 : 0 < Q := lt_of_lt_of_le (mul_pos (pow_pos hP0 3) (pow_pos hZPos 30)) hPCubeZPowLeQ
  have hCombinedBound := defect_sum_le_poly_bound hDataZ hP1 hQPos10 hε hny hnz (add_le_add hD1 hInnerEstimate)
  have hDistBound := quad_term_le_div_hundred hDataZ hP1 hQPos10 dist_nonneg hd
  have hPCubeEstimate := defect_div_scale_le_div_fifty hDataZ hP1 hPCubeZPowLeQ hCombinedBound
  have hNormSumEstimate := norm_mul_sqrt_defect_le_div_25 hDataZ hP1 hPCubeZPowLeQ hCombinedBound hns
  rw [← hP, ← hQDef]
  have hBSumSubBound : E.S.b (E.ℛ.evalOrZero a q X) n + E.S.b (E.ℛ.evalOrZero b q X) n -
      dist n ImportedChain.o ^ 2 / (2 * (Q * P * (P * E.Z ^ 7))) -
      (ZeroEstimates.sectionMassDefect E.S.stageFactor ((2 * t) • E.ℛ.evalOrZero a q X) ((2 * t) • E.ℛ.evalOrZero b q X) +
        ZeroEstimates.sectionMassDefect E.S.stageFactor ((2 * t) • E.ℛ.evalOrZero b q X) ((2 * t) • E.ℛ.evalOrZero a q X)) / (4 * (Q * P * (P * E.Z ^ 7))) -
      norm2 (E.ℛ.evalOrZero a q X ⊞₂ E.ℛ.evalOrZero b q X) *
        √((ZeroEstimates.sectionMassDefect E.S.stageFactor ((2 * t) • E.ℛ.evalOrZero a q X) ((2 * t) • E.ℛ.evalOrZero b q X) +
          ZeroEstimates.sectionMassDefect E.S.stageFactor ((2 * t) • E.ℛ.evalOrZero b q X) ((2 * t) • E.ℛ.evalOrZero a q X)) / 2) ≤
      E.S.b (E.ℛ.evalOrZero a q X ⊞₂ E.ℛ.evalOrZero b q X) n := hMomentTransfer
  linarith [hDistBound, hPCubeEstimate, hNormSumEstimate, hBSumSubBound]

end ZetaTheory.ZeroDensityData2.SliceDecomposition

end
