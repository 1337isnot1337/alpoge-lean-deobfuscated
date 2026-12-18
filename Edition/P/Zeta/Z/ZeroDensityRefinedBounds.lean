/- Reading edition
For refined setups over zero-density data, bounds a band-width error by 8x^(−27) for large
x, and states a further estimate for nondegenerate inputs above a threshold.
Warning: `Support2` is the whole zero density data input, not a support set.
-/

module
public import P.Zeta.R.RefinedSetupPiecesAndOutputs
public import P.Zeta.N.NormalizedModelIdentities
public import P.Zeta.F.FlattenedBandProfiles
public import P.Zeta.F.FlattenedStepFunctionBounds
public import P.Zeta.S.SliceRestrictionAndDigitInvariance
public import P.Zeta.G.GatheredProfileGeometry
public import P.Zeta.F.FlatBoxSumMetricIdentities

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ZetaTheory.RefinedSetupBounds

open ZeroEstimates ZeroEstimates.Field AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem band_width_error_le : ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ x₀ : ℝ, ∀ (windowProfileFamily2 bound5 upperExponent c : ℕ) (B : ℝ)
    (Support2 : ZeroDensityData L β₀ A a c B) (R : RefinedSetup Support2 K₀ Q cH windowProfileFamily2 bound5 upperExponent), x₀ ≤ Support2.x →
    ∀ p : R.supp,
      (R.L' p).index7 * (R.L' p).g.η + (⌈Support2.x ^ (a + 3)⌉₊ : ℝ) * ((R.L' p).bandWidth + 2 * (R.L' p).g.η) ≤
        8 * Support2.x ^ (-27 : ℝ) := by
  intro β₀ A a K₀ Q cH
  have hlo : (fun x : ℝ => (3 * |(a + 12) * (cH : ℝ) + 10 * (a + 8)| +
      |40 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * ((a + 12) * cH + 11 * (a + 31))|) * Real.log x + 3)
      =o[Filter.atTop] id :=
    (Real.isLittleO_log_id_atTop.const_mul_left _).add (Asymptotics.isLittleO_const_id_atTop _)
  have hEventuallyLarge : ∀ᶠ x : ℝ in Filter.atTop, Real.exp 2 ≤ x ∧
      (3 * |(a + 12) * (cH : ℝ) + 10 * (a + 8)| +
        |40 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * ((a + 12) * cH + 11 * (a + 31))|) * Real.log x + 3 ≤ x := by
    filter_upwards [hlo.bound one_pos, Filter.eventually_ge_atTop (Real.exp 2)] with x hx hx2
    refine ⟨hx2, ?_⟩
    have hx0 : 0 ≤ x := (Real.exp_pos 2).le.trans hx2
    simp only [Real.norm_eq_abs, id, one_mul, abs_of_nonneg hx0] at hx
    exact (le_abs_self _).trans hx
  obtain ⟨x₀, hx₀⟩ := Filter.eventually_atTop.mp hEventuallyLarge
  refine ⟨x₀, ?_⟩
  intro windowProfileFamily2 bound5 upperExponent c B Support2 R hx
  obtain ⟨hxe, hxl⟩ := hx₀ _ hx
  have hx3 : 3 ≤ Support2.x := by linarith [Real.add_one_le_exp (2 : ℝ)]
  have hx1 : 1 ≤ Support2.x := by linarith
  have hxpos : 0 < Support2.x := by linarith
  have hTwoLeLogX : 2 ≤ Real.log Support2.x := by
    rw [← Real.log_exp 2]; exact Real.log_le_log (Real.exp_pos 2) hxe
  have ha := R.ha0_2
  have hOneLeCH2 : (1 : ℝ) ≤ cH := by exact_mod_cast R.hOneLeCH
  set qExponent : ℝ := (a + 12) * (cH : ℝ) + 10 * (a + 8) with hCBound3
  set zExponent : ℝ := 40 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * ((a + 12) * cH + 11 * (a + 31)) with hDz
  have hAbsZExpLogXNonneg : 0 ≤ |zExponent| * Real.log Support2.x := mul_nonneg (abs_nonneg _) (by linarith)
  have hAbsQExpLogXNonneg : 0 ≤ |qExponent| * Real.log Support2.x := mul_nonneg (abs_nonneg _) (by linarith)
  have hLogSumLeX : 3 * (|qExponent| * Real.log Support2.x) + |zExponent| * Real.log Support2.x + 3 ≤ Support2.x := by
    have e : (3 * |qExponent| + |zExponent|) * Real.log Support2.x = 3 * (|qExponent| * Real.log Support2.x) + |zExponent| * Real.log Support2.x := by ring
    linarith
  intro p
  have hNOneEqCeil : (R.L' p).N₁ = ⌈Support2.x ^ (2 * (a + 30))⌉₊ := R.hPlanNOneEq p.1 p.2
  have hMOneEqCeil : (R.L' p).m₁ = ⌈Real.log (p.1.1.P : ℕ) * Support2.x ^ (a + 30)⌉₊ := R.hPlanMOneEq p.1 p.2
  have hProductEqLogP : ((R.L' p).N₁ : ℝ) * (R.L' p).m₁ * (R.L' p).g.η = Real.log ((p.1.1.P : ℕ) : ℝ) :=
    (R.L' p).clippedFloor
  have hKEqNOneMul : (R.L' p).g.K = (R.L' p).N₁ * (R.L' p).index7 := (R.L' p).primeField
  have hExpKEtaLeZ : Real.exp ((R.L' p).g.K * (R.L' p).g.η) ≤ R.Z := (R.L' p).scaled_bound_le
  have hOffsetEq : (R.L' p).bandWidth = (((R.L' p).N₁ : ℝ) - 1) * (R.L' p).g.η := rfl
  have hTwoLeNOne : (2 : ℝ) ≤ (R.L' p).N₁ := by exact_mod_cast (R.L' p).hFiberCondition
  have hOneLeMOne : (1 : ℝ) ≤ (R.L' p).m₁ := by exact_mod_cast (R.L' p).hFiberBound2
  set n1 : ℝ := ((R.L' p).N₁ : ℝ) with hn1
  set m1 : ℝ := ((R.L' p).m₁ : ℝ) with hm1
  set kPrime : ℝ := ((R.L' p).index7 : ℝ) with hkp
  set η : ℝ := (R.L' p).g.η with hEtaDef
  set t : ℝ := Support2.x ^ (a + 30) with ht
  have hLogPPos : 0 < Real.log ((p.1.1.P : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast p.1.1.P.2.one_lt)
  have hEtaPos : 0 < η := by
    have h0 : 0 < n1 * m1 * η := hProductEqLogP ▸ hLogPPos
    exact pos_of_mul_pos_right h0 (by positivity)
  have hLogPMulTLe : Real.log ((p.1.1.P : ℕ) : ℝ) * t ≤ m1 := by rw [hm1, hMOneEqCeil]; exact Nat.le_ceil _
  have hNOneEtaTLeOne : n1 * η * t ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left hLogPMulTLe (by positivity : (0 : ℝ) ≤ n1 * η)
    have e1 : n1 * η * (Real.log ((p.1.1.P : ℕ) : ℝ) * t) = n1 * η * t * Real.log ((p.1.1.P : ℕ) : ℝ) := by ring
    have e2 : n1 * η * m1 = 1 * Real.log ((p.1.1.P : ℕ) : ℝ) := by rw [← hProductEqLogP]; ring
    rw [e1, e2] at h
    exact le_of_mul_le_mul_right h hLogPPos
  have hXPowSixtyLeNOne : Support2.x ^ (60 : ℕ) ≤ n1 := by
    have h1 : Support2.x ^ ((60 : ℕ) : ℝ) ≤ Support2.x ^ (2 * (a + 30)) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith)
    rw [Real.rpow_natCast] at h1
    rw [hn1, hNOneEqCeil]
    exact h1.trans (Nat.le_ceil _)
  have hKPrimeEtaNOneLeLogZ : kPrime * η * n1 ≤ Real.log R.Z := by
    have hK : ((R.L' p).g.K : ℝ) = n1 * kPrime := by rw [hKEqNOneMul]; push_cast; rfl
    have h := Real.log_le_log (Real.exp_pos _) hExpKEtaLeZ
    rw [Real.log_exp, hK] at h
    linarith
  have hZPos2 : 0 < R.Z := by linarith [R.hundred_le]
  have hLogZLeAbsExpLogX : Real.log R.Z ≤ |zExponent| * Real.log Support2.x := by
    have h := Real.log_le_log hZPos2 R.hZLe9
    rw [Real.log_rpow hxpos] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith))
  have hXPowTwentySevenPos : (0 : ℝ) < Support2.x ^ (27 : ℕ) := by positivity
  have hNOnePos : 0 < n1 := by linarith
  have hXMulPowLePowSixty : Support2.x * Support2.x ^ (27 : ℕ) ≤ Support2.x ^ (60 : ℕ) := by
    rw [← pow_succ']; exact pow_le_pow_right₀ hx1 (by norm_num)
  have hA : kPrime * η * Support2.x ^ (27 : ℕ) ≤ 1 := by
    have h1 : kPrime * η * n1 ≤ Support2.x := by linarith
    have h2 : kPrime * η * n1 * Support2.x ^ (27 : ℕ) ≤ 1 * n1 := by
      linarith [mul_le_mul_of_nonneg_right h1 hXPowTwentySevenPos.le]
    have h3 : kPrime * η * Support2.x ^ (27 : ℕ) * n1 ≤ 1 * n1 := by linarith [h2]
    exact le_of_mul_le_mul_right h3 hNOnePos
  have hu1 : 1 ≤ Support2.x ^ (a + 3) := Real.one_le_rpow hx1 (by linarith)
  have hCeilXPowLeTwice : (⌈Support2.x ^ (a + 3)⌉₊ : ℝ) ≤ 2 * Support2.x ^ (a + 3) := by
    have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ Support2.x ^ (a + 3))
    linarith
  have hut : Support2.x ^ (a + 3) * Support2.x ^ (27 : ℕ) = t := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_add hxpos]; congr 1; push_cast; ring
  have hlen : (R.L' p).bandWidth + 2 * η ≤ 2 * (n1 * η) := by
    rw [hOffsetEq]
    have e : (n1 - 1) * η = n1 * η - η := by ring
    have := le_mul_of_one_le_left hEtaPos.le (by linarith : (1 : ℝ) ≤ n1)
    linarith
  have hB : (⌈Support2.x ^ (a + 3)⌉₊ : ℝ) * ((R.L' p).bandWidth + 2 * η) * Support2.x ^ (27 : ℕ) ≤ 4 := by
    have hOffsetAddTwoEtaNonneg : 0 ≤ (R.L' p).bandWidth + 2 * η := by
      rw [hOffsetEq]
      have := mul_nonneg (by linarith : (0 : ℝ) ≤ n1 - 1) hEtaPos.le
      linarith
    calc (⌈Support2.x ^ (a + 3)⌉₊ : ℝ) * ((R.L' p).bandWidth + 2 * η) * Support2.x ^ (27 : ℕ)
        ≤ (2 * Support2.x ^ (a + 3)) * (2 * (n1 * η)) * Support2.x ^ (27 : ℕ) := by gcongr
      _ = 4 * (n1 * η * (Support2.x ^ (a + 3) * Support2.x ^ (27 : ℕ))) := by ring
      _ = 4 * (n1 * η * t) := by rw [hut]
      _ ≤ 4 := by linarith
  have hrhs : 8 * Support2.x ^ (-27 : ℝ) = 8 / Support2.x ^ (27 : ℕ) := by
    rw [Real.rpow_neg hxpos.le, ← Real.rpow_natCast]; push_cast; ring
  rw [hrhs, le_div_iff₀ hXPowTwentySevenPos]
  have e : (kPrime * η + (⌈Support2.x ^ (a + 3)⌉₊ : ℝ) * ((R.L' p).bandWidth + 2 * η)) * Support2.x ^ (27 : ℕ) =
      kPrime * η * Support2.x ^ (27 : ℕ) + (⌈Support2.x ^ (a + 3)⌉₊ : ℝ) * ((R.L' p).bandWidth + 2 * η) * Support2.x ^ (27 : ℕ) := by ring
  rw [e]
  linarith


set_option maxHeartbeats 800000 in
theorem refined_setup_estimate :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ bound5 : ℕ, c₀ ≤ bound5 → ∀ (windowProfileFamily2 upperExponent c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (Support2 : ZeroDensityData L β₀ A a c B) (R : RefinedSetup Support2 K₀ Q cH windowProfileFamily2 bound5 upperExponent), x₀ ≤ Support2.x →
    ∀ p : R.supp, ∀ (X : R.ComponentIndex2 → SampleDomain → ResidueVector Support2.w.D Support2.q) (blockPoints : Fin Support2.I → SampleDomain → ResidueVector Support2.w.D R.q'), R.inputsNondegenerate X blockPoints →
      haveI := Support2.qNeZero
      dist (R.gatheredBoxSum X)
          (coneSum Finset.univ fun k => R.ℛ.evalOrZero ((R.L' p).weightLevelSet ((R.L' p).flat Support2.a₀ (R.S k))) Support2.q (X k)) ^ 2 ≤
        (Support2.I : ℝ) * Support2.x ^ (-25 : ℝ) := by
  intro β₀ A a K₀ Q cH
  obtain ⟨cF, hF⟩ := RefinedSetup.normalized_model_identities (L := L) β₀ A a K₀ Q cH
  obtain ⟨boundB, hB⟩ := band_width_error_le (L := L) β₀ A a K₀ Q cH
  refine ⟨max cF 8, fun bound5 hc windowProfileFamily2 upperExponent c B => ?_⟩
  have hcF : cF ≤ bound5 := le_trans (le_max_left _ _) hc
  have hEightLeBound : 8 ≤ bound5 := le_trans (le_max_right _ _) hc
  obtain ⟨xThreshold, hxF⟩ := hF bound5 hcF windowProfileFamily2 upperExponent c B
  refine ⟨max (max xThreshold boundB) (100 * ((Fintype.card (L ≃ₐ[ℚ] L) : ℝ) + 1)), fun Support2 R hx p X blockPoints hU2 => ?_⟩
  have hThresholdFLeX : xThreshold ≤ Support2.x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hThresholdLeX2 : boundB ≤ Support2.x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hAutCardLowerX : 100 * ((Fintype.card (L ≃ₐ[ℚ] L) : ℝ) + 1) ≤ Support2.x := le_trans (le_max_right _ _) hx
  have hOneLeAutCard : (1 : ℝ) ≤ Fintype.card (L ≃ₐ[ℚ] L) := by
    have : 0 < Fintype.card (L ≃ₐ[ℚ] L) := Fintype.card_pos
    exact_mod_cast this
  have hHundredLeX : 100 ≤ Support2.x := by nlinarith
  have hx0 : 0 < Support2.x := by linarith
  have hx1 : 1 ≤ Support2.x := by linarith
  haveI := Support2.qNeZero
  obtain ⟨family, hFamilySpec, -, hAdmissible, hFamilyCondition, -, -, -, -, -, hCardFormula, -⟩ := hxF Support2 R hThresholdFLeX
  have hX1 := hB windowProfileFamily2 bound5 upperExponent c B Support2 R hThresholdLeX2 p
  set E : ZeroDensityData2 L := R.L' p with hE
  have hEBound : E.withinBounds bound5 := R.hPlanWithinBounds p.1 p.2
  set f : R.ComponentIndex2 → ZeroDensityData2.DepthProfile L := fun k => E.flat Support2.a₀ (R.S k) with hfDef
  have hFiberSum : ∀ (b : Fin Support2.I) τ u, ∑ i ∈ Finset.range (E.index7 + 1), ∑ k : {k : R.ComponentIndex2 // R.pieceBlock k = b},
      R.S k.1 (E.Frame2 ^ i * τ) (u + i * Real.log E.P) ≤ (Support2.exponentBound : ℝ) / 2 := by
    intro b τ u
    have := hFamilySpec p b τ u
    simpa only [FlattenedStepBounds.sum_filter_eq_sum_fiber R.pieceBlock b] using this
  have hHalfParamNonneg : (0 : ℝ) ≤ Support2.exponentBound / 2 := by positivity
  have hFUpper : ∀ k τ j, f k τ j ≤ Support2.exponentBound := fun k τ j => by
    have h1 : (f k τ j : ℝ) ≤ Support2.exponentBound / 2 :=
      FlattenedStepBounds.flat_le_of_shifted_sum_le (family p (R.pieceBlock k)) hHalfParamNonneg (hFiberSum (R.pieceBlock k)) ⟨k, rfl⟩ τ j
    have h2 : (f k τ j : ℝ) ≤ Support2.exponentBound := by linarith [show (0 : ℝ) ≤ Support2.exponentBound from Nat.cast_nonneg _]
    exact_mod_cast h2
  have ha := R.ha0_2
  have hOneLeZ : (1 : ℝ) ≤ R.Z := by linarith [R.hundred_le]
  have hOneLeQ : (1 : ℝ) ≤ R.q₀ := by exact_mod_cast R.hqZeroPrime.one_lt.le
  have hXPowLeZ : Support2.x ^ (4 * (a + 30)) ≤ R.Z := by
    have h2 : (1 : ℝ) ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) := one_le_pow₀ hOneLeQ
    have h3 : 0 ≤ Support2.x ^ (4 * (a + 30)) := Real.rpow_nonneg hx0.le _
    nlinarith [R.hZLower]
  have hXPowHundredTwentyLeZ : Support2.x ^ (120 : ℕ) ≤ R.Z := by
    refine le_trans ?_ hXPowLeZ
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith)
  have hnx : (Support2.sc.n : ℝ) ≤ 2 * Support2.x := by
    have hn := Support2.hSieve2.n_eq
    have hce := Nat.ceil_lt_add_one hx0.le
    rw [hn]
    linarith
  have hZPos : 0 < R.Z := by linarith
  have hcR : 8 ≤ R.depth6 := le_trans hEightLeBound hEBound.1
  have hU : Uniform2 (fun o (k : R.ComponentIndex2) => X k o) :=
    Locality.nondegenerate_fst_of_pair (E := fun o (k : R.ComponentIndex2) => X k o) (E' := fun o (b : Fin Support2.I) => blockPoints b o) hU2
  have hXNondegenerate : ∀ k, Uniform2 (X k) := fun k => (nondegenerate_family_iff.mp hU).1 k
  have hWeightLevelSpec : ∀ k, ShiftChainCondition Support2.w R.sc' R.depth6 R.B' Support2.exponentBound (E.weightLevelSet (f k)) := fun k =>
    ⟨(hAdmissible k).1, (hAdmissible k).2.1, E.g, E.width_params_exist, E.hAdmit, ZeroDensityData2.SliceDecomposition.hMapLevels E (fun τ j => hFUpper k τ j)⟩
  set sectorGather : R.ComponentIndex2 → Support2.w.W.M.F := fun k => R.ℛ.evalOrZero (indicatorProfile2 Support2.a₀ (R.S k)) Support2.q (X k) with hY2
  set levelGather : R.ComponentIndex2 → Support2.w.W.M.F := fun k => R.ℛ.evalOrZero (E.weightLevelSet (f k)) Support2.q (X k) with hyc
  have hGatherEqBoxSum : R.gatheredBoxSum X = coneSum Finset.univ sectorGather := rfl
  show dist (R.gatheredBoxSum X) (coneSum Finset.univ levelGather) ^ 2 ≤ (Support2.I : ℝ) * Support2.x ^ (-25 : ℝ)
  have hDistSqEqSum : dist (R.gatheredBoxSum X) (coneSum Finset.univ levelGather) ^ 2 = ∑ k, dist (sectorGather k) (levelGather k) ^ 2 := by
    rw [hGatherEqBoxSum]
    exact RealizationSystem.dist_sq_finset_box_sum_of_flat (w := Support2.w) hU sectorGather levelGather
      (fun k => R.ℛ.outputNode (X k) (hAdmissible k) hFamilyCondition (hXNondegenerate k)) (fun k => R.ℛ.outputNode (X k) (hWeightLevelSpec k) hFamilyCondition (hXNondegenerate k))
      (fun k => R.ℛ.fix (X k) (hAdmissible k) hFamilyCondition (hXNondegenerate k)) (fun k => R.ℛ.fix (X k) (hWeightLevelSpec k) hFamilyCondition (hXNondegenerate k))
  have hk : ∀ k, dist (sectorGather k) (levelGather k) ^ 2 ≤
      energyDistanceSq Support2.exponentBound (indicatorProfile2 Support2.a₀ (R.S k)) (E.weightLevelSet (f k)) + R.sc'.e * R.sc'.T ^ 2 :=
    fun k => R.ℛ.reduction_dist_sq_le_step_error_sum (by omega) (by omega) (hAdmissible k) (hWeightLevelSpec k) hFamilyCondition (hXNondegenerate k)
  have hFiberSumBound2 : ∀ b : Fin Support2.I, ∑ k : {k : R.ComponentIndex2 // R.pieceBlock k = b},
      energyDistanceSq Support2.exponentBound (indicatorProfile2 Support2.a₀ (R.S k.1)) (E.weightLevelSet (f k.1)) ≤
        Fintype.card (L ≃ₐ[ℚ] L) * Support2.sc.n * (8 * Support2.x ^ (-27 : ℝ)) := by
    intro b
    refine le_trans (ZeroDensityData2.sum_energy_distance_le (family p b) Support2.exponentBound) ?_
    exact mul_le_mul_of_nonneg_left hX1 (by positivity)
  have hTotalSumBound : ∑ k, energyDistanceSq Support2.exponentBound (indicatorProfile2 Support2.a₀ (R.S k)) (E.weightLevelSet (f k)) ≤
      Support2.I * (Fintype.card (L ≃ₐ[ℚ] L) * Support2.sc.n * (8 * Support2.x ^ (-27 : ℝ))) := by
    rw [← Fintype.sum_fiberwise R.pieceBlock (fun k => energyDistanceSq Support2.exponentBound (indicatorProfile2 Support2.a₀ (R.S k)) (E.weightLevelSet (f k)))]
    calc _ ≤ ∑ _b : Fin Support2.I, (Fintype.card (L ≃ₐ[ℚ] L) * Support2.sc.n * (8 * Support2.x ^ (-27 : ℝ)) : ℝ) :=
          Finset.sum_le_sum fun b _ => hFiberSumBound2 b
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hOneLeT : (1 : ℝ) ≤ R.sc'.T := le_trans (by norm_num) R.sc'.hundred_le_T
  have hTPos : 0 < R.sc'.T := by linarith
  have hETSqLeInvZSq : R.sc'.e * R.sc'.T ^ 2 ≤ (R.Z ^ 2)⁻¹ := by
    have he : R.sc'.e ≤ (R.sc'.T ^ R.depth6)⁻¹ := E.width_params_exist.1.1.1
    have hTEightLeTPow : R.sc'.T ^ 8 ≤ R.sc'.T ^ R.depth6 := pow_le_pow_right₀ hOneLeT hcR
    have hZT : R.Z ^ 8 ≤ R.sc'.T := le_trans (pow_le_pow_right₀ hOneLeZ hEightLeBound) hEBound.2.1
    calc R.sc'.e * R.sc'.T ^ 2 ≤ (R.sc'.T ^ 8)⁻¹ * R.sc'.T ^ 2 :=
          mul_le_mul_of_nonneg_right (he.trans (inv_anti₀ (pow_pos hTPos 8) hTEightLeTPow)) (sq_nonneg _)
      _ = (R.sc'.T ^ 6)⁻¹ := by
          rw [show R.sc'.T ^ 8 = R.sc'.T ^ 6 * R.sc'.T ^ 2 by ring, mul_inv, mul_assoc,
            inv_mul_cancel₀ (pow_ne_zero 2 hTPos.ne'), mul_one]
      _ ≤ (R.sc'.T)⁻¹ := inv_anti₀ hTPos (le_self_pow₀ hOneLeT (by norm_num))
      _ ≤ (R.Z ^ 8)⁻¹ := inv_anti₀ (pow_pos hZPos 8) hZT
      _ ≤ (R.Z ^ 2)⁻¹ := inv_anti₀ (pow_pos hZPos 2) (pow_le_pow_right₀ hOneLeZ (by norm_num))
  have hCardMulETSqLeInvZ : (Fintype.card R.ComponentIndex2 : ℝ) * (R.sc'.e * R.sc'.T ^ 2) ≤ R.Z⁻¹ := by
    calc (Fintype.card R.ComponentIndex2 : ℝ) * (R.sc'.e * R.sc'.T ^ 2) ≤ R.Z * (R.Z ^ 2)⁻¹ :=
          mul_le_mul hCardFormula hETSqLeInvZSq (mul_nonneg R.sc'.tPowInvPos.le (sq_nonneg _)) hZPos.le
      _ = R.Z⁻¹ := by rw [sq, mul_inv, ← mul_assoc, mul_inv_cancel₀ hZPos.ne', one_mul]
  have hs1 : ∑ k, dist (sectorGather k) (levelGather k) ^ 2 ≤ ∑ k, energyDistanceSq Support2.exponentBound (indicatorProfile2 Support2.a₀ (R.S k)) (E.weightLevelSet (f k)) +
      Fintype.card R.ComponentIndex2 * (R.sc'.e * R.sc'.T ^ 2) := by
    calc _ ≤ ∑ k, (energyDistanceSq Support2.exponentBound (indicatorProfile2 Support2.a₀ (R.S k)) (E.weightLevelSet (f k)) + R.sc'.e * R.sc'.T ^ 2) :=
          Finset.sum_le_sum fun k _ => hk k
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hXNegTwentySeven : Support2.x ^ (-27 : ℝ) = (Support2.x ^ 27)⁻¹ := by rw [Real.rpow_neg hx0.le]; norm_cast
  have hXNegTwentyFive : Support2.x ^ (-25 : ℝ) = (Support2.x ^ 25)⁻¹ := by rw [Real.rpow_neg hx0.le]; norm_cast
  set u : ℝ := (Support2.x ^ 25)⁻¹ with hu
  have hu0 : 0 < u := by positivity
  have hx2 : (0 : ℝ) < Support2.x ^ 2 := by positivity
  have hInvXPowEq : (Support2.x ^ 27)⁻¹ = u * (Support2.x ^ 2)⁻¹ := by
    rw [hu, show Support2.x ^ 27 = Support2.x ^ 25 * Support2.x ^ 2 by ring, mul_inv]
  have hdx : 100 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ≤ Support2.x := by linarith
  have hA : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * Support2.sc.n * 8 ≤ (16 / 100) * Support2.x ^ 2 := by
    have hAutCardNonneg : (0 : ℝ) ≤ Fintype.card (L ≃ₐ[ℚ] L) := by linarith
    have h1 := mul_le_mul_of_nonneg_left hnx hAutCardNonneg
    have h2 := mul_le_mul_of_nonneg_right hdx hx0.le
    nlinarith
  have hB1 : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * Support2.sc.n * (8 * Support2.x ^ (-27 : ℝ)) ≤ (16 / 100) * u := by
    rw [hXNegTwentySeven, hInvXPowEq]
    calc (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * Support2.sc.n * (8 * (u * (Support2.x ^ 2)⁻¹)) =
          ((Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * Support2.sc.n * 8) * (Support2.x ^ 2)⁻¹ * u := by ring
      _ ≤ ((16 / 100) * Support2.x ^ 2) * (Support2.x ^ 2)⁻¹ * u := by gcongr
      _ = (16 / 100) * u := by field_simp
  have hInvZLeUDivHundred : R.Z⁻¹ ≤ u / 100 := by
    have h1 : 100 * Support2.x ^ 25 ≤ R.Z := by
      have h2 : 100 * Support2.x ^ 25 ≤ Support2.x * Support2.x ^ 25 := mul_le_mul_of_nonneg_right hHundredLeX (by positivity)
      have h3 : Support2.x * Support2.x ^ 25 ≤ Support2.x ^ (120 : ℕ) := by
        rw [← pow_succ']; exact pow_le_pow_right₀ hx1 (by norm_num)
      linarith
    calc R.Z⁻¹ ≤ (100 * Support2.x ^ 25)⁻¹ := inv_anti₀ (by positivity) h1
      _ = u / 100 := by rw [hu, mul_inv]; ring
  have hI1 : (1 : ℝ) ≤ Support2.I := by exact_mod_cast R.I_pos
  have hI0 : (0 : ℝ) ≤ Support2.I := by linarith
  have hScaledErrorBound : (Support2.I : ℝ) * (Fintype.card (L ≃ₐ[ℚ] L) * Support2.sc.n * (8 * Support2.x ^ (-27 : ℝ))) ≤
      Support2.I * ((16 / 100) * u) := mul_le_mul_of_nonneg_left hB1 hI0
  rw [hDistSqEqSum, hXNegTwentyFive]
  have hUDivLeIMulUDiv : u / 100 ≤ Support2.I * u / 100 := by
    have := mul_le_mul_of_nonneg_right hI1 hu0.le
    linarith
  nlinarith [hs1, hTotalSumBound, hCardMulETSqLeInvZ, hScaledErrorBound, hInvZLeUDivHundred, hUDivLeIMulUDiv]

end ZetaTheory.RefinedSetupBounds

end
