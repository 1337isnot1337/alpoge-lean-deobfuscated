/- Reading edition
Under a quantitative band-approximant hypothesis, proves an asymptotic chain-image
statement for each selected support element and every admissible pair of random input
families once threshold parameters are sufficiently large.
-/

module

public import P.Zeta.R.RefinedSetupPiecesAndOutputs
public import P.Zeta.N.NormalizedModelIdentities
public import P.Zeta.C.ChainImageOriginDistance
public import P.Zeta.G.GatheredSumTaggedDecomposition
public import P.Zeta.S.SliceRestrictionAndDigitInvariance

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ZetaTheory.SectorPieceBounds.ChainImage

open ZeroEstimates ZeroEstimates.Field AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem chain_image_band_approximant_bound (hH : ZeroEstimates.Field.Quantitative2.BandApproximantExists L) :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ bound5 : ℕ, c₀ ≤ bound5 → ∀ (windowProfileFamily2 upperExponent c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (Support2 : ZeroDensityData L β₀ A a c B) (R : RefinedSetup Support2 K₀ Q cH windowProfileFamily2 bound5 upperExponent), x₀ ≤ Support2.x →
    ∀ p ∈ R.attachedSuppAtQ, ∀ (X : R.ComponentIndex2 → SampleDomain → ResidueVector Support2.w.D Support2.q) (blockPoints : Fin Support2.I → SampleDomain → ResidueVector Support2.w.D R.q'), R.inputsNondegenerate X blockPoints →
      haveI := Support2.qNeZero
      ∑ k, (R.chain2 p.1).b (R.ℛ.evalOrZero ((R.L' p).weightLevelSet ((R.L' p).flat Support2.a₀ (R.S k))) Support2.q (X k))
          ((R.chain2 p.1).nu2 (R.hPart2 X blockPoints)) - Support2.I * Support2.a₀ * Support2.x ^ (-8 : ℝ) / 4 ≤
        (R.chain2 p.1).b (coneSum Finset.univ fun k => R.ℛ.evalOrZero ((R.L' p).weightLevelSet ((R.L' p).flat Support2.a₀ (R.S k))) Support2.q (X k))
          ((R.chain2 p.1).nu2 (R.hPart2 X blockPoints)) := by
  intro β₀ A a K₀ Q cH
  obtain ⟨cF, hF⟩ := RefinedSetup.normalized_model_identities (L := L) β₀ A a K₀ Q cH
  obtain ⟨xP2, hP⟩ := chain_image_volume_zero_and_dist_le (L := L) β₀ A a K₀ Q cH
  obtain ⟨xB, hB⟩ := ZetaTheory.GatheredSumEstimates.gatheredSum_b_lower_bound (L := L) 1 2
  refine ⟨max (max cF 0) (max xP2 xB), ?_⟩
  intro bound5 hMaxLeBound windowProfileFamily2 upperExponent c B
  obtain ⟨xF, hxF⟩ := hF bound5 (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hMaxLeBound) windowProfileFamily2 upperExponent c B
  obtain ⟨xP, hxP⟩ := hP bound5 (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hMaxLeBound) windowProfileFamily2 upperExponent c B
  have hRelationDegreeLeBound : xB ≤ bound5 := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hMaxLeBound
  refine ⟨max (max xF 3) (max xP 3), ?_⟩
  intro Support2 R hx p hp X blockPoints hXAux
  haveI := Support2.qNeZero
  have hThresholdFLeX : xF ≤ Support2.x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hThresholdPLeX : xP ≤ Support2.x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hx3 : (3 : ℝ) ≤ Support2.x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  have hx2 : (2 : ℝ) ≤ Support2.x := by linarith
  have hx0 : (0 : ℝ) < Support2.x := by linarith
  have hx1 : (1 : ℝ) ≤ Support2.x := by linarith
  obtain ⟨hSBounds, hFlatAux, -, -, hAdm, -, -, -, -, -, hcard, -⟩ := hxF Support2 R hThresholdFLeX
  have hPBound := hxP Support2 R hThresholdPLeX p hp X blockPoints hXAux
  have hS0 : ∀ k τ u, 0 ≤ R.S k τ u := fun k τ u => (hSBounds p (R.pieceBlock k)).nonneg ⟨k, rfl⟩ τ u
  have hSLeHalf : ∀ k τ u, R.S k τ u ≤ (Support2.exponentBound : ℝ) / 2 := by
    intro k τ u
    have h := hFlatAux p (R.pieceBlock k) τ u
    have h0 : ∑ k' ∈ Finset.univ.filter (fun k' => R.pieceBlock k' = R.pieceBlock k),
          R.S k' ((R.L' p).Frame2 ^ 0 * τ) (u + ((0 : ℕ) : ℝ) * Real.log (R.L' p).P) ≤
        ∑ i ∈ Finset.range ((R.L' p).index7 + 1), ∑ k' ∈ Finset.univ.filter (fun k' => R.pieceBlock k' = R.pieceBlock k),
          R.S k' ((R.L' p).Frame2 ^ i * τ) (u + i * Real.log (R.L' p).P) :=
      Finset.single_le_sum (f := fun i : ℕ => ∑ k' ∈ Finset.univ.filter (fun k' => R.pieceBlock k' = R.pieceBlock k),
          R.S k' ((R.L' p).Frame2 ^ i * τ) (u + (i : ℝ) * Real.log (R.L' p).P))
        (fun i _ => Finset.sum_nonneg fun k' _ => hS0 _ _ _) (Finset.mem_range.2 (Nat.succ_pos _))
    have h1 : R.S k τ u ≤ ∑ k' ∈ Finset.univ.filter (fun k' => R.pieceBlock k' = R.pieceBlock k),
          R.S k' ((R.L' p).Frame2 ^ 0 * τ) (u + ((0 : ℕ) : ℝ) * Real.log (R.L' p).P) := by
      simp only [pow_zero, one_mul, Nat.cast_zero, zero_mul, add_zero]
      exact Finset.single_le_sum (f := fun k' => R.S k' τ u) (fun k' _ => hS0 _ _ _)
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩)
    linarith
  have hFlatLe : ∀ k τ j, (R.L' p).flat Support2.a₀ (R.S k) τ j ≤ Support2.exponentBound := by
    intro k τ j
    show ⌊sInf ((fun μ => R.S k τ (Real.log (Support2.a₀ / μ))) '' (R.L' p).bandSet j)⌋₊ ≤ Support2.exponentBound
    have hs : sInf ((fun μ => R.S k τ (Real.log (Support2.a₀ / μ))) '' (R.L' p).bandSet j) ≤ (Support2.exponentBound : ℝ) := by
      rcases Set.eq_empty_or_nonempty ((fun μ => R.S k τ (Real.log (Support2.a₀ / μ))) '' (R.L' p).bandSet j)
        with he | ⟨y, hy⟩
      · rw [he, Real.sInf_empty]
        exact Nat.cast_nonneg _
      · have hb : BddBelow ((fun μ => R.S k τ (Real.log (Support2.a₀ / μ))) '' (R.L' p).bandSet j) :=
          ⟨0, by rintro _ ⟨μ, -, rfl⟩; exact hS0 _ _ _⟩
        refine (csInf_le hb hy).trans ?_
        obtain ⟨μ, -, rfl⟩ := hy
        have h1 := hSLeHalf k τ (Real.log (Support2.a₀ / μ))
        have h2 : (0 : ℝ) ≤ Support2.exponentBound := Nat.cast_nonneg _
        linarith
    exact (Nat.floor_mono hs).trans (Nat.floor_natCast _).le
  have hHundredLeZ : (100 : ℝ) ≤ R.Z := R.hundred_le
  have hZPos : (0 : ℝ) < R.Z := by linarith
  have hh : 0 < Support2.h := lt_of_lt_of_le (pow_pos hZPos _) R.hZPowLeH
  have hOneLeQ : (1 : ℝ) ≤ R.q₀ := by exact_mod_cast R.hqZeroPrime.one_lt.le
  have hQ0CubePos : (0 : ℝ) < (R.q₀ : ℝ) ^ 3 := by positivity
  have ha0 : Support2.a₀ = Support2.h * Support2.x := rfl
  have hβ : R.β = Support2.a₀ / (R.q₀ : ℝ) ^ 3 := by rw [R.β_eq, ha0]
  have haZeroPos : 0 < Support2.a₀ := by rw [ha0]; exact mul_pos hh hx0
  have hBetaNonneg : 0 ≤ R.β := by rw [hβ]; positivity
  have hBetaLeAZero : R.β ≤ Support2.a₀ := by rw [hβ]; exact div_le_self haZeroPos.le (one_le_pow₀ hOneLeQ)
  have hBetaEq : (R.L' p).g.β = R.β := R.hPlanBetaEq p.1 p.2
  have hA : ((R.L' p).A : ℝ) = R.β * R.Z := by
    unfold ZeroDensityData2.A
    rw [hBetaEq]
    show ((R.β * R.Z).toNNReal : ℝ) = R.β * R.Z
    rw [Real.coe_toNNReal _ (mul_nonneg hBetaNonneg hZPos.le)]
  have hOneLeCard : 1 ≤ windowProfileFamily2 := by
    have hT : (100 : ℝ) ≤ R.Z ^ windowProfileFamily2 := R.hTPrimeEq ▸ R.sc'.hundred_le_T
    have hgen : ∀ n : ℕ, (100 : ℝ) ≤ R.Z ^ n → 1 ≤ n := by
      intro n hn
      rcases Nat.eq_zero_or_pos n with h | h
      · subst h
        norm_num at hn
      · exact h
    exact hgen windowProfileFamily2 hT
  have hOneLeAutCard : 1 ≤ Fintype.card (L ≃ₐ[ℚ] L) := Fintype.card_pos_iff.2 ⟨1⟩
  have hq3 : (R.q₀ : ℝ) ^ 3 ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) :=
    pow_le_pow_right₀ hOneLeQ (by omega)
  have hI1 : (1 : ℝ) ≤ Support2.I := by exact_mod_cast R.I_pos
  have hSqrtILeI : Real.sqrt Support2.I ≤ Support2.I := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ Support2.I by linarith), Real.sqrt_nonneg (Support2.I : ℝ)]
  have hxa : (Support2.I : ℝ) * Support2.x ^ 4 ≤ Support2.x ^ (4 * (a + 30)) := by
    have h1 : (Support2.I : ℝ) * Support2.x ^ 4 ≤ Support2.x ^ a * Support2.x ^ 4 :=
      mul_le_mul_of_nonneg_right Support2.index_le_pow (by positivity)
    have h2 : Support2.x ^ a * Support2.x ^ 4 = Support2.x ^ (a + 4) := by
      rw [Real.rpow_add hx0, ← Real.rpow_natCast]
      norm_num
    have h3 : Support2.x ^ (a + 4) ≤ Support2.x ^ (4 * (a + 30)) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [R.ha0_2])
    linarith
  have hSqrtIXPowQCubeLeZ : Real.sqrt Support2.I * Support2.x ^ 4 * (R.q₀ : ℝ) ^ 3 ≤ R.Z := by
    calc Real.sqrt Support2.I * Support2.x ^ 4 * (R.q₀ : ℝ) ^ 3 ≤ Support2.I * Support2.x ^ 4 * (R.q₀ : ℝ) ^ 3 := by gcongr
      _ ≤ Support2.x ^ (4 * (a + 30)) * (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) :=
        mul_le_mul hxa hq3 (by positivity) (by positivity)
      _ = (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) * Support2.x ^ (4 * (a + 30)) := mul_comm _ _
      _ ≤ R.Z := R.hZLower
  have hXPow120LeZ : Support2.x ^ 120 ≤ R.Z := by
    have hXPowLeZ : Support2.x ^ (4 * (a + 30)) ≤ R.Z :=
      le_trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hOneLeQ)) R.hZLower
    have hXPowLeLargerPow : Support2.x ^ ((120 : ℕ) : ℝ) ≤ Support2.x ^ (4 * (a + 30)) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith [R.ha0_2])
    rw [Real.rpow_natCast] at hXPowLeLargerPow
    linarith
  have hCeilDef : Support2.exponentBound = ⌈Support2.x * Real.log Support2.x ^ 2⌉₊ := rfl
  have hLogXPos : 0 < Real.log Support2.x := Real.log_pos (by linarith)
  have hLogXLeX : Real.log Support2.x ≤ Support2.x := (Real.log_le_sub_one_of_pos hx0).trans (by linarith)
  have hOneLeCeil : 1 ≤ Support2.exponentBound := by
    rw [hCeilDef]
    exact Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (by positivity)).ne'
  have hCeilLeZ : (Support2.exponentBound : ℝ) ≤ (R.L' p).Z := by
    show (Support2.exponentBound : ℝ) ≤ R.Z
    rw [hCeilDef]
    have hy0 : 0 ≤ Support2.x * Real.log Support2.x ^ 2 := by positivity
    have hc := Nat.ceil_lt_add_one hy0
    have hy : Support2.x * Real.log Support2.x ^ 2 ≤ Support2.x ^ 3 := by
      have : Real.log Support2.x ^ 2 ≤ Support2.x ^ 2 := pow_le_pow_left₀ hLogXPos.le hLogXLeX 2
      nlinarith
    have hTwoLeXPow : (2 : ℝ) ≤ Support2.x ^ 117 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hx2 117)
    have hOneLeXCube : (1 : ℝ) ≤ Support2.x ^ 3 := one_le_pow₀ hx1
    have h120 : Support2.x ^ 3 + 1 ≤ Support2.x ^ 120 := by
      rw [show Support2.x ^ 120 = Support2.x ^ 3 * Support2.x ^ 117 by ring]
      nlinarith
    linarith
  have hSizeParamsAll : ∀ k, (R.L' p).SizeParams Support2.exponentBound ((R.L' p).weightLevelSet ((R.L' p).flat Support2.a₀ (R.S k))) Support2.q := by
    intro k
    refine ⟨hOneLeCeil, ?_, hCeilLeZ, ZetaTheory.ZeroDensityData2.SliceDecomposition.hMapLevels (R.L' p) (hFlatLe k), hAdm⟩
    have h := hCeilLeZ.trans R.hZLeNPrime
    exact_mod_cast h
  have hU : Uniform2 (fun o => ((fun k => X k o), fun b => blockPoints b o)) := hXAux
  have hXCondition : (R.L' p).jointlyNondegenerate (q := fun _ : R.ComponentIndex2 => Support2.q) X :=
    AuxiliaryTheory.PrimeCoordinates.Locality.nondegenerate_fst_of_pair (E := fun o k => X k o) (E' := fun o b => blockPoints b o) hU
  have hdist : dist ((R.chain2 p.1).nu2 (R.hPart2 X blockPoints)) ImportedChain.o ≤ ((R.L' p).A : ℝ) * (R.L' p).sc.T := by
    rw [hA]
    show _ ≤ R.β * R.Z * R.sc'.T
    rw [R.hTPrimeEq]
    have e1 : Support2.a₀ * Real.sqrt Support2.I * Support2.x ^ 4 =
        R.β * (Real.sqrt Support2.I * Support2.x ^ 4 * (R.q₀ : ℝ) ^ 3) := by
      rw [hβ, div_mul_eq_mul_div, eq_div_iff hQ0CubePos.ne']
      ring
    calc dist ((R.chain2 p.1).nu2 (R.hPart2 X blockPoints)) ImportedChain.o ≤ Support2.a₀ * Real.sqrt Support2.I * Support2.x ^ 4 := hPBound.2
      _ = R.β * (Real.sqrt Support2.I * Support2.x ^ 4 * (R.q₀ : ℝ) ^ 3) := e1
      _ ≤ R.β * R.Z := mul_le_mul_of_nonneg_left hSqrtIXPowQCubeLeZ hBetaNonneg
      _ ≤ R.β * R.Z * R.Z ^ windowProfileFamily2 := le_mul_of_one_le_right (mul_nonneg hBetaNonneg hZPos.le) (one_le_pow₀ (by linarith))
  have hAInvZSqBound : ((R.L' p).A : ℝ) * ((R.L' p).Z ^ 2)⁻¹ ≤ Support2.I * Support2.a₀ * Support2.x ^ (-8 : ℝ) / 4 := by
    rw [hA]
    show R.β * R.Z * (R.Z ^ 2)⁻¹ ≤ _
    have e2 : R.β * R.Z * (R.Z ^ 2)⁻¹ = R.β / R.Z := by
      field_simp <;> ring
    rw [e2, Real.rpow_neg hx0.le, show ((8 : ℝ)) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hFourLeXPow : (4 : ℝ) ≤ Support2.x ^ 112 :=
      le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hx2 112)
    have hFourXPowLeXPow : 4 * Support2.x ^ 8 ≤ Support2.x ^ 120 := by
      rw [show Support2.x ^ 120 = Support2.x ^ 8 * Support2.x ^ 112 by ring]
      nlinarith [pow_pos hx0 8]
    have h4 : 4 * Support2.x ^ 8 ≤ Support2.I * R.Z := hFourXPowLeXPow.trans (hXPow120LeZ.trans (le_mul_of_one_le_left hZPos.le hI1))
    have hXPowNeZero : Support2.x ^ 8 ≠ 0 := (pow_pos hx0 8).ne'
    have hy0 : 0 ≤ (Support2.x ^ 8)⁻¹ := inv_nonneg.2 (pow_pos hx0 8).le
    have hAZeroMulInvCancel : Support2.a₀ * (Support2.x ^ 8 * (Support2.x ^ 8)⁻¹) = Support2.a₀ := by rw [mul_inv_cancel₀ hXPowNeZero, mul_one]
    have hint := mul_le_mul_of_nonneg_left h4 (show 0 ≤ Support2.a₀ * (Support2.x ^ 8)⁻¹ / 4 by positivity)
    have hbz : R.β / R.Z ≤ Support2.a₀ / R.Z := div_le_div_of_nonneg_right hBetaLeAZero hZPos.le
    refine hbz.trans ?_
    rw [div_le_iff₀ hZPos]
    linarith [hint, hAZeroMulInvCancel]
  have hRelationDegree : (R.L' p).withinBounds xB := (R.hPlanWithinBounds p.1 p.2).mono hRelationDegreeLeBound
  have hCardLeZPowOne : (Fintype.card R.ComponentIndex2 : ℝ) ≤ (R.L' p).Z ^ 1 := by rw [pow_one]; exact hcard
  have key := hB (R.L' p) hRelationDegree (ν := R.ComponentIndex2) Support2.exponentBound (fun k => (R.L' p).weightLevelSet ((R.L' p).flat Support2.a₀ (R.S k)))
    (fun _ => Support2.q) X hCardLeZPowOne hSizeParamsAll hXCondition ((R.chain2 p.1).nu2 (R.hPart2 X blockPoints)) hPBound.1 hdist
  have hWeightLevelSum : ∑ k, (R.chain2 p.1).b (R.ℛ.evalOrZero ((R.L' p).weightLevelSet ((R.L' p).flat Support2.a₀ (R.S k))) Support2.q (X k))
          ((R.chain2 p.1).nu2 (R.hPart2 X blockPoints)) - ((R.L' p).A : ℝ) * ((R.L' p).Z ^ 2)⁻¹ ≤
        (R.chain2 p.1).b (coneSum Finset.univ fun k => R.ℛ.evalOrZero ((R.L' p).weightLevelSet ((R.L' p).flat Support2.a₀ (R.S k))) Support2.q (X k))
          ((R.chain2 p.1).nu2 (R.hPart2 X blockPoints)) := key
  linarith

end ZetaTheory.SectorPieceBounds.ChainImage
