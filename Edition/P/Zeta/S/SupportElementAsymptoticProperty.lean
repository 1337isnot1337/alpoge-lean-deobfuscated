/- Reading edition
Establishes an asymptotic threshold result asserting a pointwise property over all
elements in the support of the auxiliary parameter configuration once the base scale
exceeds a parameter-dependent threshold.
-/

module

public import P.Zeta.R.RefinedSetupPiecesAndOutputs
public import P.Zeta.P.PairedShiftConstructionsAndBudget
public import P.Zeta.N.NormalizedModelIdentities

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ZetaTheory.LocalCoverBounds

open ZeroEstimates ZeroEstimates.Field AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem eventual_base_mem :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ bound5 : ℕ, c₀ ≤ bound5 → ∀ (windowProfileFamily2 upperExponent c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (Support2 : ZeroDensityData L β₀ A a c B) (R : RefinedSetup Support2 K₀ Q cH windowProfileFamily2 bound5 upperExponent), x₀ ≤ Support2.x →
    ∀ p : R.supp,
      haveI := Support2.qNeZero
      (∀ (X : R.ComponentIndex2 → SampleDomain → ResidueVector Support2.w.D Support2.q) (blockPoints : Fin Support2.I → SampleDomain → ResidueVector Support2.w.D R.q'), R.inputsNondegenerate X blockPoints →
        (R.L' p).HasPairedSetup 3 R.pieceBlock Support2.exponentBound Support2.q R.q' X blockPoints) ∧
      (R.L' p).AdmissibleModulus Support2.exponentBound (Support2.exponentBound / 2) Support2.q ∧ (R.L' p).AdmissibleModulus Support2.exponentBound (Support2.exponentBound / 2) R.q' ∧
      ((Support2.exponentBound / 2 : ℕ) : ℝ) ≤ (R.L' p).Z ^ 3 ∧ Support2.scaledWeightPerPrime p.1 ≤ ((R.L' p).A : ℝ) ∧ (R.L' p).g.β ≤ Support2.scaledWeightPerPrime p.1 ∧
      (Fintype.card R.ComponentIndex2 : ℝ) * ((R.L' p).g.β * ((R.L' p).Z ^ 2)⁻¹) ≤ Support2.scaledWeightPerPrime p.1 * Support2.x ^ (-8 : ℝ) / 2 ∧
      0 ≤ Support2.scaledWeightPerPrime p.1 := by
  intro β₀ A a K₀ Q cH
  obtain ⟨c₀, hF⟩ := RefinedSetup.normalized_model_identities (L := L) β₀ A a K₀ Q cH
  refine ⟨c₀, fun bound5 hc windowProfileFamily2 upperExponent c B => ?_⟩
  obtain ⟨x₀, hXZero⟩ := hF bound5 hc windowProfileFamily2 upperExponent c B
  refine ⟨max x₀ 3, fun Support2 R hx p => ?_⟩
  have hx0 : x₀ ≤ Support2.x := le_trans (le_max_left _ _) hx
  have hx3 : (3 : ℝ) ≤ Support2.x := le_trans (le_max_right _ _) hx
  obtain ⟨-, -, -, -, hYPowMulLeQ, hFixedEstimate, hSd, -, -, hQAux, hcard, hSizeEstimate⟩ := hXZero Support2 R hx0
  obtain ⟨h4, hS', hSdCondition, hSdEstimate⟩ := hSd p
  haveI := Support2.qNeZero
  have hOneLeZ : (1 : ℝ) ≤ R.Z := by linarith [R.hundred_le]
  have hG : 1 ≤ Fintype.card (L ≃ₐ[ℚ] L) := Fintype.card_pos
  have hTwoLeQZero : (2 : ℝ) ≤ R.q₀ := by exact_mod_cast R.hqZeroPrime.two_le
  have ha := R.ha0_2
  have hx1 : (1 : ℝ) ≤ Support2.x := by linarith
  have hxpos : (0 : ℝ) < Support2.x := by linarith
  have hPow120Le : Support2.x ^ (120 : ℝ) ≤ Support2.x ^ (4 * (a + 30)) :=
    Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have hXPowALeLargerPow : Support2.x ^ a ≤ Support2.x ^ (4 * (a + 30)) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have hXRpowEqNatPow : Support2.x ^ (120 : ℝ) = Support2.x ^ (120 : ℕ) := by
    rw [← Real.rpow_natCast]; norm_num
  have hQZeroPowLeGroupPow : (R.q₀ : ℝ) ^ 10 ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) :=
    pow_le_pow_right₀ (by linarith) (by omega)
  have hOneLeQZeroPowTen : (1 : ℝ) ≤ (R.q₀ : ℝ) ^ 10 := one_le_pow₀ (by linarith)
  have hQZeroPowMulXPowLeZ : (R.q₀ : ℝ) ^ 10 * Support2.x ^ (120 : ℕ) ≤ R.Z := by
    calc (R.q₀ : ℝ) ^ 10 * Support2.x ^ (120 : ℕ)
        ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) * Support2.x ^ (4 * (a + 30)) := by
          rw [← hXRpowEqNatPow]; exact mul_le_mul hQZeroPowLeGroupPow hPow120Le (by positivity) (by positivity)
      _ ≤ R.Z := R.hZLower
  have hXPowALeZ : Support2.x ^ a ≤ R.Z := by
    calc Support2.x ^ a ≤ Support2.x ^ (4 * (a + 30)) := hXPowALeLargerPow
      _ ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) * Support2.x ^ (4 * (a + 30)) :=
          le_mul_of_one_le_left (Real.rpow_nonneg hxpos.le _) (hOneLeQZeroPowTen.trans hQZeroPowLeGroupPow)
      _ ≤ R.Z := R.hZLower
  have hLogXPos : 0 < Real.log Support2.x := Real.log_pos (by linarith)
  have hLogXLeX : Real.log Support2.x ≤ Support2.x := (Real.log_le_sub_one_of_pos hxpos).trans (by linarith)
  have hOneLeCeil : 1 ≤ Support2.exponentBound := Nat.one_le_ceil_iff.2 (by positivity)
  have hSizeLeTwoCube : (Support2.exponentBound : ℝ) ≤ 2 * Support2.x ^ 3 := by
    have hc := Nat.ceil_lt_add_one (show 0 ≤ Support2.x * Real.log Support2.x ^ 2 by positivity)
    have hLogXSqLeXSq : Real.log Support2.x ^ 2 ≤ Support2.x ^ 2 := pow_le_pow_left₀ hLogXPos.le hLogXLeX 2
    have hm : (Support2.exponentBound : ℝ) = (⌈Support2.x * Real.log Support2.x ^ 2⌉₊ : ℝ) := rfl
    have hOneLeXCube : (1 : ℝ) ≤ Support2.x ^ 3 := one_le_pow₀ hx1
    nlinarith
  have hCubeLePow120 : Support2.x ^ 3 ≤ Support2.x ^ (120 : ℕ) := pow_le_pow_right₀ hx1 (by norm_num)
  have hEighthLePow120 : Support2.x ^ 8 ≤ Support2.x ^ (120 : ℕ) := pow_le_pow_right₀ hx1 (by norm_num)
  have hTwiceCubeLeTenth : (R.q₀ : ℝ) ^ 3 * 2 ≤ (R.q₀ : ℝ) ^ 10 := by
    have h7 : (2 : ℝ) ^ 7 ≤ (R.q₀ : ℝ) ^ 7 := pow_le_pow_left₀ (by norm_num) hTwoLeQZero 7
    have h3 : (0 : ℝ) ≤ (R.q₀ : ℝ) ^ 3 := by positivity
    rw [show (10 : ℕ) = 3 + 7 from rfl, pow_add]; nlinarith
  have hCeilMulQZeroCubeLeZ : (Support2.exponentBound : ℝ) * (R.q₀ : ℝ) ^ 3 ≤ R.Z := by
    have h3 : (0 : ℝ) ≤ (R.q₀ : ℝ) ^ 3 := by positivity
    have hXPowNonneg5 : (0 : ℝ) ≤ Support2.x ^ (120 : ℕ) := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hTwiceCubeLeTenth hXPowNonneg5]
  have hTwiceEighthLeZ : 2 * Support2.x ^ 8 ≤ R.Z := by
    have hXPowNonneg5 : (0 : ℝ) ≤ Support2.x ^ (120 : ℕ) := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hTwiceCubeLeTenth hXPowNonneg5, one_le_pow₀ (M₀ := ℝ) (show (1:ℝ) ≤ R.q₀ by linarith) (n := 3)]
  have hCeilLeZ : (Support2.exponentBound : ℝ) ≤ R.Z := by
    have : (1 : ℝ) ≤ (R.q₀ : ℝ) ^ 3 := one_le_pow₀ (by linarith)
    nlinarith
  have hZLeCube : R.Z ≤ R.Z ^ 3 := le_self_pow₀ hOneLeZ (by norm_num)
  have hPlaceProperty := (R.pl p.1 p.2).primeBound
  have hPLeQZeroCube : ((p.1.1.P : ℕ) : ℝ) ≤ (R.q₀ : ℝ) ^ 3 := by
    have hOneLeQZero : (1 : ℝ) ≤ R.q₀ := by linarith
    rcases (R.mem_supp p.1).1 p.2 with ⟨-, h⟩ | h
    · have : ((p.1.1.P : ℕ) : ℝ) ≤ (R.q₀ : ℝ) ^ 2 := by exact_mod_cast h
      exact this.trans (pow_le_pow_right₀ hOneLeQZero (by norm_num))
    · have hQ : ((p.1.1.P : ℕ) : ℝ) ≤ R.q₀ := by
        have h1 : (p.1.1.P : ℕ) ≤ R.q₀ := by
          rw [h]; exact le_of_lt (lt_of_le_of_lt R.hQK0 R.hKZeroLtQZero)
        exact_mod_cast h1
      exact hQ.trans (le_self_pow₀ hOneLeQZero (by norm_num))
  have hPRealPos : (0 : ℝ) < ((p.1.1.P : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < (p.1.1.P : ℕ))
  have hP1 : (1 : ℝ) ≤ ((p.1.1.P : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ (p.1.1.P : ℕ))
  have hh : 0 < Support2.h := lt_of_lt_of_le (pow_pos (by linarith) _) R.hZPowLeH
  have ha₀ : 0 < Support2.a₀ := mul_pos hh hxpos
  have hβ : (R.L' p).g.β = Support2.a₀ / (R.q₀ : ℝ) ^ 3 := by
    rw [show (R.L' p).g.β = R.β from R.hPlanBetaEq p.1 p.2, R.β_eq]; rfl
  have hWeightEq : Support2.scaledWeightPerPrime p.1 = Support2.exponentBound * Support2.a₀ / ((p.1.1.P : ℕ) : ℝ) := rfl
  have hWeightNonneg : 0 ≤ Support2.scaledWeightPerPrime p.1 := by rw [hWeightEq]; positivity
  have hq3 : (0 : ℝ) < (R.q₀ : ℝ) ^ 3 := by positivity
  have hBetaLeValue : (R.L' p).g.β ≤ Support2.scaledWeightPerPrime p.1 := by
    rw [hβ, hWeightEq]
    calc Support2.a₀ / (R.q₀ : ℝ) ^ 3 ≤ Support2.a₀ / ((p.1.1.P : ℕ) : ℝ) := div_le_div_of_nonneg_left ha₀.le hPRealPos hPLeQZeroCube
      _ ≤ Support2.exponentBound * Support2.a₀ / ((p.1.1.P : ℕ) : ℝ) := by
          gcongr; exact le_mul_of_one_le_left ha₀.le (by exact_mod_cast hOneLeCeil)
  have hValueLeA : Support2.scaledWeightPerPrime p.1 ≤ ((R.L' p).A : ℝ) := by
    have hA : ((R.L' p).A : ℝ) = (R.L' p).g.β * R.Z := by
      show (((R.L' p).g.β * (R.L' p).Z).toNNReal : ℝ) = _
      rw [Real.coe_toNNReal _ (by rw [hβ]; positivity)]; rfl
    rw [hA, hβ, hWeightEq]
    calc Support2.exponentBound * Support2.a₀ / ((p.1.1.P : ℕ) : ℝ) ≤ Support2.exponentBound * Support2.a₀ := div_le_self (by positivity) hP1
      _ = (Support2.exponentBound * (R.q₀ : ℝ) ^ 3) * (Support2.a₀ / (R.q₀ : ℝ) ^ 3) := by field_simp
      _ ≤ R.Z * (Support2.a₀ / (R.q₀ : ℝ) ^ 3) := mul_le_mul_of_nonneg_right hCeilMulQZeroCubeLeZ (by positivity)
      _ = Support2.a₀ / (R.q₀ : ℝ) ^ 3 * R.Z := by ring
  refine ⟨fun X blockPoints hXCondition => ?_, ?_, hS', ?_, hValueLeA, hBetaLeValue, ?_, hWeightNonneg⟩
  · have hCardDLeZ : (Fintype.card Support2.w.D : ℝ) ≤ R.Z := by
      have hP := (R.pl p.1 p.2).pow_le
      have h5 : (Fintype.card Support2.w.D : ℝ) < (5 : ℝ) ^ Fintype.card Support2.w.D := by
        exact_mod_cast Nat.lt_pow_self (by norm_num)
      have hFivePowCardLePPowCard : (5 : ℝ) ^ Fintype.card Support2.w.D ≤ ((p.1.1.P : ℕ) : ℝ) ^ Fintype.card Support2.w.D :=
        pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hPlaceProperty) _
      linarith
    have hQNonneg2 : (0 : ℝ) < Support2.q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Support2.q)
    have hQPrimePos : (0 : ℝ) < R.q' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne R.q')
    have hlq : 0 ≤ Real.log Support2.q := by linarith [Support2.xsq_le_log, sq_nonneg Support2.x]
    have hLogQLeZ : Real.log Support2.q ≤ R.Z := by
      have h2 : Support2.x ^ 2 ≤ Support2.x ^ (120 : ℕ) := pow_le_pow_right₀ hx1 (by norm_num)
      have hq3 : (1 : ℝ) ≤ (R.q₀ : ℝ) ^ 3 := one_le_pow₀ (by linarith)
      have hTwoLeQZeroPowTen : (2 : ℝ) ≤ (R.q₀ : ℝ) ^ 10 := by linarith
      have h3 : 2 * Support2.x ^ (120 : ℕ) ≤ (R.q₀ : ℝ) ^ 10 * Support2.x ^ (120 : ℕ) :=
        mul_le_mul_of_nonneg_right hTwoLeQZeroPowTen (by positivity)
      linarith [Support2.log_two_mul_cube_le]
    have hILeZ : (Support2.I : ℝ) ≤ R.Z := Support2.index_le_pow.trans hXPowALeZ
    have hτ1 : R.sc'.τ ≤ 1 := by
      have h1 := R.sc'.tauBound2
      have he := R.sc'.power_bound
      have hT := R.sc'.hundred_le_T
      have he0 := R.sc'.tPowInvPos
      have h2 : R.sc'.e / R.sc'.T ≤ 1 := by
        rw [div_le_one (by linarith)]
        have : 1 / R.sc'.T ≤ 1 := by rw [div_le_one (by linarith)]; linarith
        linarith
      have h3 : (R.sc'.e / R.sc'.T) ^ 4 ≤ 1 := pow_le_one₀ (by positivity) h2
      linarith
    have hLogQPrimeLeOrCardZero : Real.log R.q' ≤ Real.log Support2.q ∨ Fintype.card Support2.w.D = 0 := by
      rcases Nat.eq_zero_or_pos (Fintype.card Support2.w.D) with h0 | h0
      · exact Or.inr h0
      · left
        apply Real.log_le_log hQPrimePos
        have hCardDMulQPrimeLeQ : (Fintype.card Support2.w.D : ℝ) * R.q' ≤ Support2.q := by
          have h1 : R.sc'.τ * Support2.q / 32 ≤ Support2.q := by
            have := mul_le_mul_of_nonneg_right hτ1 hQNonneg2.le
            linarith
          exact hQAux.trans h1
        have : (1 : ℝ) ≤ Fintype.card Support2.w.D := by exact_mod_cast h0
        exact (le_mul_of_one_le_left hQPrimePos.le this).trans hCardDMulQPrimeLeQ
    have htop : Real.exp (R.Z ^ 2) ≤ ((R.L' p).top : ℝ) := by
      unfold ZeroDensityData2.top
      push_cast
      have hZSqLeCeilFifth : R.Z ^ 2 ≤ (⌈R.Z ^ 5⌉₊ : ℝ) :=
        (pow_le_pow_right₀ hOneLeZ (by norm_num)).trans (Nat.le_ceil _)
      calc Real.exp (R.Z ^ 2) ≤ Real.exp (⌈R.Z ^ 5⌉₊ : ℝ) := Real.exp_le_exp.2 hZSqLeCeilFifth
        _ = Real.exp 1 ^ ⌈R.Z ^ 5⌉₊ := (Real.exp_one_pow _).symm
        _ ≤ (((R.L' p).P : ℕ) : ℝ) ^ ⌈R.Z ^ 5⌉₊ := by
          apply pow_le_pow_left₀ (Real.exp_pos 1).le
          have he := Real.exp_one_lt_d9
          have : (5 : ℝ) ≤ (((R.L' p).P : ℕ) : ℝ) := by exact_mod_cast hPlaceProperty
          linarith
    refine ⟨hOneLeCeil, hCeilLeZ, hXCondition, ?_, ?_, ?_, ?_, hYPowMulLeQ, hFixedEstimate, hQAux, ?_, hSdCondition⟩
    · show ((Fintype.card (Fin Support2.I) : ℕ) : ℝ) ≤ R.Z ^ 3
      rw [Fintype.card_fin]; linarith
    · exact hcard.trans hZLeCube
    · exact hSizeEstimate.trans hZLeCube
    · show (Fintype.card (Fin Support2.I) : ℝ) * Fintype.card Support2.w.D * Real.log R.q' ≤ R.Z ^ 3
      simp only [Fintype.card_fin]
      rcases hLogQPrimeLeOrCardZero with h | h
      · have key : ∀ i degree9 l l' z : ℝ, 0 ≤ i → 0 ≤ degree9 → 0 ≤ l → l' ≤ l → i ≤ z → degree9 ≤ z → l ≤ z →
            i * degree9 * l' ≤ z ^ 3 := by
          intro i degree9 l l' z hi hDegreeLe hl hll hZCondition hZDist hLogNonneg3
          have hz : 0 ≤ z := le_trans hi hZCondition
          have h1 : i * degree9 * l' ≤ i * degree9 * l := mul_le_mul_of_nonneg_left hll (mul_nonneg hi hDegreeLe)
          have h2 : i * degree9 ≤ z * z := mul_le_mul hZCondition hZDist hDegreeLe hz
          have h3 : i * degree9 * l ≤ z * z * z := mul_le_mul h2 hLogNonneg3 hl (mul_nonneg hz hz)
          calc i * degree9 * l' ≤ z * z * z := h1.trans h3
            _ = z ^ 3 := by ring
        exact key _ _ _ _ _ (Nat.cast_nonneg _) (Nat.cast_nonneg _) hlq h hILeZ hCardDLeZ hLogQLeZ
      · have h0 : (Fintype.card Support2.w.D : ℝ) = 0 := Nat.cast_eq_zero.2 h
        calc (Support2.I : ℝ) * Fintype.card Support2.w.D * Real.log R.q' = 0 := by rw [h0]; ring
          _ ≤ R.Z ^ 3 := pow_nonneg (zero_le_one.trans hOneLeZ) 3
    · have h1 : ((Support2.q * (R.L' p).Υ : ℕ) : ℝ) ≤ ((R.L' p).top : ℝ) := by
        push_cast; exact hSdEstimate.trans htop
      exact_mod_cast h1
  · obtain ⟨s1, s2, hPairWitness⟩ := h4
    have hFiveLeLocalP : 5 ≤ (R.L' p).P := hPlaceProperty
    have hOneLeUpsilon : 1 ≤ (R.L' p).Υ := Nat.one_le_pow _ _ (by omega)
    refine ⟨?_, ?_, hPairWitness⟩
    · have hOneLeUpsilonReal : (1 : ℝ) ≤ ((R.L' p).Υ : ℝ) := by exact_mod_cast hOneLeUpsilon
      have hQNonneg2 : (0 : ℝ) ≤ Support2.q := Nat.cast_nonneg _
      rcases le_or_gt 0 ((R.L' p).sc.Y ^ Support2.exponentBound) with hY | hY
      · have : ((R.L' p).Υ : ℝ) ^ 2 ≤ ((R.L' p).Υ :    ℝ) ^ 4 := pow_le_pow_right₀ hOneLeUpsilonReal (by norm_num)
        nlinarith
      · nlinarith [sq_nonneg ((R.L' p).Υ : ℝ)]
    · have hP1 : 1 ≤ (R.L' p).P := by omega
      calc (R.L' p).P ^ (Support2.exponentBound / 2) * (R.L' p).Υ ^ 2 ≤ (R.L' p).P ^ Support2.exponentBound * (R.L' p).Υ ^ 4 :=
            Nat.mul_le_mul (Nat.pow_le_pow_right hP1 (Nat.div_le_self _ _)) (Nat.pow_le_pow_right hOneLeUpsilon (by norm_num))
        _ ≤ Support2.q := s2
  · have : (((Support2.exponentBound / 2 : ℕ) : ℕ) : ℝ) ≤ Support2.exponentBound := by exact_mod_cast Nat.div_le_self _ _
    change (((Support2.exponentBound / 2 : ℕ) : ℕ) : ℝ) ≤ R.Z ^ 3
    linarith
  · have hXNegEightEqInv : Support2.x ^ (-8 : ℝ) = (Support2.x ^ 8)⁻¹ := by
      rw [Real.rpow_neg hxpos.le]; norm_cast
    have hZPos : 0 < R.Z := by linarith
    change (Fintype.card R.ComponentIndex2 : ℝ) * ((R.L' p).g.β * (R.Z ^ 2)⁻¹) ≤ _
    rw [hXNegEightEqInv]
    calc (Fintype.card R.ComponentIndex2 : ℝ) * ((R.L' p).g.β * (R.Z ^ 2)⁻¹)
        ≤ R.Z * (Support2.scaledWeightPerPrime p.1 * (R.Z ^ 2)⁻¹) :=
          mul_le_mul hcard (mul_le_mul_of_nonneg_right hBetaLeValue (by positivity)) (by rw [hβ]; positivity)
            (by linarith)
      _ = Support2.scaledWeightPerPrime p.1 / R.Z := by field_simp
      _ ≤ Support2.scaledWeightPerPrime p.1 / (2 * Support2.x ^ 8) := div_le_div_of_nonneg_left hWeightNonneg (by positivity) hTwiceEighthLeZ
      _ = Support2.scaledWeightPerPrime p.1 * (Support2.x ^ 8)⁻¹ / 2 := by field_simp

end ZetaTheory.LocalCoverBounds

end
