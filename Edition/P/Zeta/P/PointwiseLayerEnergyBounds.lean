/- Reading edition
Collects identities for sums of centred weights and their affine squares, finds an odd
multiple controlling scaled weights, and bounds the pointwise energy by squares of the
high, resonance and remainder tables.
-/

module
public import P.Zeta.B.BandTableMeasurability
public import P.Zeta.O.OddNearestDensityBounds
public import P.Zeta.D.DigitwiseInterpolationEnergy
public import P.Zeta.H.HighWeightTableBounds
public import P.ZeroEstimates.L.LogMeasureTotalMass
public import P.ZeroEstimates.R.RecombinedProfileStabilityAndEnergy
public import P.ZeroEstimates.S.SplitProfileNormCalculations
public import P.ZeroEstimates.L.LayeredDigitIncrementsAndSummationByParts

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.LayerDecomposition.PointwiseEnergyBounds

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.GridApproximation ZetaTheory.LayerDecomposition

variable {p : ℕ} [Fact p.Prime] {r n : ℕ}

theorem rho_sum_eq_zero2 (r : ℕ) : ∑ i : Fin (r + 1), rho2 r i = 0 := by
  have h1 : ∑ i : Fin (r + 1), ((i : ℕ) : ℝ) = ∑ i ∈ Finset.range (r + 1), (i : ℝ) :=
    Fin.sum_univ_eq_sum_range (fun i => (i : ℝ)) (r + 1)
  have h2 : (∑ i ∈ Finset.range (r + 1), (i : ℝ)) * 2 = ((r : ℝ) + 1) * r := by
    have h := Finset.sum_range_id_mul_two (r + 1)
    rw [Nat.add_sub_cancel] at h
    have h' : ((∑ i ∈ Finset.range (r + 1), i : ℕ) : ℝ) * 2 = (((r + 1) * r : ℕ) : ℝ) := by
      exact_mod_cast h
    push_cast at h'
    exact h'
  simp only [ProjectiveLineShells.rho2, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [h1]
  push_cast
  linarith

theorem sum_rho_sq_le2 (r : ℕ) : ∑ i : Fin (r + 1), rho2 r i ^ 2 ≤ (r + 1) * (r : ℝ) ^ 2 := by
  have h : ∀ i : Fin (r + 1), rho2 r i ^ 2 ≤ (r : ℝ) ^ 2 := by
    intro i
    have hi : ((i : ℕ) : ℝ) ≤ r := by exact_mod_cast Nat.lt_succ_iff.1 i.2
    have hINonneg : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
    unfold ProjectiveLineShells.rho2
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ (r : ℝ) / 2 + (i : ℕ))
      (by linarith : (0 : ℝ) ≤ 3 * (r : ℝ) / 2 - (i : ℕ))]
  calc ∑ i : Fin (r + 1), rho2 r i ^ 2 ≤ ∑ _i : Fin (r + 1), (r : ℝ) ^ 2 :=
        Finset.sum_le_sum fun i _ => h i
    _ = (r + 1) * (r : ℝ) ^ 2 := by simp

theorem sum_affine_rho_sq_eq2 (r : ℕ) (x A : ℝ) :
    ∑ i : Fin (r + 1), (x * rho2 r i + A) ^ 2 =
      x ^ 2 * ∑ i : Fin (r + 1), rho2 r i ^ 2 + (r + 1) * A ^ 2 := by
  have h : ∀ i : Fin (r + 1), (x * rho2 r i + A) ^ 2 = x ^ 2 * rho2 r i ^ 2 + 2 * x * A * rho2 r i + A ^ 2 :=
    fun i => by ring
  simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum, rho_sum_eq_zero2, mul_zero, add_zero,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]

theorem sum_toNNReal_affine_sq_eq (r : ℕ) {A G : ℝ} (hG : 0 ≤ G) (hGrLe : G * r ≤ 2 * A) :
    ∑ i : Fin (r + 1), (((A + G * rho2 r i).toNNReal : ℝ≥0) : ℝ) ^ 2 =
      G ^ 2 * ∑ i : Fin (r + 1), rho2 r i ^ 2 + (r + 1) * A ^ 2 := by
  have h : ∀ i : Fin (r + 1), (((A + G * rho2 r i).toNNReal : ℝ≥0) : ℝ) = G * rho2 r i + A := by
    intro i
    have hi : ((i : ℕ) : ℝ) ≤ r := by exact_mod_cast Nat.lt_succ_iff.1 i.2
    have h0 : 0 ≤ A + G * rho2 r i := by
      unfold ProjectiveLineShells.rho2
      nlinarith [mul_nonneg hG (sub_nonneg.2 hi)]
    rw [Real.coe_toNNReal _ h0]
    ring
  simp only [h]
  exact sum_affine_rho_sq_eq2 r G A

theorem sq_mul_add_le_of_le_max {g G R A T E : ℝ} (hg0 : 0 ≤ g) (hG : 0 ≤ G) (hGLeMax : g ≤ max 1 G) (hR : 0 ≤ R)
    (hRE : R ≤ E) (hT : G ^ 2 * R + A ≤ T) : g ^ 2 * R + A ≤ T + E := by
  have hm : g ^ 2 ≤ 1 + G ^ 2 := by
    rcases le_total 1 G with h | h
    · rw [max_eq_right h] at hGLeMax
      nlinarith
    · rw [max_eq_left h] at hGLeMax
      nlinarith
  nlinarith [mul_le_mul_of_nonneg_right hm hR]

omit [Fact p.Prime] in
theorem smul_table_eq_table_smul (L : LayerData p n) :
    L.a • linearStageWeights r L.b L.c = linearRowTable r (L.a • L.b) (L.a • L.c) := by
  funext i j μ
  show L.a * (((r - (i : ℕ) : ℕ) : ℝ≥0) * L.b j μ + L.c j μ) =
    (r - (i : ℕ)) • (L.a * L.b j μ) + L.a * L.c j μ
  rw [nsmul_eq_mul]
  ring

theorem exists_odd_scaledWeight_le (hW : ZeroEstimates.StandardWindowConventions) (hp : 7 ≤ p) (L : LayerData p n) {N : Finset (OnePoint (ZMod p))}
    (hN : N.card = 3) (j : ℕ) {μ : ℝ} (hμ : μ ∈ admissibleWindow p) :
    ∃ e : ℕ, Odd e ∧ (ZeroEstimates.Cone.scaledNormalizedWeight N (fun _ => L.a • L.b) j μ : ℝ) ≤
      max 1 (μ - 3 * |(L.a : ℝ) * L.b j μ - e * μ|) := by
  obtain ⟨h1, h2⟩ := ZeroEstimates.Cone.mem_window_bounds hW hμ
  have hμ0 : 0 < μ := by linarith
  have hMuNeZero : μ ≠ 0 := hμ0.ne'
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have ha0 : (0 : ℝ) ≤ L.a := L.a.2
  have hb1 : (L.b j μ : ℝ) ≤ 1 := by exact_mod_cast L.bLeOne j μ
  set ω : ℝ≥0 := L.a * L.b j μ / μ.toNNReal with hω
  have hCoeOmegaEq : (ω : ℝ) = L.a * L.b j μ / μ := by
    rw [hω, NNReal.coe_div, NNReal.coe_mul, Real.coe_toNNReal _ hμ0.le]
  have h3 : 3 * (ω : ℝ) ≤ 2 * p := by
    rw [hCoeOmegaEq, ← mul_div_assoc, div_le_iff₀ hμ0]
    by_cases hb : L.b j μ = 0
    · rw [hb, NNReal.coe_zero]
      nlinarith [mul_pos hp0 hμ0]
    · have hlo := (L.bSupport j μ hb).1
      have h3a := L.threeALePLo
      nlinarith [mul_le_mul_of_nonneg_left hb1 ha0, mul_le_mul_of_nonneg_left hlo.le hp0.le, mul_pos hp0 hμ0]
  obtain ⟨e, he, hd⟩ := ZetaTheory.LayerDecomposition.exists_odd_density_bound hp hN h3
  refine ⟨e, he, ?_⟩
  have hg : (ZeroEstimates.Cone.scaledNormalizedWeight N (fun _ => L.a • L.b) j μ : ℝ) = μ * (uniformLimitDensity N ω : ℝ) := by
    show ((μ.toNNReal * uniformLimitDensity N ω : ℝ≥0) : ℝ) = _
    rw [NNReal.coe_mul, Real.coe_toNNReal _ hμ0.le]
  rw [hg]
  refine (mul_le_mul_of_nonneg_left hd hμ0.le).trans ?_
  rw [mul_max_of_nonneg _ _ hμ0.le]
  refine max_le_max ?_ (le_of_eq ?_)
  · rw [mul_one_div, div_le_one hp0]
    exact h2.le
  · rw [hCoeOmegaEq]
    have hq : (L.a : ℝ) * L.b j μ / μ - e = ((L.a : ℝ) * L.b j μ - e * μ) / μ := by
      field_simp
    rw [hq, abs_div, abs_of_pos hμ0]
    field_simp
    try ring

theorem sum_sq_rho_weight_le_sum_sq_add_error (hW : ZeroEstimates.StandardWindowConventions) (hp : 7 ≤ p) (L : LayerData p n) {N : Finset (OnePoint (ZMod p))}
    (hN : N.card = 3) {B : Set ℝ} (hB : isIndicatorOn L B) (j : ℕ) {μ : ℝ} (hμ : μ ∈ admissibleWindow p) :
    ∑ i : Fin (r + 1), ((ZeroEstimates.Cone.scaledNormalizedWeight N (fun _ => L.a • L.b) j μ : ℝ) * rho2 r i +
        ∑ _v ∈ N, ((((L.a • L.c) j μ : ℝ≥0) : ℝ) + (r : ℝ) * (((L.a • L.b) j μ : ℝ≥0) : ℝ) / 2)) ^ 2 ≤
      ∑ i : Fin (r + 1), (highWeightTable r L.a L.b L.c i j μ : ℝ) ^ 2 +
        ∑ e ∈ oddMultiples L.a L.lo, ∑ i : Fin (r + 1), (oddResonanceTable r L.a L.c L.weightDepth B e i j μ : ℝ) ^ 2 +
          ∑ i : Fin (r + 1), (remainderTable r L.a L.lo L.b L.c B i j μ : ℝ) ^ 2 + (r + 1) * (r : ℝ) ^ 2 := by
  classical
  obtain ⟨h1, h2⟩ := ZeroEstimates.Cone.mem_window_bounds hW hμ
  have hμ0 : 0 < μ := by linarith
  have ha0 : (0 : ℝ) < L.a := L.a_pos
  have hBNonneg : (0 : ℝ) ≤ L.b j μ := (L.b j μ).2
  have hc0 : (0 : ℝ) ≤ L.c j μ := (L.c j μ).2
  have hb1 : (L.b j μ : ℝ) ≤ 1 := by exact_mod_cast L.bLeOne j μ
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hDecimalEq : (0.76 : ℝ) = 19 / 25 := by norm_num
  have hSumConstantEq : ∑ _v ∈ N, ((((L.a • L.c) j μ : ℝ≥0) : ℝ) + (r : ℝ) * (((L.a • L.b) j μ : ℝ≥0) : ℝ) / 2) =
      3 * (L.a : ℝ) * ((L.c j μ : ℝ) + r * (L.b j μ : ℝ) / 2) := by
    rw [Finset.sum_const, hN, nsmul_eq_mul]
    simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
    push_cast
    ring
  rw [hSumConstantEq, sum_affine_rho_sq_eq2]
  have hg0 : (0 : ℝ) ≤ ZeroEstimates.Cone.scaledNormalizedWeight N (fun _ => L.a • L.b) j μ := NNReal.coe_nonneg _
  have hSumSqNonneg : 0 ≤ ∑ i : Fin (r + 1), rho2 r i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hRE := sum_rho_sq_le2 r
  have hMainSumSqNonneg : 0 ≤ ∑ i : Fin (r + 1), (highWeightTable r L.a L.b L.c i j μ : ℝ) ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  have hDoubleSumSqNonneg : 0 ≤ ∑ e ∈ oddMultiples (L.a : ℝ) L.lo, ∑ i : Fin (r + 1), (oddResonanceTable r L.a L.c L.weightDepth B e i j μ : ℝ) ^ 2 :=
    Finset.sum_nonneg fun e _ => Finset.sum_nonneg fun i _ => sq_nonneg _
  have hResidualSumSqNonneg : 0 ≤ ∑ i : Fin (r + 1), (remainderTable r L.a L.lo L.b L.c B i j μ : ℝ) ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  obtain ⟨e', hEPrimeOdd, hEPrimeSpec⟩ := exists_odd_scaledWeight_le hW hp L hN j hμ
  by_cases hhi : μ ∈ highRange (L.a : ℝ)
  ·
    have hNineteenOverTwentyFiveALeMu : 19 / 25 * (L.a : ℝ) ≤ μ := by
      have h := (show 0.76 * (L.a : ℝ) ≤ μ from hhi)
      rwa [hDecimalEq] at h
    have hGapNonneg : 0 ≤ scaledTentWeight L.a L.b j μ := by
      unfold scaledTentWeight
      exact le_max_left _ _
    have hGapLe4 : scaledTentWeight L.a L.b j μ ≤ 3 * L.a * L.b j μ := by
      unfold scaledTentWeight
      refine max_le (by positivity) ?_
      have := min_le_left ((L.a : ℝ) * L.b j μ) μ
      nlinarith
    have hMainSumSqEq : ∑ i : Fin (r + 1), (highWeightTable r L.a L.b L.c i j μ : ℝ) ^ 2 =
        scaledTentWeight L.a L.b j μ ^ 2 * ∑ i : Fin (r + 1), rho2 r i ^ 2 +
          (r + 1) * (3 * (L.a : ℝ) * ((L.c j μ : ℝ) + r * (L.b j μ : ℝ) / 2)) ^ 2 := by
      simp only [highWeightTable, Set.indicator_of_mem hhi]
      exact sum_toNNReal_affine_sq_eq r hGapNonneg (by nlinarith [mul_le_mul_of_nonneg_right hGapLe4 hr0, mul_nonneg ha0.le hc0])
    refine sq_mul_add_le_of_le_max hg0 hGapNonneg (hEPrimeSpec.trans (max_le_max le_rfl ?_)) hSumSqNonneg hRE (by linarith)
    unfold scaledTentWeight
    rcases hEPrimeOdd with ⟨k, rfl⟩
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk
      refine le_max_of_le_right ?_
      have hCastOddZeroEqOne : (((2 * 0 + 1 : ℕ) : ℝ)) = 1 := by norm_num
      rw [hCastOddZeroEqOne, one_mul]
      rcases le_total ((L.a : ℝ) * L.b j μ) μ with h | h
      · rw [min_eq_left h, abs_of_nonpos (by linarith)]
        linarith
      · rw [min_eq_right h, abs_of_nonneg (by linarith)]
        linarith
    · refine le_trans ?_ (le_max_left _ _)
      have hThreeLeOddCast : (3 : ℝ) ≤ ((2 * k + 1 : ℕ) : ℝ) := by
        have : (1 : ℝ) ≤ k := by exact_mod_cast hk
        push_cast
        linarith
      have hab : (L.a : ℝ) * L.b j μ ≤ L.a := by nlinarith
      nlinarith [neg_le_abs ((L.a : ℝ) * L.b j μ - ((2 * k + 1 : ℕ) : ℝ) * μ),
        mul_le_mul_of_nonneg_right hThreeLeOddCast hμ0.le]
  · have hlt : μ < 19 / 25 * (L.a : ℝ) := by
      have h := not_le.1 (show ¬ (0.76 * (L.a : ℝ) ≤ μ) from hhi)
      rwa [hDecimalEq] at h
    have hBHigh := hB.2 j μ hhi
    have hBZeroOddBound : (L.b j μ : ℝ) = 0 → ∀ e : ℕ, Odd e → μ - 3 * |(L.a : ℝ) * L.b j μ - e * μ| ≤ 0 := by
      intro hb e he
      rw [hb, mul_zero, zero_sub, abs_neg, abs_of_nonneg (by positivity)]
      have : (1 : ℝ) ≤ e := Nat.one_le_cast.2 he.pos
      nlinarith [mul_le_mul_of_nonneg_right this hμ0.le]
    by_cases affine_height_le_projection_add_const : ∃ e ∈ oddMultiples (L.a : ℝ) L.lo, μ ∈ nearMultipleSet (L.a : ℝ) B e
    · obtain ⟨e, hEMem, hELowSpec⟩ := affine_height_le_projection_add_const
      have hMuMemB : μ ∈ B := hELowSpec.1.1
      have hAbsASubEMuLtThird : |(L.a : ℝ) - e * μ| < μ / 3 := hELowSpec.2
      have hESumSqLe : ∑ i : Fin (r + 1), (oddResonanceTable r L.a L.c L.weightDepth B e i j μ : ℝ) ^ 2 ≤
          ∑ e ∈ oddMultiples (L.a : ℝ) L.lo, ∑ i : Fin (r + 1), (oddResonanceTable r L.a L.c L.weightDepth B e i j μ : ℝ) ^ 2 :=
        Finset.single_le_sum (f := fun e => ∑ i : Fin (r + 1), (oddResonanceTable r L.a L.c L.weightDepth B e i j μ : ℝ) ^ 2)
          (fun e _ => Finset.sum_nonneg fun i _ => sq_nonneg _) hEMem
      by_cases hj : j < L.weightDepth
      · have hb : L.b j μ = 1 := by rw [hBHigh]; exact if_pos ⟨hj, hMuMemB⟩
        have hCoeBEqOne2 : (L.b j μ : ℝ) = 1 := by rw [hb, NNReal.coe_one]
        have hGapNonneg : 0 ≤ multipleTentWeight L.a e μ := by
          unfold multipleTentWeight
          exact le_max_left _ _
        have hGapLe4 : multipleTentWeight L.a e μ ≤ μ := by
          unfold multipleTentWeight
          exact max_le hμ0.le (by linarith [abs_nonneg ((L.a : ℝ) - e * μ)])
        have hESumSqEq : ∑ i : Fin (r + 1), (oddResonanceTable r L.a L.c L.weightDepth B e i j μ : ℝ) ^ 2 =
            multipleTentWeight L.a e μ ^ 2 * ∑ i : Fin (r + 1), rho2 r i ^ 2 +
              (r + 1) * (3 * (L.a : ℝ) * ((L.c j μ : ℝ) + r / 2)) ^ 2 := by
          simp only [oddResonanceTable, Set.indicator_of_mem hELowSpec, if_pos hj]
          exact sum_toNNReal_affine_sq_eq r hGapNonneg (by nlinarith [mul_le_mul_of_nonneg_right hGapLe4 hr0,
                                 mul_le_mul_of_nonneg_right (by linarith : μ ≤ 3 * (L.a : ℝ)) hr0, mul_nonneg ha0.le hc0])
        have hA : 3 * (L.a : ℝ) * ((L.c j μ : ℝ) + r * (L.b j μ : ℝ) / 2) =
            3 * (L.a : ℝ) * ((L.c j μ : ℝ) + r / 2) := by
          rw [hCoeBEqOne2, mul_one]
        rw [hA]
        refine sq_mul_add_le_of_le_max hg0 hGapNonneg (hEPrimeSpec.trans (max_le_max le_rfl ?_)) hSumSqNonneg hRE (by linarith)
        rw [hCoeBEqOne2, mul_one]
        by_cases hee : e' = e
        · subst hee
          unfold multipleTentWeight
          exact le_max_right _ _
        · refine le_trans ?_ hGapNonneg
          rcases abs_lt.1 hAbsASubEMuLtThird with ⟨hc1, hLtUpper⟩
          rcases Nat.lt_or_gt_of_ne hee with h | h
          · have hc : (e' : ℝ) + 1 ≤ e := by exact_mod_cast h
            have := mul_le_mul_of_nonneg_right hc hμ0.le
            linarith [le_abs_self ((L.a : ℝ) - e' * μ)]
          · have hc : (e : ℝ) + 1 ≤ e' := by exact_mod_cast h
            have := mul_le_mul_of_nonneg_right hc hμ0.le
            linarith [neg_le_abs ((L.a : ℝ) - e' * μ)]
      · have hbz : (L.b j μ : ℝ) = 0 := by
          rw [congrFun (L.bBounded.2.2.2 j (not_lt.1 hj)) μ, Pi.zero_apply, NNReal.coe_zero]
        have hcz : (L.c j μ : ℝ) = 0 := by
          rw [congrFun (L.cBounded.2.2.2 j (not_lt.1 hj)) μ, Pi.zero_apply, NNReal.coe_zero]
        have hANonneg3 : 3 * (L.a : ℝ) * ((L.c j μ : ℝ) + r * (L.b j μ : ℝ) / 2) = 0 := by
          rw [hbz, hcz]
          ring
        refine sq_mul_add_le_of_le_max hg0 le_rfl (hEPrimeSpec.trans (max_le_max le_rfl (hBZeroOddBound hbz e' hEPrimeOdd))) hSumSqNonneg hRE ?_
        rw [hANonneg3]
        linarith
    ·
      have hMuMemResidual : μ ∈ remainderRange (L.a : ℝ) L.lo B := by
        intro hmem
        rcases hmem with h | h
        · exact hhi h
        · obtain ⟨e, he, hm⟩ := Set.mem_iUnion₂.1 h
          exact affine_height_le_projection_add_const ⟨e, he, hm⟩
      have hANonneg3 : 0 ≤ 3 * (L.a : ℝ) * ((L.c j μ : ℝ) + r * (L.b j μ : ℝ) / 2) := by positivity
      have hResidualSumSqEq : ∑ i : Fin (r + 1), (remainderTable r L.a L.lo L.b L.c B i j μ : ℝ) ^ 2 =
          (r + 1) * (3 * (L.a : ℝ) * ((L.c j μ : ℝ) + r * (L.b j μ : ℝ) / 2)) ^ 2 := by
        simp only [remainderTable, Set.indicator_of_mem hMuMemResidual, Real.coe_toNNReal _ hANonneg3, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring
      have hEPrimeErrorNonpos : μ - 3 * |(L.a : ℝ) * L.b j μ - e' * μ| ≤ 0 := by
        by_contra hpos
        push_neg at hpos
        by_cases hbz : (L.b j μ : ℝ) = 0
        · exact absurd (hBZeroOddBound hbz e' hEPrimeOdd) (not_le.2 hpos)
        · have hBNeZero : L.b j μ ≠ 0 := fun h => hbz (by rw [h, NNReal.coe_zero])
          have hJLtCutoffAndMuMem : j < L.weightDepth ∧ μ ∈ B := by
            by_contra hc
            rw [if_neg hc] at hBHigh
            exact hBNeZero hBHigh
          have hCoeBEqOne : (L.b j μ : ℝ) = 1 := by rw [hBHigh, if_pos hJLtCutoffAndMuMem, NNReal.coe_one]
          have hlo := (L.bSupport j μ hBNeZero).1
          rw [hCoeBEqOne, mul_one] at hpos
          have hAbsASubEPrimeMuLtThird : |(L.a : ℝ) - e' * μ| < μ / 3 := by linarith
          have hmem : μ ∈ nearMultipleSet (L.a : ℝ) B e' := ⟨⟨hJLtCutoffAndMuMem.2, hhi⟩, hAbsASubEPrimeMuLtThird⟩
          have hEPrimeMem : e' ∈ oddMultiples (L.a : ℝ) L.lo := by
            refine Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.le_floor ?_)), hEPrimeOdd⟩
            have hTwoLeLo : (2 : ℝ) ≤ L.lo := L.twoLeLo
            have he1 : (1 : ℝ) ≤ e' := Nat.one_le_cast.2 hEPrimeOdd.pos
            rcases abs_lt.1 hAbsASubEPrimeMuLtThird with ⟨hc1, hLtUpper⟩
            rw [le_div_iff₀ (by linarith)]
            linarith [mul_le_mul_of_nonneg_left hlo.le (by linarith : (0 : ℝ) ≤ e'),
              mul_le_mul_of_nonneg_right he1 hμ0.le]
          exact affine_height_le_projection_add_const ⟨e', hEPrimeMem, hmem⟩
      exact sq_mul_add_le_of_le_max hg0 le_rfl (hEPrimeSpec.trans (max_le_max le_rfl hEPrimeErrorNonpos)) hSumSqNonneg hRE (by linarith)

theorem integrable_sq2 {t : ProfileFamily r} (ht : IsDecreasingTable n t) (i : Fin (r + 1)) (j : ℕ) :
    Integrable (fun μ => (t i j μ : ℝ) ^ 2) ((logMeasure p).restrict (admissibleWindow p)) := by
  haveI : IsFiniteMeasure (logMeasure p) := ZeroEstimates.WeightSum.isFiniteMeasure_logMeasure
  obtain ⟨hm, ⟨C, hC⟩, -, -⟩ := ht i
  refine Integrable.of_bound (((hm j).coe_nnreal_real.pow_const 2).aestronglyMeasurable) ((C : ℝ) ^ 2)
    (Filter.Eventually.of_forall fun μ => ?_)
  have h0 : (0 : ℝ) ≤ t i j μ := NNReal.coe_nonneg _
  have h1 : (t i j μ : ℝ) ≤ C := by exact_mod_cast hC j μ
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  nlinarith

end ZetaTheory.LayerDecomposition.PointwiseEnergyBounds
