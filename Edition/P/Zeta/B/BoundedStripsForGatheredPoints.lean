/- Reading edition
Establishes bounded strip estimates for gathered points and low entropy partitions and
shows how the bounds behave under box addition and scaling by factors at most one.
-/

module

public import P.Zeta.D.DepthTruncatedScalesAndRealizations
public import P.Zeta.I.ImportedHeightTransferSites
public import P.PrimeCoordinates.F.FiltrationBoundsAndGaussianTruncation
public import P.Auxiliary.C.ConeMetricInnerProductLemmas
public import P.Zeta.G.GatheredPointResidueApproximation
public import P.Zeta.G.GatheredPointComponentEstimate
public import P.ZeroEstimates.C.ConeCombinationMomentAndDistanceLaws
public import P.ZeroEstimates.F.FiniteIntegerStepApproximationPart2
public import P.ZeroEstimates.C.CombinedGoodPointReductionBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.RealizationSystem
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : ZeroEstimates.Field.Quantitative2.Setup2 L} {sc : InfiniteDepthScaling} {c : ℕ} {B : ℝ}
  (R : RealizationSystem w sc c B)

theorem ceil_power_le_exp_decay_sq {u : ℝ} (hu : 3 ≤ u) :
    u ^ 4 * (2 * (⌈u⌉₊ : ℝ) * u / u ^ 4) ^ ⌈u⌉₊ ≤ (Real.exp (-u) * u ^ 6) ^ 2 := by
  set k := ⌈u⌉₊ with hk
  have hu0 : 0 < u := by linarith
  have hku : u ≤ k := Nat.le_ceil u
  have hCeilBound6 : (k : ℝ) < u + 1 := Nat.ceil_lt_add_one hu0.le
  have hExpTwoUpper : Real.exp 2 ≤ 7.39 := by
    have h1 := Real.exp_one_lt_d9
    have h2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h2]
    nlinarith [Real.exp_pos 1]
  have hExpTwoPos := Real.exp_pos 2
  set v := 2 * (k : ℝ) * u / u ^ 4 * Real.exp 2 with hWitness
  have hVNonneg : 0 ≤ v := by positivity
  have hvu : v * u ^ 2 = 2 * k * Real.exp 2 / u := by
    rw [hWitness]
    field_simp
  have hVMulUSqLeTwenty : v * u ^ 2 ≤ 20 := by
    rw [hvu, div_le_iff₀ hu0]
    nlinarith
  have hsplit : 2 * (k : ℝ) * u / u ^ 4 = v * Real.exp (-2) := by
    rw [hWitness, mul_assoc (2 * (k : ℝ) * u / u ^ 4), ← Real.exp_add]
    norm_num
  have hVPowLeUEighth : v ^ k ≤ u ^ 8 := by
    by_cases hTwentyLeUSq : 20 ≤ u ^ 2
    · have hv1 : v ≤ 1 := by nlinarith
      exact (pow_le_one₀ hVNonneg hv1).trans (one_le_pow₀ (by linarith))
    · push_neg at hTwentyLeUSq
      have hULeFive : u ≤ 5 := by nlinarith
      have hKLeFive : k ≤ 5 := Nat.ceil_le.2 (by exact_mod_cast hULeFive)
      have hTenPowNineLe : 0 ≤ u ^ 2 - 9 := by nlinarith
      have hVLeU : v ≤ u := by nlinarith [mul_nonneg hVNonneg hTenPowNineLe]
      exact (pow_le_pow_left₀ hVNonneg hVLeU k).trans (pow_le_pow_right₀ (by linarith) (by omega))
  have hExpNegTwoPowLe : Real.exp (-2) ^ k ≤ Real.exp (-2 * u) := by
    rw [← Real.exp_nat_mul]
    exact Real.exp_le_exp.2 (by nlinarith)
  have hrhs : (Real.exp (-u) * u ^ 6) ^ 2 = Real.exp (-2 * u) * u ^ 12 := by
    rw [mul_pow, ← Real.exp_nat_mul]
    ring_nf
  rw [hsplit, mul_pow, hrhs]
  have hVPowNonneg : 0 ≤ v ^ k := pow_nonneg hVNonneg k
  have he0 : 0 ≤ Real.exp (-2) ^ k := pow_nonneg (Real.exp_pos _).le k
  have huFourth : 0 ≤ u ^ 4 := by positivity
  calc u ^ 4 * (v ^ k * Real.exp (-2) ^ k) ≤ u ^ 4 * (u ^ 8 * Real.exp (-2 * u)) := by gcongr
    _ = Real.exp (-2 * u) * u ^ 12 := by ring

theorem bounded_strip_gather {m q : ℕ} [NeZero q] {a : GaloisWeightFamily L} (hc : 1 ≤ c) (ha : ShiftChainCondition w sc c B m a) (hq : IsAdmissibleExtension w sc m q)
    {X : SampleDomain → ResidueVector w.D q} (hX : Uniform2 X) (hm : (Fintype.card w.D : ℝ) * m * Real.log sc.Y ≤ sc.T ^ (1 / 4 : ℝ))
    (hTwoLeC4 : 2 ≤ c) :
    NearBoundedPoint w.toExt (√sc.T) ((sc.e + Real.exp (-(sc.T ^ (1 / 4 : ℝ)))) * sc.T ^ 2) (R.evalOrZero a q X) := by
  classical
  have hT := sc.hundred_le_T
  have hTPos4 : 0 < sc.T := by linarith
  have he0 := sc.tPowInvPos
  set u : ℝ := sc.T ^ (1 / 4 : ℝ) with hu
  have hu0 : 0 ≤ u := Real.rpow_nonneg hTPos4.le _
  have huFourth : u ^ 4 = sc.T := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hTPos4.le]
    norm_num
  have hu3 : 3 ≤ u := by
    by_contra hlt
    push_neg at hlt
    have h2 : u ^ 2 < 9 := by nlinarith
    have h4 : u ^ 4 < 81 := by nlinarith [sq_nonneg u]
    linarith
  obtain ⟨-, hIn, hn⟩ := GatheredPointApproximation.normalized_model_identities ha
  obtain ⟨-, -, hExistencePremise⟩ := GatheredPointApproximation.is_good_combined_point_gather_at R ha hq hX
  obtain ⟨P, hP, hQ⟩ := PrimeWeights2.ForMostGoodPrimes.exists _ hExistencePremise (by norm_num)
  rw [hn] at hQ
  have hSp : P ∈ w.SubFamily := hIn hP
  have h7 : 7 ≤ (P : ℕ) := sc.ω.primeGe P hP
  obtain ⟨E, hE⟩ := GatheredPointApproximation.prime_power_reduction_estimate hc ha hq hX P hP
  have hENondeg : Uniform2 (fun o i => E i o) := by convert hE.1
  have hd : dist (w.reduce2 P (R.evalOrZero a q X)) (w.toBase5.coneSum2 P m (fun i : Unit × (L ≃ₐ[ℚ] L) => a i.2) E) ≤ sc.e :=
    hQ E (ZeroEstimates.Field.Quantitative2.GoodPointAssembly.residueNear_mono w hE (show sc.τ / 4 ≤ sc.τ by linarith [sc.tauPos]))
  obtain ⟨-, -, g, -, -, hASpec⟩ := id ha
  have hst : ∀ i : Unit × (L ≃ₐ[ℚ] L), IsDecreasingProfile m (a i.2) := fun i => (hASpec i.2).1
  have hnm := w.toBase5.norm_cone_sum_le P h7 hst (ϱ := 1) (fun i μ _ => (hASpec i.2).2.2 0 μ) hENondeg
  have hcard : (Fintype.card (Unit × (L ≃ₐ[ℚ] L)) : ℝ) ≤ Fintype.card w.D := by
    have h := GatheredComponentEstimates.card_galois_le_card_index (w := w)
    rw [Finset.card_univ] at h
    rw [Fintype.card_prod, Fintype.card_unit, one_mul]
    exact_mod_cast h
  have hP1 : (1 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast P.prop.one_lt.le
  have hLogPNonneg : 0 ≤ Real.log ((P : ℕ) : ℝ) := Real.log_nonneg hP1
  have hLogPLeLogY : Real.log ((P : ℕ) : ℝ) ≤ Real.log sc.Y := Real.log_le_log (by linarith) (sc.bounded2 P hP).2
  have hsq : (Fintype.card (Unit × (L ≃ₐ[ℚ] L)) : ℝ) * m * Real.log ((P : ℕ) : ℝ) ≤ u :=
    le_trans (mul_le_mul (mul_le_mul_of_nonneg_right hcard (Nat.cast_nonneg m)) hLogPLeLogY hLogPNonneg (by positivity)) hm
  have hσ : norm2 (w.toBase5.coneSum2 P m (fun i : Unit × (L ≃ₐ[ℚ] L) => a i.2) E) ≤ √u := by
    refine hnm.trans ?_
    rw [NNReal.coe_one, one_mul]
    exact Real.sqrt_le_sqrt hsq
  have hsub : HasGaussianMoments (w.toBase5.coneSum2 P m (fun i : Unit × (L ≃ₐ[ℚ] L) => a i.2) E) := by
    rw [w.toBase5.cone_sum_eq_core_shift_increment P h7]
    exact ZeroEstimates.Field.Quantitative2.hasGaussianMoments_shiftIncrement _ fun k => Cone.gaussian_moment_bound (w.toBase5.sys P h7) hst hENondeg k
  set x := w.toBase5.coneSum2 P m (fun i : Unit × (L ≃ₐ[ℚ] L) => a i.2) E with hx
  set a0 : ℝ≥0 := ⟨√sc.T, Real.sqrt_nonneg _⟩ with haZeroDef
  have hACastEqSqrtT : (a0 : ℝ) = √sc.T := rfl
  have ha0 : 0 < a0 := by
    rw [← NNReal.coe_pos, hACastEqSqrtT]
    exact Real.sqrt_pos.2 hTPos4
  have hCeilBound6 : 1 ≤ ⌈u⌉₊ := Nat.lt_ceil.2 (by norm_num; linarith)
  have h1 := hsub.dist_truncate_eq hσ ha0 hCeilBound6
  rw [hACastEqSqrtT, Real.sq_sqrt hTPos4.le, Real.sq_sqrt hu0, ← huFourth] at h1
  have h2 := h1.trans (ceil_power_le_exp_decay_sq hu3)
  have hc0 : 0 ≤ Real.exp (-u) * u ^ 6 := by positivity
  have htail : dist x (x.truncate2 a0) ≤ Real.exp (-u) * u ^ 6 := by
    nlinarith [dist_nonneg (x := x) (y := x.truncate2 a0)]
  set y := R.evalOrZero a q X with hy
  have hTruncateDistEq : dist y (y.truncate2 a0) = dist (w.reduce2 P y) ((w.reduce2 P y).truncate2 a0) := by
    have h1 := Filtration2.dist_truncate_sq a0 y
    have h2 := Filtration2.dist_truncate_sq a0 (w.reduce2 P y)
    rw [w.law_reduceAtPrime_of_mem hSp] at h2
    have hsq : dist y (y.truncate2 a0) ^ 2 = dist (w.reduce2 P y) ((w.reduce2 P y).truncate2 a0) ^ 2 := by rw [h1, h2]
    have d1 := dist_nonneg (x := y) (y := y.truncate2 a0)
    have d2 := dist_nonneg (x := w.reduce2 P y) (y := (w.reduce2 P y).truncate2 a0)
    apply le_antisymm <;> nlinarith
  have hl : dist (x.truncate2 a0) ((w.reduce2 P y).truncate2 a0) ≤ sc.e := by
    have := (Filtration2.lipschitz_truncate a0).dist_le_mul x (w.reduce2 P y)
    rw [NNReal.coe_one, one_mul] at this
    exact this.trans ((dist_comm x (w.reduce2 P y)).trans_le hd)
  have hTruncateDistBound : dist y (y.truncate2 a0) ≤ 2 * sc.e + Real.exp (-u) * u ^ 6 := by
    rw [hTruncateDistEq]
    calc dist (w.reduce2 P y) ((w.reduce2 P y).truncate2 a0)
        ≤ dist (w.reduce2 P y) x + dist x (x.truncate2 a0) + dist (x.truncate2 a0) ((w.reduce2 P y).truncate2 a0) :=
          dist_triangle4 _ _ _ _
      _ ≤ sc.e + Real.exp (-u) * u ^ 6 + sc.e := by gcongr
      _ = 2 * sc.e + Real.exp (-u) * u ^ 6 := by ring
  refine ⟨y.truncate2 a0, isBoundedBy_truncate a0 y, hTruncateDistBound.trans ?_⟩
  rw [← huFourth]
  have hx0 : 0 ≤ Real.exp (-u) := (Real.exp_pos _).le
  have hOneLeUSixth : 1 ≤ u ^ 6 := one_le_pow₀ (by linarith)
  have hu2 : 9 ≤ u ^ 2 := by nlinarith
  have hNineUSixthLeUEighth : 9 * u ^ 6 ≤ u ^ 8 := by
    have h := mul_le_mul_of_nonneg_left hu2 (pow_nonneg hu0 6)
    linarith
  have hScaledSixthLeEighth : sc.e * (9 * u ^ 6) ≤ sc.e * u ^ 8 := mul_le_mul_of_nonneg_left hNineUSixthLeUEighth he0.le
  have hTenPowNineLe : sc.e * 1 ≤ sc.e * u ^ 6 := mul_le_mul_of_nonneg_left hOneLeUSixth he0.le
  have hExpUSixthLeExpUEighth : Real.exp (-u) * u ^ 6 ≤ Real.exp (-u) * u ^ 8 := mul_le_mul_of_nonneg_left (by linarith) hx0
  have hUFourthSq : (u ^ 4) ^ 2 = u ^ 8 := by ring
  rw [hUFourthSq]
  linarith

theorem bounded_strip_partition {Δ : Type} [Fintype Δ] {Z : SampleDomain → Δ} (hDataZ : Loc Z) (hH : H Z ≤ sc.T ^ (1 / 4 : ℝ))
    (he : Real.exp (-(sc.T ^ (1 / 4 : ℝ))) ≤ sc.e) :
    NearBoundedPoint w.toExt (√sc.T) (sc.e * sc.T ^ 2) (partitionValue w.W Z) := by
  have hT := sc.hundred_le_T
  have hTPos4 : 0 < sc.T := by linarith
  set u : ℝ := sc.T ^ (1 / 4 : ℝ) with hu
  have hu0 : 0 ≤ u := Real.rpow_nonneg hTPos4.le _
  have huFourth : u ^ 4 = sc.T := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hTPos4.le]
    norm_num
  have hu3 : 3 ≤ u := by
    by_contra hlt
    push_neg at hlt
    have h2 : u ^ 2 < 9 := by nlinarith
    have h4 : u ^ 4 < 81 := by nlinarith [sq_nonneg u]
    linarith
  have hWAux := normFromZero_partitionElement_sq (W := w.W) hDataZ
  have hσ : norm2 (partitionValue w.W Z) ≤ √u := by
    have h2 : norm2 (partitionValue w.W Z) ^ 2 ≤ u := by rw [hWAux]; exact hH
    exact (le_abs_self _).trans (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt h2)
  set a : ℝ≥0 := ⟨√sc.T, Real.sqrt_nonneg _⟩ with ha
  have hACastEqSqrtT : (a : ℝ) = √sc.T := rfl
  have ha0 : 0 < a := by
    rw [← NNReal.coe_pos, hACastEqSqrtT]
    exact Real.sqrt_pos.2 hTPos4
  have hCeilBound6 : 1 ≤ ⌈u⌉₊ := Nat.lt_ceil.2 (by norm_num; linarith)
  have h1 := (gaussian_moments_partitionElement (W := w.W) hDataZ).dist_truncate_eq hσ ha0 hCeilBound6
  rw [hACastEqSqrtT, Real.sq_sqrt hTPos4.le, Real.sq_sqrt hu0, ← huFourth] at h1
  have h2 := h1.trans (ceil_power_le_exp_decay_sq hu3)
  have hd := dist_nonneg (x := partitionValue w.W Z) (y := (partitionValue w.W Z).truncate2 a)
  have hc0 : 0 ≤ Real.exp (-u) * u ^ 6 := by positivity
  have hfin : Real.exp (-u) * u ^ 6 ≤ sc.e * sc.T ^ 2 := by
    rw [← huFourth]
    have hUSixthLeUEighth : u ^ 6 ≤ u ^ 8 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have hExpUSixthLeESixth : Real.exp (-u) * u ^ 6 ≤ sc.e * u ^ 6 := mul_le_mul_of_nonneg_right he (by positivity)
    have hScaledSixthLeEighth : sc.e * u ^ 6 ≤ sc.e * u ^ 8 := mul_le_mul_of_nonneg_left hUSixthLeUEighth sc.tPowInvPos.le
    have hsq : (u ^ 4) ^ 2 = u ^ 8 := by ring
    rw [hsq]
    linarith
  refine ⟨(partitionValue w.W Z).truncate2 a, isBoundedBy_truncate a _, ?_⟩
  nlinarith

theorem bounded_strip_box_add {ρ ρ' o o' : ℝ} {y z : w.W.M.F} (hy : NearBoundedPoint w.toExt ρ o y) (hz : NearBoundedPoint w.toExt ρ' o' z) :
    NearBoundedPoint w.toExt (ρ + ρ') (o + o') (y ⊞₂ z) := by
  obtain ⟨y', hYPrimeRat, hYPrimeSpec3⟩ := hy
  obtain ⟨z', hZPrimeMem, hZDistBound⟩ := hz
  exact ⟨y' ⊞₂ z', hYPrimeRat.box hZPrimeMem, (dist_box_eq_of_compatible y z y' z').trans (add_le_add hYPrimeSpec3 hZDistBound)⟩

theorem bounded_strip_smul_of_le_one {ρ o : ℝ} {y : w.W.M.F} {κ : ℝ≥0} (hκ : κ ≤ 1) (hy : NearBoundedPoint w.toExt ρ o y) :
    NearBoundedPoint w.toExt ρ o (κ • y) := by
  obtain ⟨y', hYPrimeRat, hYPrimeSpec3⟩ := hy
  have hm1 : mass2 (w.W.M.Sub Unit) = 1 := w.W.mass
  have hρ : 0 ≤ ρ := hYPrimeRat.radius_nonneg2 hm1
  refine ⟨κ • y', (hYPrimeRat.smul κ).mono ?_, ?_⟩
  · have hκ' : (κ : ℝ) ≤ 1 := by exact_mod_cast hκ
    nlinarith [κ.coe_nonneg]
  · rw [MetricCone.dist_smul_smul]
    have hκ' : (κ : ℝ) ≤ 1 := by exact_mod_cast hκ
    have hd := dist_nonneg (x := y) (y := y')
    nlinarith [κ.coe_nonneg]

end ZetaTheory.RealizationSystem
