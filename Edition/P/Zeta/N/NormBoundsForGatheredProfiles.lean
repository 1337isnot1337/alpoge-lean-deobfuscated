/- Reading edition
Bounds the self-energy of a bounded profile, proves a logarithmic inequality and a quartic
product estimate, and derives polynomial norm bounds for single and summed gathered
profiles.
-/

module

public import P.Zeta.L.LocalSequenceCoverStructure
public import P.Zeta.G.GatheredProfileGeometry
public import P.ZeroEstimates.L.LogarithmicEnergyOfGridProfiles
public import P.ZeroEstimates.B.BoxSumNormAndZeroProfilePairing
public import P.PrimeCoordinates.P.PartitionElementsAndEntropyGeometry
public import P.PrimeCoordinates.L.LocalEntropyAndDisagreementBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem shift_chain_of_integer_lifts (E : ZeroDensityData2 L) {m q : ℕ} {a : GaloisWeightFamily L} (h : E.SizeParams m a q) :
    ShiftChainCondition E.w E.sc E.depth6 E.B m a :=
  ⟨h.1, h.2.1, E.g, E.width_params_exist, E.hAdmit, h.2.2.2.1⟩

theorem self_energy_le (E : ZeroDensityData2 L) {m : ℕ} {a : GaloisWeightFamily L} (ha : GaloisWeightFamily.On2 E.g m a) :
    totalCrossEnergy m a a ≤ Fintype.card (L ≃ₐ[ℚ] L) * (m * (E.g.K * E.g.η)) := by
  unfold totalCrossEnergy
  calc ∑ τ, crossEnergy m (a τ) (a τ) ≤ ∑ automorphism2 : L ≃ₐ[ℚ] L, (m * (E.g.K * E.g.η) : ℝ) :=
        Finset.sum_le_sum fun τ _ => selfPairing_le (ha τ).2.1 (ha τ).2.2 (ha τ).1.1
    _ = Fintype.card (L ≃ₐ[ℚ] L) * (m * (E.g.K * E.g.η)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem log_five_lower : (8 / 5 : ℝ) ≤ Real.log 5 := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  by_contra hc
  push_neg at hc
  have h5 : (5 : ℝ) ^ 5 < Real.exp (8 / 5) ^ 5 := pow_lt_pow_left₀ hc (by norm_num) (by norm_num)
  have hExpPowEq : Real.exp (8 / 5) ^ 5 = Real.exp 1 ^ 8 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
  have he := Real.exp_one_lt_d9
  have h1 : Real.exp 1 ^ 8 < (2.7182818286 : ℝ) ^ 8 := pow_lt_pow_left₀ he (Real.exp_pos 1).le (by norm_num)
  have hFivePowLtDecimalPow : (5 : ℝ) ^ 5 < (2.7182818286 : ℝ) ^ 8 := lt_trans (hExpPowEq ▸ h5) h1
  norm_num at hFivePowLtDecimalPow

theorem mul_mul_add_one_le_sq {d : ℕ} {m x Z : ℝ} (hDataZ : 100 ≤ Z) (hd : (5 : ℝ) ^ d ≤ Z) (hx0 : 0 ≤ x)
    (hx : Real.exp x ≤ Z) (hm0 : 0 ≤ m) (hm : m ≤ Z) : (d : ℝ) * m * x + 1 ≤ Z ^ 2 := by
  have hZPos : 0 < Z := by linarith
  set t := Real.log Z with ht
  have hExpTEqZ : Real.exp t = Z := Real.exp_log hZPos
  have hxt : x ≤ t := (Real.le_log_iff_exp_le hZPos).mpr hx
  have hdt : (d : ℝ) * Real.log 5 ≤ t := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) hd
  have hFourLeT : 4 ≤ t := by
    rw [Real.le_log_iff_exp_le hZPos]
    have he := Real.exp_one_lt_d9
    have h1 : Real.exp 1 ^ 4 < (2.7182818286 : ℝ) ^ 4 := pow_lt_pow_left₀ he (Real.exp_pos 1).le (by norm_num)
    have h2 : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
    norm_num at h1
    linarith
  have h3 : t ^ 3 / 6 ≤ Z := by
    have := Real.pow_div_factorial_le_exp t (by linarith) 3
    rw [hExpTEqZ] at this
    simpa [Nat.factorial] using this
  have hFourTSqLeSixZ : t ^ 2 * 4 ≤ 6 * Z := by nlinarith
  have hTSqEstimate := log_five_lower
  have hDNonneg : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hdx : (d : ℝ) * x * (8 / 5) ≤ t ^ 2 := by
    have h1 : (d : ℝ) * (8 / 5) ≤ t := by nlinarith
    nlinarith
  have hSixteenDXLeFifteenZ : (d : ℝ) * x * 16 ≤ 15 * Z := by nlinarith
  have hMulNonneg2 : 0 ≤ (d : ℝ) * x := mul_nonneg hDNonneg hx0
  nlinarith

theorem norm_gather_sq_le : ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ (m q : ℕ) [NeZero q] (a : GaloisWeightFamily L) (X : SampleDomain → ResidueVector E.w.D q), E.SizeParams m a q → Uniform2 X →
      norm2 (E.ℛ.evalOrZero a q X) ^ 2 ≤ E.Z ^ 2 := by
  refine ⟨2, fun E hE m q _ a X hF hX => ?_⟩
  have hPowAux := shift_chain_of_integer_lifts E hF
  have hTwoLeExponent : 2 ≤ E.depth6 := hE.1
  have h1 := ZetaTheory.RealizationSystem.abs_gram_gather_sub_profile_gram_le E.ℛ (by omega) hTwoLeExponent hPowAux hPowAux hF.2.2.2.2 hX
  rw [MetricCone.inner_self] at h1
  have hAbsUpper := (abs_le.mp h1).2
  have hOneLeT : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.hundred_le_T
  have hEMulTSqLeOne : E.sc.e * E.sc.T ^ 2 ≤ 1 := by
    have he : E.sc.e ≤ (E.sc.T ^ E.depth6)⁻¹ := E.width_params_exist.1.1.1
    have hp : E.sc.T ^ 2 ≤ E.sc.T ^ E.depth6 := pow_le_pow_right₀ hOneLeT hTwoLeExponent
    have hpos : 0 < E.sc.T ^ E.depth6 := by positivity
    calc E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ E.depth6)⁻¹ * E.sc.T ^ E.depth6 :=
          mul_le_mul he hp (by positivity) (inv_nonneg.mpr hpos.le)
      _ = 1 := inv_mul_cancel₀ hpos.ne'
  have hg := self_energy_le E hF.2.2.2.1
  have hcard : Fintype.card (L ≃ₐ[ℚ] L) = Fintype.card E.w.D := by
    have h := IsGalois.card_aut_eq_finrank ℚ L
    rw [← Module.finrank_eq_card_basis E.w.b, ← h]
    try simp [Nat.card_eq_fintype_card]
  rw [hcard] at hg
  have hFiveLeP : (5 : ℝ) ≤ (E.p.1.P : ℕ) := by exact_mod_cast E.primeBound
  have hd : (5 : ℝ) ^ Fintype.card E.w.D ≤ E.Z :=
    le_trans (pow_le_pow_left₀ (by norm_num) hFiveLeP _) E.pow_le
  have hKEtaNonneg : 0 ≤ (E.g.K : ℝ) * E.g.η := mul_nonneg (Nat.cast_nonneg _) E.g.etaPos.le
  have hfin := mul_mul_add_one_le_sq E.hundred_le hd hKEtaNonneg E.scaled_bound_le (Nat.cast_nonneg m) hF.2.2.1
  nlinarith

theorem norm_sum_gather_le : ∀ κ : ℕ, ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ {ν : Type} [Fintype ν] [DecidableEq ν] (m : ℕ) (a : ν → GaloisWeightFamily L) (q : ν → ℕ) [∀ i, NeZero (q i)]
      (X : ∀ i, SampleDomain → ResidueVector E.w.D (q i)), (Fintype.card ν : ℝ) ≤ E.Z ^ κ → (∀ i, E.SizeParams m (a i) (q i)) →
      (∀ i, Uniform2 (X i)) → norm2 (E.combinedOutput a q X) ≤ E.Z ^ (κ + 1) := by
  intro κ
  obtain ⟨c, hc⟩ := norm_gather_sq_le (L := L)
  refine ⟨c, ?_⟩
  intro E hE ν _ _ m a q _ X hν hF hX
  have hZPos : 0 ≤ E.Z := by linarith [E.hundred_le]
  have hi : ∀ i, norm2 (E.ℛ.evalOrZero (a i) (q i) (X i)) ≤ E.Z := fun i =>
    (pow_le_pow_iff_left₀ (normOf_nonneg _) hZPos two_ne_zero).mp (hc E hE m (q i) (a i) (X i) (hF i) (hX i))
  calc norm2 (E.combinedOutput a q X) ≤ ∑ i, norm2 (E.ℛ.evalOrZero (a i) (q i) (X i)) :=
        ZeroEstimates.Field.Quantitative2.ZeroProfileEstimates.norm_finsetBoxSum_le E.w _ _
    _ ≤ ∑ _i : ν, E.Z := Finset.sum_le_sum fun i _ => hi i
    _ = Fintype.card ν * E.Z := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ E.Z ^ κ * E.Z := mul_le_mul_of_nonneg_right hν hZPos
    _ = E.Z ^ (κ + 1) := (pow_succ _ _).symm

theorem norm_partition_sq_eq_log_card (E : ZeroDensityData2 L) {Γ : Type} [Fintype Γ] (V : SampleDomain → Γ) (hV : Uniform2 V) :
    norm2 (partitionValue E.w.W V) ^ 2 = Real.log (Fintype.card Γ) := by
  rw [normFromZero_partitionElement_sq hV.1, Uniform2.H hV]

end ZetaTheory.ZeroDensityData2

end
