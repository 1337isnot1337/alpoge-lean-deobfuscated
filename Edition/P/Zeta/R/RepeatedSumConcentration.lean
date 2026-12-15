/- Reading edition
Bounds the moment generating function of box sums of rational points by exp(N s²c²),
deducing approximation input bounds for a family repeated N times with √N-scaled
parameters.
-/

module

public import P.Zeta.P.PathApproximationStability
public import P.Zeta.S.SaturatedFamilyApproximation
public import P.Zeta.R.ReplicationOfRationalApproximants
public import P.Zeta.E.ExponentialTailsAndFiltrationTruncation
public import P.Zeta.C.CenteredExponentialMomentBound
public import P.ZeroEstimates.R.RationalApproximationOfBoxSums
public import P.Auxiliary.B.BoxSumAndMonotoneReparametrization
public import P.Auxiliary.F.FiltrationDiscretizationEstimates
public import P.Auxiliary.J.JointMeasureTranslationAndIndicators
public import P.Auxiliary.F.FiltrationTruncationAndDiscretizationPart3

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {w : ZeroEstimates.Setup2}

namespace TransferCertificate

variable {Γ : Type} [Fintype Γ]

private theorem mgf_boxSum_le_exp {N : ℕ} {u : Fin N → w.A.M.F} {R D c s : ℝ} (hu : ∀ i, IsRat w.d (u i) R D)
    (hn : ∀ i, norm2 (u i) ≤ c)
    (hShift5 : ∫ t, Real.exp (s * t) ∂(coneSum Finset.univ u).extendedGroupLaw = ∏ i, ∫ t, Real.exp (s * t) ∂(u i).extendedGroupLaw)
    (hs : |s| * R ≤ 1) :
    ∫ t, Real.exp (s * t) ∂(coneSum Finset.univ u).extendedGroupLaw ≤ Real.exp (N * (s ^ 2 * c ^ 2)) := by
  have hm := mass_sub_eq_one w.A
  have hMgfBound : ∀ i, ∫ t, Real.exp (s * t) ∂(u i).extendedGroupLaw ≤ Real.exp (s ^ 2 * c ^ 2) := by
    intro i
    haveI := RationalReplication.is_probability_measure_of_mass_eq_one hm (u i)
    refine RationalReplication.integral_exp_le_exp_of_variance_bound (RationalReplication.ae_abs_le_of_bounded hm (hu i).range)
      (by rw [RationalReplication.integral_eq_firstMoment]; exact (hu i).mean) ?_ hs
    rw [← Filtration2.norm_sq_eq_integral_sq]
    exact pow_le_pow_left₀ (normOf_nonneg _) (hn i) 2
  rw [hShift5]
  calc ∏ i, ∫ t, Real.exp (s * t) ∂(u i).extendedGroupLaw ≤ ∏ _i : Fin N, Real.exp (s ^ 2 * c ^ 2) :=
        Finset.prod_le_prod₀ (fun i _ => integral_nonneg fun t => (Real.exp_pos _).le) fun i _ => hMgfBound i
    _ = Real.exp (N * (s ^ 2 * c ^ 2)) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]

set_option maxHeartbeats 800000 in
theorem approx_inputs_of_repeated_sum {S S₁ δ : ℝ} (hr : ApproxRegime S S₁ δ) {y : StructuralData w Γ} {R D o ν : ℝ} {N : ℕ}
    (hR : R ≤ S₁) (hN₁ : (N : ℝ) ≤ S₁) (hD : N * D ≤ S / 10 ^ 9) (h : HasUniformPathApproximation y R D o) (hν : familyNorm y ≤ ν)
    (hN : R ^ 2 ≤ N) (h1 : 1 ≤ ν + o) :
    HasUniformPathApproximation (StructuralData.stack fun _ : Fin N => y) (10 * Real.sqrt N * (ν + o + 1) * Real.log S₁)
      (N * D + S₁ ^ 5 * Real.log S) (Real.sqrt N * o + 1 / S₁) := by
  intro X₀ hXZero
  obtain ⟨X, hX, u, hu, hdu, hUnit, hrange, hIntegralZero, hdist, hShift5⟩ := RationalReplication.replicate2 h N X₀ hXZero
  refine approx_inputs_of_single _ X hX ?_ X₀ hXZero
  have hm := mass_sub_eq_one w.A
  have hS := hr.hHundredLe7
  have hS₁ := hr.hBase3
  have hrProp := hr.hScaleLe10
  have hRadiusBound3 := hr.hPowMulLe2
  have hS1Pos : 0 < S₁ := by linarith
  have hLogSNonneg : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
  have hLogS1Ge : 1 ≤ Real.log S₁ := by
    rw [Real.le_log_iff_exp_le hS1Pos]
    linarith [Real.exp_one_lt_d9]
  set B := coneSum Finset.univ u with hSumEq17
  set Y := (StructuralData.stack fun _ : Fin N => y).Y X
  rcases Nat.eq_zero_or_pos N with hNZero | hNPos
  ·
    subst hNZero
    have hB0 : B = 0 := by simp [hSumEq17, coneSum]
    refine ⟨B, ?_, ?_⟩
    · rw [hB0]
      exact (IsRat.topPath w.additionLawsExistIff).mono (by simp) (by simp; positivity)
    · have := hdist
      simp only [Nat.cast_zero, Real.sqrt_zero, zero_mul] at this ⊢
      have : (0 : ℝ) ≤ 1 / S₁ := by positivity
      linarith
  have hn1 : (1 : ℝ) ≤ N := by exact_mod_cast hNPos
  have hS1GeOne : 1 ≤ S₁ := by linarith
  have hSOneNe : S₁ ≠ 0 := hS1Pos.ne'
  have hNNeZero : (N : ℝ) ≠ 0 := by linarith
  have hSqrtGe : 1 ≤ Real.sqrt N := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt hn1
  have hSqrtSq : Real.sqrt N ^ 2 = N := Real.sq_sqrt (by linarith)
  have hRNonneg : 0 ≤ R := (hu ⟨0, hNPos⟩).range.radius_nonneg2 hm
  have hONonneg : 0 ≤ o := le_trans dist_nonneg (hdu ⟨0, hNPos⟩)
  have hRLeSqrt : R ≤ Real.sqrt N := le_trans (le_abs_self R) (Real.abs_le_sqrt hN)
  set c := ν + o with hc
  have hnc : ∀ i, norm2 (u i) ≤ c := fun i => by have := hUnit i; linarith
  have hc1 : 0 < c + 1 := by linarith
  have hpos : 0 < Real.sqrt N * (c + 1) := mul_pos (by linarith) hc1
  set s : ℝ := 1 / (Real.sqrt N * (c + 1)) with hScaleDef4
  have hs0 : 0 < s := by rw [hScaleDef4]; exact one_div_pos.2 hpos
  have hSRLe : s * R ≤ 1 := by
    rw [hScaleDef4, div_mul_eq_mul_div, one_mul, div_le_one hpos]
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ Real.sqrt N by linarith) (show (0 : ℝ) ≤ c by linarith)]
  have hK : (N : ℝ) * (s ^ 2 * c ^ 2) ≤ 1 := by
    have hNSSq : (N : ℝ) * s ^ 2 = 1 / (c + 1) ^ 2 := by
      have hC1NeZero : c + 1 ≠ 0 := hc1.ne'
      rw [hScaleDef4, div_pow, mul_pow, hSqrtSq]
      field_simp
    calc (N : ℝ) * (s ^ 2 * c ^ 2) = c ^ 2 * (N * s ^ 2) := by ring
      _ = c ^ 2 / (c + 1) ^ 2 := by rw [hNSSq]; ring
      _ ≤ 1 := by
        rw [div_le_one (by positivity)]
        nlinarith
  have hp := mgf_boxSum_le_exp hu hnc (hShift5 s) (by rw [abs_of_pos hs0]; exact hSRLe)
  have hq := mgf_boxSum_le_exp hu hnc (hShift5 (-s)) (by rw [abs_neg, abs_of_pos hs0]; exact hSRLe)
  rw [neg_sq] at hq
  set T : ℝ := 9 * Real.sqrt N * (c + 1) * Real.log S₁ with hTEq4
  have hProdGeOne : 1 ≤ Real.sqrt N * (c + 1) * Real.log S₁ :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hSqrtGe (by linarith)) hLogS1Ge
  have hTNonneg : 0 ≤ T := by rw [hTEq4]; linarith
  have hSTEq : s * T = 9 * Real.log S₁ := by
    rw [hScaleDef4, hTEq4, div_mul_eq_mul_div, one_mul, div_eq_iff hpos.ne']
    ring
  have hTruncBound := RationalReplication.dist_sq_truncate_le_of_exp_moments hm hrange hs0 hp hq T.toNNReal
  rw [Real.coe_toNNReal _ hTNonneg, hSTEq] at hTruncBound
  have hExpLogNine : Real.exp (9 * Real.log S₁) = S₁ ^ 9 := by
    rw [show (9 : ℝ) * Real.log S₁ = ((9 : ℕ) : ℝ) * Real.log S₁ by norm_num, Real.exp_nat_mul,
      Real.exp_log hS1Pos]
  have hExpLe : Real.exp (N * (s ^ 2 * c ^ 2)) ≤ 3 :=
    le_trans (Real.exp_le_exp.2 hK) (by linarith [Real.exp_one_lt_d9])
  have hNRLe : (N : ℝ) * R ≤ S₁ ^ 2 := by
    have := mul_le_mul hN₁ hR hRNonneg hS1Pos.le
    rw [sq]
    exact this
  have hNRNonneg : 0 ≤ (N : ℝ) * R := by positivity
  have hS1PowPos : 0 < S₁ ^ 9 := pow_pos hS1Pos 9
  set truncTime := T.toNNReal with hTPow2
  set ε := dist B (B.truncate2 truncTime) with hEpsDef
  have hε2 : ε ^ 2 ≤ 6 / S₁ ^ 5 := by
    rw [Real.exp_neg, hExpLogNine] at hTruncBound
    have hinv : 0 ≤ (S₁ ^ 9)⁻¹ := (inv_pos.2 hS1PowPos).le
    calc ε ^ 2 ≤ (N * R) ^ 2 * (2 * Real.exp (N * (s ^ 2 * c ^ 2)) * (S₁ ^ 9)⁻¹) := hTruncBound
      _ ≤ (S₁ ^ 2) ^ 2 * (2 * 3 * (S₁ ^ 9)⁻¹) := by
          apply mul_le_mul (pow_le_pow_left₀ hNRNonneg hNRLe 2) _ (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_right (by linarith) hinv
      _ = 6 / S₁ ^ 5 := by field_simp; ring
  have hε : ε ≤ 1 / (100 * S₁) := by
    have hInvNonneg : 0 ≤ 1 / (100 * S₁) := (one_div_pos.2 (by linarith)).le
    have hPowLe : 6 / S₁ ^ 5 ≤ (1 / (100 * S₁)) ^ 2 := by
      rw [div_pow, one_pow, div_le_div_iff₀ (pow_pos hS1Pos 5) (by positivity)]
      have h3 : (6 * 10 ^ 4 : ℝ) ≤ S₁ ^ 3 := by
        have := le_self_pow₀ hS1GeOne (show 3 ≠ 0 by norm_num)
        linarith
      have h5 : S₁ ^ 5 = S₁ ^ 3 * S₁ ^ 2 := by ring
      rw [h5]
      nlinarith [mul_le_mul_of_nonneg_right h3 (pow_pos hS1Pos 2).le]
    by_contra hlt
    push_neg at hlt
    have h₁ := mul_self_lt_mul_self hInvNonneg hlt
    rw [← pow_two, ← pow_two] at h₁
    linarith
  obtain ⟨ω, hω⟩ := hr.output
  have hΛ : S ^ 70 ≤ ω.Λ := le_trans (pow_le_pow_right₀ (by linarith) (by norm_num)) hω
  have hDLeS : D ≤ S := by
    rcases le_or_gt D 0 with hd | hd
    · linarith
    · have := mul_le_mul_of_nonneg_right hn1 hd.le
      linarith
  obtain ⟨v, hv, hvSpec, -⟩ := ZeroEstimates.exists_rational_finset_sum w.additionLawsExistIff ω hS (le_refl (1 / S))
    (by rw [div_le_one (by linarith)]; linarith) Finset.univ (by simp; linarith)
    (R := fun _ => R) (B := fun _ => D) (fun i _ => hu i) (fun _ _ => by linarith) (fun _ _ => hDLeS) hΛ
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hv
  have hz := IsRat.truncate2 w.additionLawsExistIff hv truncTime
  have d2 : dist (v.truncate2 truncTime) (B.truncate2 truncTime) ≤ 1 / S := by
    have := (Filtration2.lipschitz_truncate truncTime).dist_le_mul v B
    simp only [NNReal.coe_one, one_mul] at this
    linarith
  have hMomentAbs : |(v.truncate2 truncTime).mean2| ≤ 1 / S + ε := by
    have h₁ := Filtration2.abs_degree_sub_le_dist hm (v.truncate2 truncTime) B
    rw [hIntegralZero, sub_zero] at h₁
    have h₂ := dist_triangle (v.truncate2 truncTime) (B.truncate2 truncTime) B
    rw [dist_comm (B.truncate2 truncTime) B] at h₂
    linarith
  have d1 : dist (v.truncate2 truncTime).center2 (v.truncate2 truncTime) = |(v.truncate2 truncTime).mean2| := by
    rw [dist_comm]
    exact EffectiveMixedShimuraModelForm.FiltrationApproximation.dist_centered_eq_abs_first_moment hm _
  have hS1MulLe : 100 * S₁ ≤ S := by
    have h₁ : 100 * S₁ ≤ S₁ ^ 2 := by
      rw [sq]
      exact mul_le_mul_of_nonneg_right (by linarith) hS1Pos.le
    have h₂ : S₁ ^ 2 ≤ S₁ ^ 8 := pow_le_pow_right₀ hS1GeOne (by norm_num)
    linarith
  have hInvLe : 1 / S ≤ 1 / (100 * S₁) := one_div_le_one_div_of_le (by linarith) hS1MulLe
  have hInvLeDiv : 1 / (100 * S₁) ≤ 1 / S₁ / 100 := by rw [div_div, mul_comm]
  have hInvS1Le : 1 / S₁ ≤ 1 := by rw [div_le_one hS1Pos]; linarith
  refine ⟨(v.truncate2 truncTime).center2, hz.mono ?_ ?_, ?_⟩
  · rw [hTPow2, Real.coe_toNNReal _ hTNonneg, hTEq4]
    linarith
  · have hb : 2 * 10 ^ 5 * (N : ℝ) * (N * R + 1) ≤ S₁ ^ 5 := by
      have hNRProductLe : (N : ℝ) * (N * R) ≤ S₁ * S₁ ^ 2 := mul_le_mul hN₁ hNRLe hNRNonneg hS1Pos.le
      have hS1LeCube : S₁ ≤ S₁ ^ 3 := le_self_pow₀ hS1GeOne (by norm_num)
      have h₀ : S₁ * S₁ ^ 2 = S₁ ^ 3 := by ring
      have h₁ : (N : ℝ) * (N * R + 1) ≤ 2 * S₁ ^ 3 := by
        have h₈ : (N : ℝ) * (N * R + 1) = N * (N * R) + N := by ring
        linarith only [h₈, hNRProductLe, h₀, hS1LeCube, hN₁]
      have hS2 : (4 * 10 ^ 5 : ℝ) ≤ S₁ ^ 2 := by
        have h₉ := le_self_pow₀ hS1GeOne (show 2 ≠ 0 by norm_num)
        linarith only [h₉, hS₁]
      have h₅ : S₁ ^ 5 = S₁ ^ 2 * S₁ ^ 3 := by ring
      have h₆ := mul_le_mul_of_nonneg_right hS2 (pow_pos hS1Pos 3).le
      have h₇ : 2 * 10 ^ 5 * (N : ℝ) * (N * R + 1) = 2 * 10 ^ 5 * (N * (N * R + 1)) := by ring
      rw [h₇, h₅]
      nlinarith only [h₁, h₆, pow_pos hS1Pos 3]
    have h₁₀ := mul_le_mul_of_nonneg_right hb hLogSNonneg
    linarith only [h₁₀]
  · have h₃ := dist_triangle4 (v.truncate2 truncTime).center2 (v.truncate2 truncTime) (B.truncate2 truncTime) B
    have h₄ := dist_triangle (v.truncate2 truncTime).center2 B Y
    rw [dist_comm (B.truncate2 truncTime) B] at h₃
    linarith only [h₃, h₄, d1, d2, hMomentAbs, hε, hInvLe, hInvLeDiv, hdist, hEpsDef, (one_div_pos.2 hS1Pos).le]

end TransferCertificate

end ZetaTheory
