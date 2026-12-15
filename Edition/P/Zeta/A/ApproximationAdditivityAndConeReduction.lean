/- Reading edition
Shows path approximations add under the cone sum with controlled parameters, and that for
most good primes the reduction of a sum of families is close to the sum of cone images.
-/

module

public import P.Zeta.P.PairedResidueBoxTransformations
public import P.ZeroEstimates.R.ReducedSupportFiberComparison
public import P.ZeroEstimates.R.RationalBoxSumApproximation
public import P.ZeroEstimates.R.RationalApproximantToleranceEnlargement

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.WeightedStepFiberCompatibility.Approximation15

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate

variable {w : ZeroEstimates.Setup2}

theorem pathApprox_add (ω : PrimeWeights2) {x y : w.A.M.F} {R R' B B' e e' S : ℝ} (hS : 100 ≤ S) (hR : R ≤ S)
    (hR' : R' ≤ S) (hB : B ≤ S) (hB' : B' ≤ S) (hΛ : S ^ 10 ≤ ω.Λ) (hx : w.PathApproximation x R B e)
    (hy : w.PathApproximation y R' B' e') :
    w.PathApproximation (x ⊞₂ y) (R + R' + 1 / S) (B + B' + 10 ^ 4 * (R + R' + 1) * Real.log S) (e + e' + 1 / S) := by
  obtain ⟨u, hu, hdu⟩ := hx
  obtain ⟨v, hv, hVSpec⟩ := hy
  have hS0 : 0 < S := by linarith
  obtain ⟨z, hz, hZApprox, -⟩ := exists_rat_box_sum_approx w.additionLawsExistIff ω hS le_rfl (by rw [div_le_one hS0]; linarith)
    hR hR' hB hB' hΛ hu hv
  refine ⟨z, hz, ?_⟩
  calc dist z (x ⊞₂ y) ≤ dist z (u ⊞₂ v) + dist (u ⊞₂ v) (x ⊞₂ y) := dist_triangle _ _ _
    _ ≤ 1 / S + (dist u x + dist v y) := add_le_add hZApprox (dist_box_eq_of_compatible _ _ _ _)
    _ ≤ e + e' + 1 / S := by linarith

private theorem error_bound_le_half_inv2 {T : ℝ} (hT : 100 ≤ T) : hKBound6 (2 * (3 * (T ^ 4)⁻¹)) T ≤ T⁻¹ / 2 := by
  have hTPos4 : 0 < T := by linarith
  unfold hKBound6
  have r : (2 * (3 * (T ^ 4)⁻¹)) ^ ((3 : ℝ) / 4) ≤ 6 * (T ^ 3)⁻¹ := by
    rw [show 2 * (3 * (T ^ 4)⁻¹) = 6 * (T ^ 4)⁻¹ by ring, Real.mul_rpow (by norm_num) (by positivity)]
    have e1 : (6 : ℝ) ^ ((3 : ℝ) / 4) ≤ 6 := by
      calc (6 : ℝ) ^ ((3 : ℝ) / 4) ≤ 6 ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 6 := Real.rpow_one 6
    have e2 : ((T ^ 4)⁻¹) ^ ((3 : ℝ) / 4) = (T ^ 3)⁻¹ := by
      rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast T 4, ← Real.rpow_mul hTPos4.le]
      norm_num
    rw [e2]; exact mul_le_mul_of_nonneg_right e1 (by positivity)
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have hInvFourthMulTEq : 2 * (3 * (T ^ 4)⁻¹) * T = 6 * (T ^ 3)⁻¹ := by field_simp; ring
  have hHalfInvSqEq : (T⁻¹ / 2) ^ 2 = (T ^ 3)⁻¹ * (T / 4) := by field_simp; ring
  rw [hInvFourthMulTEq, hHalfInvSqEq]
  have h3 : 0 < (T ^ 3)⁻¹ := by positivity
  have h4 := mul_le_mul_of_nonneg_left (show (24 : ℝ) ≤ T / 4 by linarith) h3.le
  linarith

theorem most_primes_cone_sum_close {sc : InfiniteDepthScaling} (he : sc.e ≤ (sc.T ^ 2)⁻¹) {modulusA monomialFamily : ℕ} [NeZero modulusA] [NeZero monomialFamily]
    {a c : ℕ → ℝ → ℝ≥0} (hAVanishing : w.VanishingWeights sc modulusA a) (hCVanishing : w.VanishingWeights sc monomialFamily c) {B : SampleDomain → ZMod modulusA} {V : SampleDomain → ZMod monomialFamily}
    (hB : Uniform2 B) (hV : Uniform2 V) :
    sc.ω.ForMostGoodPrimes (3 / sc.T) fun P =>
      ∀ E F : SampleDomain → ZMod ((P : ℕ) ^ sc.n), Uniform2 E → Uniform2 F →
        prob (fun o => E o ≠ project2 _ (lift2 B) o) ≤ 3 * (sc.T ^ 4)⁻¹ →
        prob (fun o => F o ≠ project2 _ (lift2 V) o) ≤ 3 * (sc.T ^ 4)⁻¹ →
        dist (w.A.restrictValue P (hAVanishing.Y B ⊞₂ hCVanishing.Y V)) (w.cone2 P sc.n a E ⊞₂ w.cone2 P sc.n c F) ≤ 5 / sc.T := by
  classical
  have hT := sc.hundred_le_T
  have hTPos4 : 0 < sc.T := by linarith
  have he0 := sc.tPowInvPos
  have hG : sc.T ≤ sc.G := sc.threshold_le_half
  have hTi : sc.T⁻¹ ≤ 1 / 100 := by rw [one_div]; exact inv_anti₀ (by norm_num) hT
  have hInvTPos : 0 < sc.T⁻¹ := by positivity
  have he1 : sc.e ≤ sc.T⁻¹ / 100 := by
    have : (sc.T ^ 2)⁻¹ = sc.T⁻¹ * sc.T⁻¹ := by rw [sq, mul_inv]
    rw [this] at he
    nlinarith
  have hτ' : sc.τ ≤ 3 * (sc.T ^ 4)⁻¹ := by
    have h0 : 0 ≤ sc.e / sc.T := by positivity
    have h1 : sc.e / sc.T ≤ sc.T⁻¹ := by
      rw [div_le_iff₀ hTPos4]
      have : sc.T⁻¹ * sc.T = 1 := inv_mul_cancel₀ hTPos4.ne'
      nlinarith
    have h2 := pow_le_pow_left₀ h0 h1 4
    have h3 : (0 : ℝ) ≤ (sc.T ^ 4)⁻¹ := by positivity
    rw [← inv_pow] at h3 ⊢
    linarith [sc.tauBound2]
  have hτ2 : 2 * (3 * (sc.T ^ 4)⁻¹) ≤ 1 := by
    have : (sc.T ^ 4)⁻¹ ≤ sc.T⁻¹ := by
      rw [← inv_pow]; exact pow_le_of_le_one hInvTPos.le (by linarith) (by norm_num)
    linarith
  have hP0 : ∀ P ∈ sc.ω.S, (0 : ℝ) < ((P : ℕ) : ℝ) := fun P _ => by exact_mod_cast P.prop.pos
  have hPrimePowLeYPow : ∀ P ∈ sc.ω.S, ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := fun P hP =>
    pow_le_pow_left₀ (hP0 P hP).le (sc.bounded2 P hP).2 _
  have hq : ∀ (Q : ℕ) [NeZero Q], 10 * sc.Y ^ sc.n ≤ sc.τ * Q →
      ∀ P ∈ sc.ω.S, ((P : ℕ) : ℝ) ^ sc.n / Q ≤ sc.τ := by
    intro Q _ hQ P hP
    have hQPos : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
    rw [div_le_iff₀ hQPos]
    have := hPrimePowLeYPow P hP
    have : (0 : ℝ) ≤ ((P : ℕ) : ℝ) ^ sc.n := by have := hP0 P hP; positivity
    linarith
  have hh : ∀ P ∈ sc.ω.S, (sc.n : ℝ) * Real.log P ≤ sc.T := by
    intro P hP
    have h1 : Real.log ((P : ℕ) : ℝ) ≤ Real.log sc.Y := Real.log_le_log (hP0 P hP) (sc.bounded2 P hP).2
    have h2 : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
    calc (sc.n : ℝ) * Real.log P ≤ sc.n * Real.log sc.Y := mul_le_mul_of_nonneg_left h1 h2
      _ ≤ sc.T := sc.depthBound2
  obtain ⟨leftRadiusData, hLeftRadius⟩ := Setup2.RationalApproximantFamily.of_radius_le w hAVanishing.toRationalApproximantFamily hAVanishing.toBoundedStep hAVanishing.le_one hτ' hτ2 (hq modulusA hAVanishing.hat) hh
  obtain ⟨rightRadiusData, hRightRadius⟩ := Setup2.RationalApproximantFamily.of_radius_le w hCVanishing.toRationalApproximantFamily hCVanishing.toBoundedStep hCVanishing.le_one hτ' hτ2 (hq monomialFamily hCVanishing.hat) hh
  have hMulX := leftRadiusData.names B hB
  have hSmooth := rightRadiusData.names V hV
  rw [hLeftRadius] at hMulX
  rw [hRightRadius] at hSmooth
  obtain ⟨yx, hyx, hdx⟩ := hAVanishing.approx B hB
  obtain ⟨hYApprox, hYY, hdy⟩ := hCVanishing.approx V hV
  set S := sc.G * sc.T ^ 2 with hSEq3
  have hHundredTLeTSq : 100 * sc.T ≤ sc.T ^ 2 := by nlinarith
  have hGNonneg : 0 ≤ sc.G := by linarith
  have hGHundredTLeS : sc.G * (100 * sc.T) ≤ S := mul_le_mul_of_nonneg_left hHundredTLeTSq hGNonneg
  have hS1 : 100 * sc.T ≤ S := by nlinarith
  have hS : 100 ≤ S := by nlinarith
  have hS0 : 0 < S := by linarith
  have hGLeS : sc.G ≤ S := by nlinarith
  have hΛ : S ^ 10 ≤ sc.ω.Λ := by
    have h1 : S ≤ sc.G / sc.e := by
      rw [le_div_iff₀ he0, hSEq3]
      have : sc.e * sc.T ^ 2 ≤ 1 := by
        have h := mul_le_mul_of_nonneg_right he (by positivity : (0 : ℝ) ≤ sc.T ^ 2)
        rwa [inv_mul_cancel₀ (by positivity)] at h
      nlinarith
    have h2 : S ^ 10 ≤ (sc.G / sc.e) ^ 10 := pow_le_pow_left₀ hS0.le h1 10
    have h3 : (sc.G / sc.e) ^ 10 ≤ (sc.G / sc.e) ^ 20 :=
      pow_le_pow_right₀ (by linarith) (by norm_num)
    linarith [sc.lambdaLe]
  have hδ1 : 1 / S ≤ 1 := by rw [div_le_one hS0]; linarith
  obtain ⟨z, -, hz, hZSpec⟩ := exists_rat_box_sum_approx w.additionLawsExistIff sc.ω hS le_rfl hδ1 hGLeS hGLeS hGLeS hGLeS hΛ hyx hYY
  have hδ : 1 / S ≤ sc.T⁻¹ / 100 := by
    rw [div_le_iff₀ hS0]
    have : sc.T⁻¹ * sc.T = 1 := inv_mul_cancel₀ hTPos4.ne'
    nlinarith
  have hk := error_bound_le_half_inv2 hT
  have hGoodPrimesConj := PrimeWeights2.ForMostGoodPrimes.conj2 sc.ω (PrimeWeights2.ForMostGoodPrimes.conj2 sc.ω hMulX hSmooth) hZSpec
  refine PrimeWeights2.ForMostGoodPrimes.mono sc.ω hGoodPrimesConj ?_ ?_
  · rw [show (3 : ℝ) / sc.T = 3 * sc.T⁻¹ from div_eq_mul_inv _ _]; linarith
  rintro P - ⟨⟨hx, hy⟩, hCoordinateHeight, -⟩ E F hE hF hPair hEvalAux
  have hxE := hx E ⟨hE, hPair⟩
  have hYAtF := hy F ⟨hF, hEvalAux⟩
  have d1 : dist (w.A.restrictValue P (hAVanishing.Y B ⊞₂ hCVanishing.Y V)) (w.A.restrictValue P z) ≤ sc.e + sc.e + 1 / S := by
    refine (w.reduceFiltration_dist_le P _ _).trans ?_
    calc dist (hAVanishing.Y B ⊞₂ hCVanishing.Y V) z ≤ dist (hAVanishing.Y B ⊞₂ hCVanishing.Y V) (yx ⊞₂ hYApprox) + dist (yx ⊞₂ hYApprox) z :=
          dist_triangle _ _ _
      _ ≤ (dist (hAVanishing.Y B) yx + dist (hCVanishing.Y V) hYApprox) + 1 / S := by
          refine add_le_add (dist_box_eq_of_compatible _ _ _ _) ?_
          rw [dist_comm]; exact hz
      _ ≤ sc.e + sc.e + 1 / S := by rw [dist_comm (hAVanishing.Y B), dist_comm (hCVanishing.Y V)]; linarith
  have d3 : dist (w.A.restrictValue P yx ⊞₂ w.A.restrictValue P hYApprox) (w.A.restrictValue P (hAVanishing.Y B) ⊞₂ w.A.restrictValue P (hCVanishing.Y V)) ≤
      sc.e + sc.e :=
    (dist_box_eq_of_compatible _ _ _ _).trans (add_le_add ((w.reduceFiltration_dist_le P _ _).trans hdx) ((w.reduceFiltration_dist_le P _ _).trans hdy))
  have hConeSumDistLe : dist (w.A.restrictValue P (hAVanishing.Y B) ⊞₂ w.A.restrictValue P (hCVanishing.Y V)) (w.cone2 P sc.n a E ⊞₂ w.cone2 P sc.n c F) ≤
      (sc.e + 4 * hKBound6 (2 * (3 * (sc.T ^ 4)⁻¹)) sc.T) + (sc.e + 4 * hKBound6 (2 * (3 * (sc.T ^ 4)⁻¹)) sc.T) :=
    (dist_box_eq_of_compatible _ _ _ _).trans (add_le_add hxE hYAtF)
  have d := dist_triangle4 (w.A.restrictValue P (hAVanishing.Y B ⊞₂ hCVanishing.Y V)) (w.A.restrictValue P z)
    (w.A.restrictValue P yx ⊞₂ w.A.restrictValue P hYApprox) (w.cone2 P sc.n a E ⊞₂ w.cone2 P sc.n c F)
  have hSumTriangle := dist_triangle (w.A.restrictValue P yx ⊞₂ w.A.restrictValue P hYApprox)
    (w.A.restrictValue P (hAVanishing.Y B) ⊞₂ w.A.restrictValue P (hCVanishing.Y V)) (w.cone2 P sc.n a E ⊞₂ w.cone2 P sc.n c F)
  rw [show (5 : ℝ) / sc.T = 5 * sc.T⁻¹ from div_eq_mul_inv _ _]
  linarith

end ZetaTheory.WeightedStepFiberCompatibility.Approximation15
