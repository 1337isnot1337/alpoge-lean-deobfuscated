/- Reading edition
Combines valuation descent and compatibility of power series with field maps to establish
coefficient integrality under the stated auxiliary hypotheses away from 6p.
-/

module

public import P.Consequences.S.SpecialJAdaptedLiftIntegralityCriteria
public import P.Consequences.E.ExceptionalPrimeNormRatioUniqueness
public import P.Consequences.P.PowerSeriesIntegralityBySubstitution
public import P.Consequences.S.SpecialJFamiliesAndZeroCoordinateTorsion
public import P.Consequences.S.SpecialJTorsionEigenPoint

@[expose] public section

namespace ArithmeticResults

open StatementData IsDedekindDomain NumberField PowerSeries WeierstrassCurve
open scoped Classical

private lemma valuation_natCast_le_one4 {K : Type} [Field K] [NumberField K]
    (w : HeightOneSpectrum (𝓞 K)) (n : ℕ) : w.valuation K (n : K) ≤ 1 := by
  convert w.valuation_le_one (n : 𝓞 K) using 2
  simp

private lemma valuation_int_cast_le_one {K : Type} [Field K] [NumberField K]
    (w : HeightOneSpectrum (𝓞 K)) (n : ℤ) : w.valuation K (n : K) ≤ 1 := by
  convert w.valuation_le_one (n : 𝓞 K) using 2
  simp

private lemma one_le_valuation_of_mul_unit {K : Type} [Field K] [NumberField K]
    (w : HeightOneSpectrum (𝓞 K)) {x y : K} (hy : w.valuation K y ≤ 1)
    (h : w.valuation K (x * y) = 1) : 1 ≤ w.valuation K x := by
  rw [map_mul] at h
  calc (1 : _) = w.valuation K x * w.valuation K y := h.symm
    _ ≤ w.valuation K x * 1 := mul_le_mul' le_rfl hy
    _ = _ := mul_one _

private lemma valuation_le_one_of_quadratic {K : Type} [Field K] [NumberField K]
    (w : HeightOneSpectrum (𝓞 K)) {x c d : K} (hc : w.valuation K c ≤ 1)
    (hd : w.valuation K d ≤ 1) (h : x ^ 2 = c + d * x) : w.valuation K x ≤ 1 := by
  by_contra hlt
  push Not at hlt
  have h3 : w.valuation K (d * x) ≤ w.valuation K x := by
    rw [map_mul]
    calc w.valuation K d * w.valuation K x ≤ 1 * w.valuation K x := mul_le_mul' hd le_rfl
      _ = _ := one_mul _
  have hsq : w.valuation K x * w.valuation K x ≤ w.valuation K x * 1 := by
    rw [← map_mul, ← pow_two, h, mul_one]
    exact (Valuation.map_add _ _ _).trans (max_le (hc.trans hlt.le) h3)
  have hx0 : (0 : _) < w.valuation K x := lt_trans zero_lt_one hlt
  exact absurd (le_of_mul_le_mul_left hsq hx0) (not_le.mpr hlt)

private lemma valuation_le_one_of_extension {L L' : Type} [Field L] [NumberField L] [Field L']
    [NumberField L'] [Algebra L L'] (w : HeightOneSpectrum (𝓞 L))
    (w' : HeightOneSpectrum (𝓞 L')) {e : ℕ} (he : 0 < e)
    (hValPow11 : ∀ x : L, w'.valuation L' (algebraMap L L' x) = w.valuation L x ^ e) {x : L}
    (h : w'.valuation L' (algebraMap L L' x) ≤ 1) : w.valuation L x ≤ 1 := by
  rw [hValPow11] at h
  by_contra hlt
  push Not at hlt
  exact absurd h (not_le.mpr (one_lt_pow₀ hlt he.ne'))

private lemma valuation_int_linear_comb_le_one {K : Type} [Field K] [NumberField K]
    (w : HeightOneSpectrum (𝓞 K)) {θ : K} (hθ : w.valuation K θ ≤ 1) (c d : ℤ) :
    w.valuation K ((c : K) + d * θ) ≤ 1 := by
  refine (Valuation.map_add _ _ _).trans (max_le (valuation_int_cast_le_one w c) ?_)
  rw [map_mul]
  exact mul_le_one' (valuation_int_cast_le_one w d) hθ

private lemma aeval_ofPowerSeries {K : Type} [Field K] (S : K⟦X⟧) (P : Polynomial K) :
    Polynomial.aeval (HahnSeries.ofPowerSeries ℤ K S) P =
      HahnSeries.ofPowerSeries ℤ K (Polynomial.aeval S P) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n c =>
    simp only [Polynomial.aeval_monomial, map_mul, map_pow]
    congr 1

private lemma special_j_series_map {L L' : Type} [Field L] [Field L'] (f : L →+* L') {j₀ : ℤ} {u : L}
    {φ : L⟦X⟧} (h : IsNormalizedSchwarzianSolution (j₀ : L) u φ) : IsNormalizedSchwarzianSolution (j₀ : L') (f u) (PowerSeries.map f φ) := by
  obtain ⟨h0, h1, h2⟩ := h
  have hd : ∀ χ : L⟦X⟧, PowerSeries.map f (PowerSeries.derivative (R := L) χ) =
      PowerSeries.derivative (R := L') (PowerSeries.map f χ) := by
    intro χ
    ext n
    simp [PowerSeries.coeff_derivative, PowerSeries.coeff_map]
  refine ⟨?_, by rw [coeff_map, h1], ?_⟩
  · rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, h0,
      map_zero]
  rintro x y rfl rfl
  have := congrArg (PowerSeries.map f) (h2 _ _ rfl rfl)
  simp only [map_add, map_mul, map_sub, map_pow, map_ofNat, hd, PowerSeries.map_X,
    map_intCast] at this
  rw [show (C (j₀ : L') : L'⟦X⟧) = (j₀ : L'⟦X⟧) from map_intCast C j₀]
  exact this

private lemma special_j_multiplier_map {L L' : Type} [Field L] [Field L'] (f : L →+* L') {p : ℕ}
    {j₀ : ℤ} {u : L} (h : isSpecialJPrimeSlope p j₀ u) : isSpecialJPrimeSlope p j₀ (f u) := by
  obtain ⟨a, b, θ, h | h⟩ := h
  · refine ⟨a, b, f θ, Or.inl ⟨h.1, ?_, h.2.2.1, ?_⟩⟩
    · simpa using congrArg f h.2.1
    · simpa using congrArg f h.2.2.2
  · refine ⟨a, b, f θ, Or.inr ⟨h.1, ?_, h.2.2.1, ?_⟩⟩
    · simpa using congrArg f h.2.1
    · simpa using congrArg f h.2.2.2

theorem special_j_series_integral_of_aux : AdaptedLiftIntegralityOfLocalInputs := by
  intro hAAux hExistsEquiv hBaseChange12 hLocalEstimate18 hNormBound hTowerMono hExistsG2 hAI L _ _ w p j₀ u φ hp h5 hSixP hMult hAlong
  obtain ⟨a, b, θ, hShape⟩ := id hMult
  have hj : j₀ = 0 ∨ j₀ = 1728 := by
    rcases hShape with h | h
    · exact Or.inr h.1
    · exact Or.inl h.1
  have hp0 : (p : L) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hValSixLe : w.valuation L 6 ≤ 1 := by exact_mod_cast valuation_natCast_le_one4 w 6
  have hValSix2 : w.valuation L 6 = 1 :=
    le_antisymm hValSixLe (one_le_valuation_of_mul_unit w (valuation_natCast_le_one4 w p) hSixP)
  have hvp : w.valuation L (p : L) = 1 :=
    le_antisymm (valuation_natCast_le_one4 w p)
      (one_le_valuation_of_mul_unit w hValSixLe (by rwa [mul_comm] at hSixP))
  have hm1 : w.valuation L (-1) ≤ 1 := by simp
  have hValThetaLe : w.valuation L θ ≤ 1 := by
    rcases hShape with ⟨-, hθ, -⟩ | ⟨-, hθ, -⟩
    · exact valuation_le_one_of_quadratic w (d := 0) hm1 (by simp) (by linear_combination hθ)
    · exact valuation_le_one_of_quadratic w hm1 hm1 (by linear_combination hθ)
  have hu1 : w.valuation L u = 1 := by
    rcases hShape with ⟨-, hθ, hab, hu⟩ | ⟨-, hθ, hab, hu⟩
    · have hNormFactor2 : ((a : L) + b * θ) * ((a : L) - b * θ) = p := by
        have : ((a ^ 2 + b ^ 2 : ℤ) : L) = ((p : ℤ) : L) := by rw [hab]
        push_cast at this
        linear_combination this - (b : L) ^ 2 * hθ
      have hScaled16 : (p : L) ^ 2 * (u * ((a : L) - b * θ) ^ 4 - p ^ 2) = 0 := by
        linear_combination ((a : L) - b * θ) ^ 4 * hu + ((((a : L) + b * θ) ^ 3 *
          ((a : L) - b * θ) ^ 3) + (((a : L) + b * θ) ^ 2 * ((a : L) - b * θ) ^ 2) * p +
          (((a : L) + b * θ) * ((a : L) - b * θ)) * p ^ 2 + (p : L) ^ 3) * hNormFactor2
      have hMulAux11 : u * (((a : L) - b * θ) ^ 4 / p ^ 2) = 1 := by
        rcases mul_eq_zero.mp hScaled16 with h | h
        · exact absurd h (pow_ne_zero 2 hp0)
        · field_simp
          linear_combination h
      have hzb : w.valuation L ((a : L) - b * θ) ≤ 1 := by
        have := valuation_int_linear_comb_le_one w hValThetaLe a (-b)
        push_cast at this
        simpa [sub_eq_add_neg] using this
      have hValLe40 : w.valuation L (u * p ^ 2) ≤ 1 := by
        rw [hu, map_pow]
        exact pow_le_one' (valuation_int_linear_comb_le_one w hValThetaLe a b) 4
      refine le_antisymm ?_ (one_le_valuation_of_mul_unit w ?_ (by rw [hMulAux11, map_one]))
      · rwa [map_mul, map_pow, hvp, one_pow, mul_one] at hValLe40
      · rw [map_div₀, map_pow, map_pow, hvp, one_pow, div_one]
        exact pow_le_one' hzb 4
    · have hNormFactor2 : ((a : L) + b * θ) * ((a : L) - b - b * θ) = p := by
        have : ((a ^ 2 - a * b + b ^ 2 : ℤ) : L) = ((p : ℤ) : L) := by rw [hab]
        push_cast at this
        linear_combination this - (b : L) ^ 2 * hθ
      have hScaled16 : (p : L) ^ 3 * (u * ((a : L) - b - b * θ) ^ 6 - p ^ 3) = 0 := by
        linear_combination ((a : L) - b - b * θ) ^ 6 * hu + ((((a : L) + b * θ) *
          ((a : L) - b - b * θ)) ^ 5 + (((a : L) + b * θ) * ((a : L) - b - b * θ)) ^ 4 * p +
          (((a : L) + b * θ) * ((a : L) - b - b * θ)) ^ 3 * p ^ 2 +
          (((a : L) + b * θ) * ((a : L) - b - b * θ)) ^ 2 * p ^ 3 +
          (((a : L) + b * θ) * ((a : L) - b - b * θ)) * p ^ 4 + (p : L) ^ 5) * hNormFactor2
      have hMulAux11 : u * (((a : L) - b - b * θ) ^ 6 / p ^ 3) = 1 := by
        rcases mul_eq_zero.mp hScaled16 with h | h
        · exact absurd h (pow_ne_zero 3 hp0)
        · field_simp
          linear_combination h
      have hzb : w.valuation L ((a : L) - b - b * θ) ≤ 1 := by
        have := valuation_int_linear_comb_le_one w hValThetaLe (a - b) (-b)
        push_cast at this
        simpa [sub_eq_add_neg] using this
      have hValLe40 : w.valuation L (u * p ^ 3) ≤ 1 := by
        rw [hu, map_pow]
        exact pow_le_one' (valuation_int_linear_comb_le_one w hValThetaLe a b) 6
      refine le_antisymm ?_ (one_le_valuation_of_mul_unit w ?_ (by rw [hMulAux11, map_one]))
      · rwa [map_mul, map_pow, hvp, one_pow, mul_one] at hValLe40
      · rw [map_div₀, map_pow, map_pow, hvp, one_pow, div_one]
        exact pow_le_one' hzb 6
  have hu0 : u ≠ 0 := by
    rintro rfl
    simp at hu1
  have hThetaNeZero : θ ≠ 0 := by
    rintro rfl
    rcases hShape with ⟨-, hθ, -⟩ | ⟨-, hθ, -⟩ <;> norm_num at hθ
  obtain ⟨L', _, _, _, w', e, -, -, s, he0, hValPow11, -, -, hs, hSplit⟩ :=
    hBaseChange12 L (specialJFamily j₀ (0 : L)) w j₀ p (familyCurve_zero_discr_ne_zero_of_cm hj) hp hj
      (fun h => special_family_c4_ne_zero_at_1728 h) (fun h => special_family_c6_ne_zero_at_zero h) hValSix2
      (by rw [jInv_familyCurve_zero hj]; exact valuation_int_cast_le_one w j₀)
      (by rw [jInv_familyCurve_zero hj, sub_self, map_zero]; exact zero_lt_one)
  set f := algebraMap L L' with hf
  have hValSixP2 : w'.valuation L' (6 * p : L') = 1 := by
    have h := hValPow11 (6 * p)
    rwa [hSixP, one_pow, map_mul, map_ofNat, map_natCast] at h
  have hValSix : w'.valuation L' 6 = 1 := by
    have h := hValPow11 6
    rwa [hValSix2, one_pow, map_ofNat] at h
  have hSpecialCases : (j₀ = 1728 ∧ f θ ^ 2 + 1 = 0 ∧ a ^ 2 + b ^ 2 = p) ∨
      (j₀ = 0 ∧ f θ ^ 2 + f θ + 1 = 0 ∧ a ^ 2 - a * b + b ^ 2 = p) := by
    rcases hShape with ⟨h1, hθ, hab, -⟩ | ⟨h1, hθ, hab, -⟩
    · exact Or.inl ⟨h1, by simpa using congrArg f hθ, hab⟩
    · exact Or.inr ⟨h1, by simpa using congrArg f hθ, hab⟩
  have hThetaMapNe : f θ ≠ 0 := (map_ne_zero f).mpr hThetaNeZero
  have hScaleNeZero : (if j₀ = 1728 then f θ else f θ ^ 2) ≠ 0 := by
    split_ifs
    · exact hThetaMapNe
    · exact pow_ne_zero 2 hThetaMapNe
  obtain ⟨e₀, he₀⟩ := hExistsEquiv L' (specialJFamily j₀ (0 : L'))
    { u := Units.mk0 _ hScaleNeZero, r := 0, s := 0, t := 0 }
  have hIsoAux := special_family_root_of_unity_scaling (K := L') hj (Units.mk0 _ hScaleNeZero)
    (fun h => by
      rcases hSpecialCases with ⟨-, hθ, -⟩ | ⟨h', -, -⟩
      · simp only [Units.val_mk0, h, ↓reduceIte]
        linear_combination (f θ ^ 2 - 1) * hθ
      · omega)
    (fun h => by
      rcases hSpecialCases with ⟨h', -, -⟩ | ⟨-, hθ, -⟩
      · omega
      · simp only [Units.val_mk0, show j₀ ≠ 1728 by omega, ↓reduceIte]
        linear_combination
          (f θ ^ 10 - f θ ^ 9 + f θ ^ 7 - f θ ^ 6 + f θ ^ 4 - f θ ^ 3 + f θ - 1) * hθ)
  generalize hW' : ({ u := Units.mk0 _ hScaleNeZero, r := 0, s := 0, t := 0 } : VariableChange L') •
    specialJFamily j₀ (0 : L') = W' at e₀ he₀
  obtain rfl : W' = specialJFamily j₀ (0 : L') := hW'.symm.trans hIsoAux
  have hXRepMap : ∀ P, P ≠ 0 → (e₀ P).xRep 0 = specialJAutomorphismX j₀ (f θ) (P.xRep 0) := by
    intro P hP
    rw [he₀ P hP]
    simp only [Units.val_mk0, specialJAutomorphismX, add_zero]
    rcases hSpecialCases with ⟨h', hθ, -⟩ | ⟨h', hθ, -⟩
    · simp only [h', ↓reduceIte]
      linear_combination (P.xRep 0) * hθ
    · simp only [show j₀ ≠ 1728 by omega, ↓reduceIte]
      linear_combination (f θ ^ 2 - f θ) * (P.xRep 0) * hθ
  obtain ⟨P, hPs, hP0⟩ := Finset.exists_mem_ne (s := s) (by rw [hs]; nlinarith [hp.two_le])
    (0 : (specialJFamily j₀ (0 : L')).toAffine.Point)
  obtain ⟨a', b', l, Q, hprime, hLowerBound, hlp, hQEval, hQx⟩ :=
    exists_special_j_torsion_eigen_point hp h5 hSpecialCases e₀ hXRepMap (special_family_x_zero_torsion hj) P hP0 (hSplit P hPs)
  have hpQ : p • Q = 0 := by rw [← hQEval]; exact addOrderOf_nsmul_eq_zero Q
  have hMultXIntegral : ∀ i : ℕ, 0 < i → i < p → w'.valuation L' ((i • Q).xRep 0) ≤ 1 := by
    intro i hi hip
    have hiQNeZero : i • Q ≠ 0 := by
      intro h
      have := addOrderOf_dvd_of_nsmul_eq_zero h
      rw [hQEval] at this
      exact absurd (Nat.le_of_dvd hi this) (by omega)
    have hpi : p • (i • Q) = 0 := by rw [smul_smul, mul_comm, ← smul_smul, hpQ, smul_zero]
    exact (hLocalEstimate18 L' w' j₀ p s hj hp h5 hValSixP2 hs hSplit (i • Q) (i • Q) hpi hpi hiQNeZero).1
  obtain ⟨T, x, hTSpec, hx⟩ := hNormBound L' j₀ p Q hj hp h5 hQEval
  have hCoeffIntegral : ∀ k : ℕ, 0 < k → k < p → ∀ n, w'.valuation L' (coeff n (x k)) ≤ 1 :=
    fun k hk hkp => (hx k hk hkp).2.2 inferInstance w' hValSixP2 hMultXIntegral
  have hpOneLt : 1 < p := hp.one_lt
  obtain ⟨u', φ', hUnitEq, hParam9, hcong⟩ := hTowerMono L' p j₀ a' b' l (f θ) T (x 1) (x l) hp h5 hprime
    hTSpec (by simpa using (hx 1 one_pos hpOneLt).1) (hx l hLowerBound hlp).1
    (by rw [(hx l hLowerBound hlp).2.1, (hx 1 one_pos hpOneLt).2.1, one_smul]; exact hQx)
  obtain ⟨G, hG, hGSpec⟩ := hExistsG2 L' w' j₀ p T hj hp hValSix
    (fun k hk hkp => ⟨x k, (hx k hk hkp).1, hCoeffIntegral k hk hkp⟩)
  obtain ⟨U, hU, hUCoeff, hUSpec18⟩ := jInv_familyCurve_sub_expansion (K := L') hj
  have hValTwo3 : w'.valuation L' 2 = 1 := by
    refine le_antisymm (by exact_mod_cast valuation_natCast_le_one4 w' 2)
      (one_le_valuation_of_mul_unit w' (y := 3) (by exact_mod_cast valuation_natCast_le_one4 w' 3) ?_)
    norm_num [hValSix]
  have hVal1728_2 : w'.valuation L' 1728 = 1 := by
    rw [show (1728 : L') = 6 ^ 3 * 2 ^ 3 by norm_num, map_mul, map_pow, map_pow, hValSix, hValTwo3]
    norm_num
  have hConstCoeffVal : w'.valuation L' (constantCoeff U) = 1 := by
    rw [hUCoeff]
    split_ifs
    · exact hVal1728_2
    · rw [Valuation.map_neg]; exact hVal1728_2
  have hCoeffIntegral3 : ∀ n, w'.valuation L' (coeff n φ') ≤ 1 := by
    refine coeff_integral_of_trunc_substitution w' (k := if j₀ = 1728 then 2 else 3)
      (by split_ifs <;> norm_num) rfl
      (fun n => ?_) hConstCoeffVal (G := G - (j₀ : L'⟦X⟧)) (fun n => ?_) (fun μ => ?_)
    · obtain ⟨z, hz⟩ := hUSpec18 n
      rw [hz]
      exact valuation_int_cast_le_one w' z
    · rw [map_sub, ← map_intCast (C (R := L')) j₀, coeff_C]
      refine (Valuation.map_sub _ _ _).trans (max_le (hGSpec n) ?_)
      split_ifs
      · exact valuation_int_cast_le_one w' j₀
      · rw [map_zero]; exact zero_le
    · obtain ⟨g, hg⟩ := hcong μ
      rw [hG, hU] at hg
      have key : G - (j₀ : L'⟦X⟧) - Polynomial.aeval (X ^ (if j₀ = 1728 then 2 else 3) * U)
          (trunc μ φ') = (X ^ (if j₀ = 1728 then 2 else 3) * U) ^ μ * g := by
        apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
        rw [map_sub, map_sub, map_intCast, map_mul, map_pow, ← hg, aeval_ofPowerSeries]
      rw [key, mul_pow, ← pow_mul, mul_assoc]
      exact dvd_mul_right _ _
  have hfuNeZero : f u ≠ 0 := (map_ne_zero f).mpr hu0
  have hAlongMap : IsNormalizedSchwarzianSolution (j₀ : L') (f u) (PowerSeries.map f φ) := special_j_series_map f hAlong
  have huniq : ∀ (v : L') (χ₁ χ₂ : L'⟦X⟧), v ≠ 0 → IsNormalizedSchwarzianSolution (j₀ : L') v χ₁ →
      IsNormalizedSchwarzianSolution (j₀ : L') v χ₂ → χ₁ = χ₂ := by
    obtain ⟨P, -, hP⟩ := hAAux j₀ hj
    intro v χ₁ χ₂ hAgree h₁ h₂
    ext n
    rw [(hP L' v χ₁ hAgree).1 h₁ n, (hP L' v χ₂ hAgree).1 h₂ n]
  have hdesc : ∀ n, w'.valuation L' (coeff n (PowerSeries.map f φ)) ≤ 1 →
      w.valuation L (coeff n φ) ≤ 1 := by
    intro n h
    rw [coeff_map] at h
    exact valuation_le_one_of_extension w w' he0 hValPow11 h
  rcases exceptional_parameter_eq_or_inverse L' p j₀ (f u) u' hp (special_j_multiplier_map f hMult) hUnitEq with h | h
  · subst h
    intro n
    apply hdesc
    rw [huniq _ _ _ hfuNeZero hAlongMap hParam9]
    exact hCoeffIntegral3 n
  · have huNeZero : u' ≠ 0 := left_ne_zero_of_mul_eq_one h
    have hc0 : constantCoeff φ' = 0 := hParam9.1
    have hunit : IsUnit (coeff 1 φ') := by rw [hParam9.2.1]; exact huNeZero.isUnit
    have hψ : PowerSeries.subst φ' (φ'.substInvOfIsUnit hunit) = X :=
      PowerSeries.subst_substInvOfIsUnit_left φ' hc0 hunit
    have hSubstInv := hAI L' j₀ u' φ' _ hj huNeZero hParam9 (constantCoeff_substInvOfIsUnit _ _) hψ
    rw [inv_eq_of_mul_eq_one_right h] at hSubstInv
    intro n
    apply hdesc
    rw [huniq _ _ _ hfuNeZero hAlongMap hSubstInv]
    have huVal : w'.valuation L' u' = 1 := by
      rw [← inv_eq_of_mul_eq_one_left h, map_inv₀, hValPow11, hu1, one_pow, inv_one]
    refine coeff_integral_of_trunc_substitution w' one_pos (S := φ')
      (U := PowerSeries.mk fun n => coeff (n + 1) φ') ?_ (fun n => ?_) ?_ (G := X) (fun n => ?_)
      (fun μ => ?_) n
    · conv_lhs => rw [PowerSeries.eq_X_mul_shift_add_const φ']
      rw [hc0, map_zero, add_zero, pow_one]
    · rw [coeff_mk]
      exact hCoeffIntegral3 (n + 1)
    · rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk, zero_add, hParam9.2.1, huVal]
    · rw [coeff_X]
      split_ifs
      · rw [map_one]
      · rw [map_zero]; exact zero_le
    · rw [one_mul]
      exact pow_dvd_sub_aeval_trunc_of_subst hc0 hψ μ

end ArithmeticResults
