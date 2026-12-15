/- Reading edition
Compares valuations along exposed places, shows the generic fiber divisor is effective and
finds a matching budget element, then proves a lower bound for the intersection pairing
via mean log heights.
-/

import P.SurfaceInequalities.L.LocalDropStatementGraph
import P.SurfaceInequalities.V.ValuationComapAndCofiniteFacts

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly

open Module ValuedFunctionFields IntermediateField ExistsParameterWitness
open scoped NNReal Classical

namespace HeightPairingLowerBound

variable {L Ω K : Type} [Field L] [Field Ω] [Field K] [Algebra L Ω] [Algebra Ω K] {t : Ω}

theorem valuation_algebraMap_le {b : Valuation Ω ℝ≥0} {V : ValuationSubring K} (hb : IsUnitBounded b V) {a a' : Ω}
    (ha' : a' ≠ 0) (h : b a ≤ b a') :
    V.valuation (algebraMap Ω K a) ≤ V.valuation (algebraMap Ω K a') := by
  rw [valuation_le_iff_div_mem5 V (by simpa using ha'), ← map_div₀]
  exact hb _ (by rw [map_div₀]; exact div_le_one_of_le₀ h (by simp))

theorem exists_budget_generic_fiber [IsAlgClosed K] {b : Valuation Ω ℝ≥0} {V : ValuationSubring K} (hb : IsUnitBounded b V) :
    ∃ τ : Ω, τ ≠ 0 ∧ b τ = max 1 (b t) ∧ budget7.divisorValue (eval2 K t) V = V.valuation (algebraMap Ω K τ) := by
  have hs : (![1, algebraMap Ω K t] : Fin 2 → K) ≠ 0 := fun h => one_ne_zero (congrFun h 0)
  have e : budget7.divisorValue (eval2 K t) V = max (V.valuation 1) (V.valuation (algebraMap Ω K t)) := by
    rw [eval2, budget7.budget_closure_eq_sup hs]
    simp [Fin.univ_succ]
  by_cases ht : b t ≤ 1
  · refine ⟨1, one_ne_zero, by simp [ht], ?_⟩
    rw [e, max_eq_left]
    · simp
    · have h1 := valuation_algebraMap_le (K := K) hb one_ne_zero (a := t) (by simpa using ht)
      rwa [map_one] at h1
  · have hTNeZero : t ≠ 0 := by rintro rfl; simp at ht
    refine ⟨t, hTNeZero, (max_eq_right (not_le.1 ht).le).symm, ?_⟩
    rw [e, max_eq_right]
    have h1 := valuation_algebraMap_le          (K := K) hb hTNeZero (a := 1) (by simpa using (not_le.1 ht).le)
    rwa [map_one] at h1

theorem pow_le_of_log_nonneg {A C T : ℝ≥0} (hA : 0 < A) (hC : 0 < C) (hT : 1 ≤ T) (n p₁ p₂ : ℕ) (q : ℝ)
    (hq : (n : ℝ) * q = p₁ - p₂) (h : 0 ≤ -size2 C + q * size2 T + size2 A) : A ^ n * T ^ p₁ ≤ C ^ n * T ^ p₂ := by
  have hTPos : 0 < T := zero_lt_one.trans_le hT
  rw [← NNReal.coe_le_coe]
  push_cast
  rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]
  simp only [size2] at h
  have e : (n : ℝ) * (q * Real.log T) = (p₁ - p₂) * Real.log T := by rw [← mul_assoc, hq]
  have hn : (0 : ℝ) ≤ n := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h hn]

theorem genericFiber_effective (projectiveIndex : ProjectiveLineToolkit) (hL : FunctionFieldBase L t) [IsAlgClosed K] : Vojta L Ω (eval2 K t) := by
  refine budget7.effective_iff_exists_valuation_le.2 ⟨1, one_ne_zero, fun V hV => ?_⟩
  obtain ⟨b, hb⟩ := ((projectiveIndex.under L Ω t hL K V).1).1 hV
  obtain ⟨τ, hTauNonneg, hτ, hf⟩ := exists_budget_generic_fiber (t := t) hb
  have h1 := valuation_algebraMap_le (K := K) hb hTauNonneg (a := 1) (by rw [hτ, map_one]; exact le_max_left _ _)
  rwa [map_one, ← hf] at h1

theorem effective_form_sub (k : GaloisBasis) (projectiveIndex : ProjectiveLineToolkit) (hL : FunctionFieldBase L t) [IsAlgClosed K] (N : RationalDivisor K) (c : NormalizedPlace L t → Ω)
    (hc : ∀ b, c b ≠ 0) (hs : IsAdmissiblePlaceFunction fun b => -size2 (b.1 (c b)))
    (hN : ∀ b V, IsUnitBounded b.1 V → ∀ u, RepresentsDivisorValuation N V u → algebraMap Ω K (c b) / u ∈ V) (q : ℚ)
    (hq : (q : ℝ) < mean2 fun b : NormalizedPlace L t => -size2 (b.1 (c b))) : Vojta L Ω (N - q • eval2 K t) := by
  obtain ⟨hT, hTm, -⟩ := projectiveIndex.baseData15 L Ω t hL
  have hBound := k.hMoment3 hL
  have hContinuous : IsAdmissiblePlaceFunction fun b : NormalizedPlace L t => (q : ℝ) * size2 (max 1 (b.1 t)) :=
    IsAdmissiblePlaceFunction.map₂ hBound.both (fun y _ => (q : ℝ) * y) (by simp) hT hT
  have hψ : IsAdmissiblePlaceFunction fun b : NormalizedPlace L t => -size2 (b.1 (c b)) + (q : ℝ) * size2 (max 1 (b.1 t)) :=
    IsAdmissiblePlaceFunction.map₂ hBound.both (· + ·) (by simp) hs hContinuous
  have hm : mean2 (fun b : NormalizedPlace L t => -size2 (b.1 (c b)) + (q : ℝ) * size2 (max 1 (b.1 t))) =
      (mean2 fun b : NormalizedPlace L t => -size2 (b.1 (c b))) - q := by
    have h1 : mean2 (fun b : NormalizedPlace L t => -size2 (b.1 (c b)) + (q : ℝ) * size2 (max 1 (b.1 t))) =
        (mean2 fun b : NormalizedPlace L t => -size2 (b.1 (c b))) + mean2 fun b : NormalizedPlace L t => (q : ℝ) * size2 (max 1 (b.1 t)) :=
      hBound.linear2.add _ _ hs hContinuous
    have h2 : (mean2 fun b : NormalizedPlace L t => (q : ℝ) * size2 (max 1 (b.1 t))) =
        (q : ℝ) * mean2 fun b : NormalizedPlace L t => size2 (max 1 (b.1 t)) :=
      hBound.linear2.smul (q : ℝ) _ hT
    rw [h1, h2, hTm]
    ring
  obtain ⟨a, ha0, ha⟩ := projectiveIndex.exists_value L Ω t hL _ hψ (by rw [hm]; linarith)
  refine budget7.effective_iff_exists_valuation_le.2 ⟨algebraMap Ω K a, by simpa using ha0, fun V hV => ?_⟩
  obtain ⟨b, hb⟩ := ((projectiveIndex.under L Ω t hL K V).1).1 hV
  have hnq : (q.den : ℚ) * q = (q.num.toNat : ℚ) - ((-q.num).toNat : ℚ) := by
    rw [mul_comm, Rat.mul_den_eq_num]
    exact_mod_cast (Int.toNat_sub_toNat_neg q.num).symm
  have hD : (q.den : ℚ) • (N - q • eval2 K t) + (q.num.toNat : ℚ) • eval2 K t =
      (q.den : ℚ) • N + ((-q.num).toNat : ℚ) • eval2 K t := by
    rw [smul_sub, smul_smul, hnq, sub_smul]
    abel
  have hSaturated := congrArg (fun D => budget7.divisorValue D V) hD
  simp only [budget7.divisorValue_add, budget7.budget_nsmul] at hSaturated
  obtain ⟨τ, hTauNonneg, hτ, hf⟩ := exists_budget_generic_fiber (t := t) hb
  obtain ⟨u, hu0, hu⟩ := budget7.exists_ne_zero_valuation_eq_budget N V
  have hcu : V.valuation (algebraMap Ω K (c b)) ≤ budget7.divisorValue N V := by
    rw [← hu, valuation_le_iff_div_mem5 V hu0]
    exact hN b V hb u (budget7.generalPosition_iff_valuation_eq.2 hu)
  have hPowIneq : b.1 a ^ q.den * max 1 (b.1 t) ^ q.num.toNat ≤ b.1 (c b) ^ q.den * max 1 (b.1 t) ^ (-q.num).toNat :=
    pow_le_of_log_nonneg (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 ha0)) (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 (hc b)))
      (le_max_left _ _) _ _ _ (q : ℝ) (by exact_mod_cast hnq) (by have := ha b; linarith)
  have hHeightIneq := valuation_algebraMap_le (K := K) hb (a := a ^ q.den * τ ^ q.num.toNat) (a' := c b ^ q.den * τ ^ (-q.num).toNat)
    (by simp [hc b, hTauNonneg]) (by simpa only [map_mul, map_pow, hτ] using hPowIneq)
  simp only [map_mul, map_pow, ← hf] at hHeightIneq
  have hle : V.valuation (algebraMap Ω K a) ^ q.den * budget7.divisorValue (eval2 K t) V ^ q.num.toNat ≤
      budget7.divisorValue (N - q • eval2 K t) V ^ q.den * budget7.divisorValue (eval2 K t) V ^ q.num.toNat := by
    rw [hSaturated]
    exact hHeightIneq.trans (mul_le_mul_left (pow_le_pow_left' hcu _) _)
  rw [← budget7.pow_le_pow_iff_of_ne_zero q.den_nz]
  have hX := pow_ne_zero q.num.toNat (budget7.budget_ne_zero (eval2 K t) V)
  simpa [mul_assoc, mul_inv_cancel₀ hX] using mul_le_mul_left hle (budget7.divisorValue (eval2 K t) V ^ q.num.toNat)⁻¹

end HeightPairingLowerBound

theorem height_pairing_proof : HeightPairingStep := by
  intro k projectiveIndex _ L Ω K _ _ _ _ _ t x hL hK B H N c hH hc hs hN
  have := hK.closed
  have hf : 0 ≤ B H (eval2 K t) := hH _ (HeightPairingLowerBound.genericFiber_effective projectiveIndex hL)
  have key : ∀ q : ℚ, (q : ℝ) < (mean2 fun b : NormalizedPlace L t => -size2 (b.1 (c b))) → (q : ℝ) * B H (eval2 K t) ≤ B H N := by
    intro q hq
    have := hH _ (HeightPairingLowerBound.effective_form_sub k projectiveIndex hL N c hc hs hN q hq)
    rwa [map_sub, map_smul, Rat.smul_def, sub_nonneg] at this
  by_contra hlt'
  have hlt := lt_of_not_ge hlt'
  rcases hf.eq_or_lt with h0 | hpos
  · obtain ⟨q, hq⟩ := exists_rat_lt (mean2 fun b : NormalizedPlace L t => -size2 (b.1 (c b)))
    have := key q hq
    rw [← h0] at this hlt
    simp only [mul_zero] at this hlt
    linarith
  · obtain ⟨q, h1, h2⟩ := exists_rat_btwn ((div_lt_iff₀ hpos).2 hlt)
    have := key q h2
    rw [div_lt_iff₀ hpos] at h1
    linarith

end ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly
