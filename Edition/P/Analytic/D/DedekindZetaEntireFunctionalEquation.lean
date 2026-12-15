/- Reading edition
Constructs an entire function invariant under s ↦ 1 − s that agrees with the completed
Dedekind zeta function multiplied by s(s − 1) for Re s > 1.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.H.HeckeThetaAndTraceDualDefinitions
import P.Analytic.E.EntireCompletionOfWeightedNormSeries
import P.Analytic.D.DedekindZetaDualClassExpansion
import P.Analytic.E.EntireFunctionExtensionAndGrowth

namespace Deduction2

namespace HeckeAnalysis

open NumberField NumberField.InfinitePlace Complex

variable {K : Type*} [Field K] [NumberField K]

private lemma simplify_dual_completion_factors (a D c : ℝ) (ha : 0 < a) (hD : 0 < D) (hc : 0 < c) (s : ℂ) :
    (D : ℂ) ^ ((1 - s) / 2) * (a : ℂ) ^ (1 - s) * (1 / ((a : ℂ) * ((Real.sqrt D : ℝ) : ℂ))) *
      ((a * D * c : ℝ) : ℂ) ^ s = (D : ℂ) ^ (s / 2) * (c : ℂ) ^ s := by
  have e : ∀ x : ℝ, 0 < x → ∀ y : ℂ, (x : ℂ) ^ y = exp ((Real.log x : ℂ) * y) := fun x hx y => by
    rw [cpow_def_of_ne_zero (by exact_mod_cast hx.ne'), Complex.ofReal_log hx.le]
  have hCastAEqExp : (a : ℂ) = exp (Real.log a : ℂ) := by
    rw [← Complex.ofReal_exp, Real.exp_log ha]
  have hSqrtDEqExp : ((Real.sqrt D : ℝ) : ℂ) = exp ((Real.log D : ℂ) * (1 / 2)) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hD, Complex.ofReal_exp]
    push_cast
    ring_nf
  have hLogTripleMul : Real.log (a * D * c) = Real.log a + Real.log D + Real.log c := by
    rw [Real.log_mul (by positivity) hc.ne', Real.log_mul ha.ne' hD.ne']
  rw [e (a * D * c) (by positivity), hLogTripleMul, e D hD, e D hD, e c hc, e a ha, hSqrtDEqExp, hCastAEqExp]
  simp only [one_div, mul_inv, ← Complex.exp_neg, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma fourier_const_one_on_trace_dual (L : AddSubgroup K) (b : K)
    (hb : ∀ a ∈ (L : Set K), ∃ z : ℤ, Algebra.trace ℚ K (a * b) = z) :
    normalizedFourierTransform L L (fun _ ↦ (1 : ℂ)) b = 1 := by
  unfold normalizedFourierTransform
  have hsub : Subsingleton (L ⧸ L.addSubgroupOf L) := by
    rw [AddSubgroup.addSubgroupOf_self]
    exact QuotientAddGroup.subsingleton_quotient_top
  let _ : Unique (L ⧸ L.addSubgroupOf L) := uniqueOfSubsingleton 0
  rw [finsum_unique, Nat.card_unique]
  obtain ⟨z, hz⟩ := hb _ (Quotient.out (default : L ⧸ L.addSubgroupOf L)).2
  rw [hz]
  have : exp (2 * Real.pi * I * (((z : ℚ) : ℂ))) = 1 := by
    rw [← Complex.exp_int_mul_two_pi_mul_I z]
    congr 1
    push_cast
    ring
  rw [this]
  simp

theorem exists_entire_dedekind_xi (K : Type) [Field K] [NumberField K] : ∃ ξ : ℂ → ℂ, Differentiable ℂ ξ ∧
    (∀ s : ℂ, ξ (1 - s) = ξ s) ∧
    ∀ s : ℂ, 1 < s.re → ξ s = s * (s - 1) * ((|(discr K : ℝ)| : ℝ) : ℂ) ^ (s / 2) *
      Gammaℝ s ^ nrRealPlaces K * Gammaℂ s ^ nrComplexPlaces K * dedekindZeta K s := by
  classical
  obtain ⟨n, J, σ, hExpansionBound, hζ, hDualExpansion⟩ := exists_zeta_dual_class_expansion K
  obtain ⟨ρ, ρ', hP⟩ := exists_entire_norm_series_pair K
  have key := fun i => hP (J i) (J i) ∅ (fun _ ↦ (1 : ℂ)) 1 (hExpansionBound i) (hExpansionBound i) le_rfl (by simp)
    (by simp) (by simp [realPlaceSignProduct])
  choose E Ê hE hCompletedEq hEMatrix hExpansion10 hSpec34 using key
  clear hP
  have hD : 0 < |(discr K : ℝ)| := abs_pos.mpr (by exact_mod_cast discr_ne_zero K)
  have hAbsNormPos : ∀ i, 0 < ((FractionalIdeal.absNorm (J i : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℚ) : ℝ) := by
    intro i
    have h0 := FractionalIdeal.absNorm_nonneg (J i : FractionalIdeal (nonZeroDivisors (𝓞 K)) K)
    have h1 : FractionalIdeal.absNorm (J i : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) ≠ 0 := by
      rw [Ne, FractionalIdeal.absNorm_eq_zero_iff]
      exact hExpansionBound i
    exact_mod_cast lt_of_le_of_ne h0 (Ne.symm h1)
  have hAbsNormNeZero : ∀ i, ((FractionalIdeal.absNorm (J i : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℚ) : ℂ) ≠ 0 := by
    intro i
    rw [← Complex.ofReal_ratCast]
    exact_mod_cast (hAbsNormPos i).ne'
  have hAbsDiscrNeZero : ((|(discr K : ℝ)| : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  have hEFormula : ∀ i s, 1 < s.re → E i s = s * (s - 1) * archimedeanGammaFactor (∅ : Finset {v : InfinitePlace K // v.IsReal}) s *
      weightedConeSeries (J i : Set K) (fun _ ↦ 1) s := by
    intro i s hs
    rw [hEMatrix i s hs]
    simp only [realPlaceSignProduct, Finset.prod_empty, mul_one]
  have hEHatFormula : ∀ i s, 1 < s.re → Ê i s = s * (s - 1) * archimedeanGammaFactor (∅ : Finset {v : InfinitePlace K // v.IsReal}) s *
      weightedConeSeries (traceDual2 (J i : Set K)) (fun _ ↦ 1) s := by
    intro i s hs
    rw [hExpansion10 i s hs]
    congr 1
    unfold weightedConeSeries
    refine tsum_congr fun x => ?_
    congr 1
    simp only [realPlaceSignProduct, Finset.prod_empty, mul_one]
    exact fourier_const_one_on_trace_dual _ _ x.2.1
  have hrel : ∀ i s, E i s = 1 / (((FractionalIdeal.absNorm (J i : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℚ) : ℂ) *
      ((Real.sqrt |(discr K : ℝ)| : ℝ) : ℂ)) * Ê i (1 - s) := by
    intro i s
    obtain ⟨u, -, hu1, hus⟩ := (hSpec34 i).1
    rw [hus s, hu1 rfl]
  have hβ : ∀ i, (((FractionalIdeal.absNorm (J i : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) *
      |(discr K : ℚ)| * FractionalIdeal.absNorm (J (σ i) : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℚ) : ℂ)) =
      ((((FractionalIdeal.absNorm (J i : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℚ) : ℝ) * |(discr K : ℝ)| *
        ((FractionalIdeal.absNorm (J (σ i) : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℚ) : ℝ) : ℝ) : ℂ) := by
    intro i
    rw [← Complex.ofReal_ratCast]
    congr 1
    push_cast
    ring
  have hEHatNorm : ∀ i s, Ê i s = (((FractionalIdeal.absNorm (J i : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℚ) : ℝ) *
      |(discr K : ℝ)| * ((FractionalIdeal.absNorm (J (σ i) : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℚ) : ℝ) : ℝ) ^ s *
      E (σ i) s := by
    intro i s
    have hNormProduct : ((((FractionalIdeal.absNorm (J i : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℚ) : ℝ) *
        |(discr K : ℝ)| * ((FractionalIdeal.absNorm (J (σ i) : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℚ) : ℝ) :
        ℝ) : ℂ) ≠ 0 := by
      have := mul_pos (mul_pos (hAbsNormPos i) hD) (hAbsNormPos (σ i))
      exact_mod_cast this.ne'
    have h := entire_eq_of_eq_on_right_halfplane (hCompletedEq i)
      ((differentiable_id.const_cpow (Or.inl hNormProduct)).mul (hE (σ i))) (fun s hs => by
        dsimp only [Pi.mul_apply, id_eq]
        rw [hEHatFormula i s hs, hDualExpansion i s hs, hEFormula (σ i) s hs, hβ i]
        ring)
    exact congrFun h s
  refine ⟨fun s => ((Units.torsionOrder K : ℕ) : ℂ)⁻¹ * ∑ i, ((|(discr K : ℝ)| : ℝ) : ℂ) ^ (s / 2) *
    ((FractionalIdeal.absNorm (J i : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℚ) : ℂ) ^ s * E i s, ?_, ?_, ?_⟩
  · refine Differentiable.const_mul (Differentiable.fun_sum fun i _ => ?_) _
    exact (((differentiable_id.div_const 2).const_cpow (Or.inl hAbsDiscrNeZero)).mul
      (differentiable_id.const_cpow (Or.inl (hAbsNormNeZero i)))).mul (hE i)
  · intro s
    simp only
    congr 1
    rw [← Equiv.sum_comp σ (fun i => ((|(discr K : ℝ)| : ℝ) : ℂ) ^ (s / 2) *
      ((FractionalIdeal.absNorm (J i : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℚ) : ℂ) ^ s * E i s)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hrel i (1 - s), sub_sub_cancel, hEHatNorm i s]
    have hc := simplify_dual_completion_factors _ _ _ (hAbsNormPos i) hD (hAbsNormPos (σ i)) s
    rw [Complex.ofReal_ratCast, Complex.ofReal_ratCast] at hc
    calc _ = ((|(discr K : ℝ)| : ℝ) : ℂ) ^ ((1 - s) / 2) *
          ((FractionalIdeal.absNorm (J i : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℚ) : ℂ) ^ (1 - s) *
          (1 / (((FractionalIdeal.absNorm (J i : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℚ) : ℂ) *
            ((Real.sqrt |(discr K : ℝ)| : ℝ) : ℂ))) *
          ((((FractionalIdeal.absNorm (J i : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℚ) : ℝ) * |(discr K : ℝ)| *
            ((FractionalIdeal.absNorm (J (σ i) : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℚ) : ℝ) : ℝ) : ℂ) ^ s *
          E (σ i) s := by ring
      _ = _ := by rw [hc]
  · intro s hs
    simp only
    have hg : archimedeanGammaFactor (∅ : Finset {v : InfinitePlace K // v.IsReal}) s =
        Gammaℝ s ^ nrRealPlaces K * Gammaℂ s ^ nrComplexPlaces K := by
      simp [archimedeanGammaFactor]
    rw [hζ s hs]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hEFormula i s hs, hg]
    ring

end HeckeAnalysis

end Deduction2
