/- Reading edition
Proves Cauchy–Schwarz for the coordinate pairing and a real-part bound for b·conj r, then
combines these with an AM–GM inequality to assemble an exponentially weighted expansion
estimate.
-/

import P.GeometricBounds.W.WeightedExtensionProofDependencies

noncomputable section

namespace ArithmeticCore.MilnorWood2.TensorValuationExtension

open Hyperbolic2 (leviFormCalculus holomorphicMeanValueAndMontel weakHormanderBasicEstimate weylLemmaDbar)

namespace archimedean_expansion_bound2

open scoped ComplexConjugate
open Hyperbolic2 (ComplexVec normSq2 leviForm2)

theorem two_mul_le_weighted_sum_of_sq_le_mul (X U V t : ℝ) (ht : 0 < t) (hXNonneg28 : 0 ≤ X) (hU : 0 ≤ U) (hV : 0 ≤ V)
    (h : X ^ 2 ≤ U * V) : 2 * X ≤ t * U + t⁻¹ * V := by
  have key : 2 * t * X ≤ t ^ 2 * U + V := by
    by_contra hc
    push Not at hc
    have h0 : 0 ≤ t ^ 2 * U + V := by positivity
    have h1 : (t ^ 2 * U + V) ^ 2 < (2 * t * X) ^ 2 := by
      exact pow_lt_pow_left₀ hc h0 (by norm_num)
    nlinarith [sq_nonneg (t ^ 2 * U - V), mul_pos ht ht]
  have e : t * U + t⁻¹ * V = (t ^ 2 * U + V) / t := by
    field_simp
  rw [e, le_div_iff₀ ht]
  linarith

theorem pair_real_smul_right {n : ℕ} (v a : ComplexVec n) (r : ℝ) :
    pair2 v (r • a) = (r : ℂ) * pair2 v a := by
  unfold pair2
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.smul_apply, Complex.real_smul, map_mul, Complex.conj_ofReal]
  ring

theorem sum_norm_sq_nonneg16 {n : ℕ} (v : ComplexVec n) : 0 ≤ normSq2 v :=
  Finset.sum_nonneg fun _ _ => by positivity

theorem norm_pair_sq_le_mul {n : ℕ} (v a : ComplexVec n) : ‖pair2 v a‖ ^ 2 ≤ normSq2 v * normSq2 a := by
  have h1 : ‖pair2 v a‖ ≤ ∑ j, ‖v j‖ * ‖a j‖ := by
    unfold pair2
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [norm_mul, Complex.norm_conj]
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => ‖v j‖) (fun j => ‖a j‖)
  calc ‖pair2 v a‖ ^ 2 ≤ (∑ j, ‖v j‖ * ‖a j‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ normSq2 v * normSq2 a := h2

theorem re_mul_conj_le_norm_mul (b r : ℂ) : (b * conj r).re ≤ ‖b‖ * ‖r‖ :=
  (Complex.re_le_norm _).trans (le_of_eq (by rw [norm_mul, Complex.norm_conj]))

end archimedean_expansion_bound2

theorem archimedean_expansion_bound2 : PointwiseEstimateStep := by
  intro hInputData n τ ψ y v a b F A L f t ε ht hε hF hτ hL hf
  open archimedean_expansion_bound2 in
  have hE : 0 < Real.exp (-ψ y) := Real.exp_pos _
  have hExpLe : Real.exp (-ψ y) ≤ Real.exp (-f) := Real.exp_le_exp.2 (by linarith)
  have hExpInv : Real.exp (ψ y) = (Real.exp (-ψ y))⁻¹ := by rw [Real.exp_neg, inv_inv]
  have hNormSmul : ‖pair2 v (Real.exp (-ψ y) • a)‖ = Real.exp (-ψ y) * ‖pair2 v a‖ := by
    rw [ArithmeticCore.MilnorWood2.TensorValuationExtension.archimedean_expansion_bound2.pair_real_smul_right, norm_mul, Complex.norm_of_nonneg hE.le]
  have hΛ : τ y * L ≤ τ y * Hyperbolic2.leviForm2 ψ y a := mul_le_mul_of_nonneg_left hL hτ
  set E := Real.exp (-ψ y) with hEEq
  set Λ := Hyperbolic2.leviForm2 ψ y a
  set lt := Hyperbolic2.leviForm2 τ y a
  set r := realWirtingerDeriv τ y a
  set P := pair2 v a
  refine ⟨fun hA hQ hP => ?_, fun hlt hCond => ?_⟩
  · set Q := τ y * L - lt - ‖r‖ ^ 2 / A with hQDef
    have hArch := ArithmeticCore.MilnorWood2.TensorValuationExtension.archimedean_expansion_bound2.re_mul_conj_le_norm_mul b r
    have hAmGm : 2 * (‖b‖ * ‖r‖) ≤ A * ‖b‖ ^ 2 * E⁻¹ + ‖r‖ ^ 2 * E / A := by
      rw [← div_eq_mul_inv, div_add_div _ _ hE.ne' hA.ne', le_div_iff₀ (mul_pos hE hA)]
      nlinarith [sq_nonneg (A * ‖b‖ - E * ‖r‖)]
    have hsum : twistedLeviForm τ ψ y a b + ‖b‖ ^ 2 * ((τ y + A) * Real.exp (ψ y)) =
        (τ y * Λ - lt) * E + A * ‖b‖ ^ 2 * E⁻¹ - 2 * (b * (starRingEnd ℂ) r).re := by
      unfold twistedLeviForm
      rw [hExpInv]
      ring
    have hD : Q * E ≤ twistedLeviForm τ ψ y a b + ‖b‖ ^ 2 * ((τ y + A) * Real.exp (ψ y)) := by
      rw [hsum]
      have e1 : Q * E = (τ y * L - lt) * E - ‖r‖ ^ 2 * E / A := by
        rw [hQDef]; ring
      rw [e1]
      nlinarith
    have hFQNonneg : 0 ≤ F * Q := mul_nonneg hF hQ
    have hX : (E * ‖P‖) ^ 2 ≤ (F * Real.exp (-f)) * (Q * E) := by
      calc (E * ‖P‖) ^ 2 = E ^ 2 * ‖P‖ ^ 2 := by ring
        _ ≤ E ^ 2 * (F * Q) := mul_le_mul_of_nonneg_left hP (by positivity)
        _ = (F * Q * E) * E := by ring
        _ ≤ (F * Q * E) * Real.exp (-f) :=
          mul_le_mul_of_nonneg_left hExpLe (mul_nonneg hFQNonneg hE.le)
        _ = (F * Real.exp (-f)) * (Q * E) := by ring
    have h2 := ArithmeticCore.MilnorWood2.TensorValuationExtension.archimedean_expansion_bound2.two_mul_le_weighted_sum_of_sq_le_mul
      (E * ‖P‖) (F * Real.exp (-f)) (Q * E) t ht
      (by positivity) (by positivity) (mul_nonneg hQ hE.le) hX
    rw [hNormSmul]
    have h3 : t⁻¹ * (Q * E) ≤
        t⁻¹ * (twistedLeviForm τ ψ y a b + ‖b‖ ^ 2 * ((τ y + A) * Real.exp (ψ y))) :=
      mul_le_mul_of_nonneg_left hD (inv_nonneg.2 ht.le)
    linarith
  · have hd : twistedLeviForm τ ψ y a 0 = (τ y * Λ - lt) * E := by
      unfold twistedLeviForm
      simp
      rfl
    have ha := ArithmeticCore.MilnorWood2.TensorValuationExtension.archimedean_expansion_bound2.sum_norm_sq_nonneg16 a
    have hSqNonneg := ArithmeticCore.MilnorWood2.TensorValuationExtension.archimedean_expansion_bound2.sum_norm_sq_nonneg16 v
    have hpos : 0 ≤ (τ y * Λ - lt) * E + ε ^ 2 * Hyperbolic2.normSq2 a * E := by
      have : 0 ≤ τ y * Λ - lt + ε ^ 2 * Hyperbolic2.normSq2 a := by linarith
      nlinarith
    have hX : (E * ‖P‖) ^ 2 ≤
        (ε * Hyperbolic2.normSq2 a * E) * (ε * Hyperbolic2.normSq2 v * Real.exp (-f)) := by
      have hcs := ArithmeticCore.MilnorWood2.TensorValuationExtension.archimedean_expansion_bound2.norm_pair_sq_le_mul v a
      calc (E * ‖P‖) ^ 2 = E ^ 2 * ‖P‖ ^ 2 := by ring
        _ ≤ E ^ 2 * (Hyperbolic2.normSq2 v * Hyperbolic2.normSq2 a) :=
          mul_le_mul_of_nonneg_left hcs (by positivity)
        _ = (Hyperbolic2.normSq2 a * Hyperbolic2.normSq2 v * E) * E := by ring
        _ ≤ (Hyperbolic2.normSq2 a * Hyperbolic2.normSq2 v * E) * (ε ^ 2 * Real.exp (-f)) :=
          mul_le_mul_of_nonneg_left hCond (by positivity)
        _ = (ε * Hyperbolic2.normSq2 a * E) * (ε * Hyperbolic2.normSq2 v * Real.exp (-f)) := by ring
    have h2 := ArithmeticCore.MilnorWood2.TensorValuationExtension.archimedean_expansion_bound2.two_mul_le_weighted_sum_of_sq_le_mul
      (E * ‖P‖) (ε * Hyperbolic2.normSq2 a * E) (ε * Hyperbolic2.normSq2 v * Real.exp (-f)) 1 one_pos
      (by positivity) (by positivity) (by positivity) hX
    rw [hNormSmul, hd]
    have h3 : 0 ≤ t⁻¹ * ((τ y * Λ - lt) * E + ε ^ 2 * Hyperbolic2.normSq2 a * E) :=
      mul_nonneg (inv_nonneg.2 ht.le) hpos
    have e : t⁻¹ * ((τ y * Λ - lt) * E) + (t⁻¹ * ε ^ 2 + ε) * (Hyperbolic2.normSq2 a * E) +
        ε * (Hyperbolic2.normSq2 v * Real.exp (-f)) =
        t⁻¹ * ((τ y * Λ - lt) * E + ε ^ 2 * Hyperbolic2.normSq2 a * E) +
        ε * Hyperbolic2.normSq2 a * E + ε * Hyperbolic2.normSq2 v * Real.exp (-f) := by ring
    rw [e]
    simp only [one_mul, inv_one] at h2
    linarith

end ArithmeticCore.MilnorWood2.TensorValuationExtension
