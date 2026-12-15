/- Reading edition
Uses form-height facts and a growth hypothesis to bound the height associated with a
divisor satisfying a given condition.
-/

import P.SurfaceInequalities.F.FlagFiltrationReductionChain
import P.SurfaceInequalities.V.VolumeAndDivisorBasicLemmas

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.budget7

open Module ValuedFunctionFields IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

theorem divisor_height_bound2 : HodgeIndexReduction := by
  intro hLaws hDHyp L Ω K _ _ _ _ _ t x ht hx B hB D hD
  obtain ⟨hff, -, hfH, -, -⟩ := hLaws L Ω K t x ht hx B hB
  have s1 : B D (eval2 K t) = 0 := by rw [hB.symm]; exact hD
  have s2 : B (finsetDivisor K ({1, x} : Finset K)) (eval2 K t) = 1 := by rw [hB.symm]; exact hfH
  have hBSymm : B D (finsetDivisor K ({1, x} : Finset K)) = B (finsetDivisor K ({1, x} : Finset K)) D := hB.symm _ _
  by_contra hn
  push Not at hn
  have hc1 : (0 : ℝ) < min 1 (B D D / (|B (finsetDivisor K ({1, x} : Finset K)) (finsetDivisor K ({1, x} : Finset K))| + 1)) :=
    lt_min one_pos (div_pos hn (by positivity))
  obtain ⟨de, hDePos, hDeLt⟩ := exists_rat_btwn hc1
  have hDePosReal : (0 : ℝ) < de := hDePos
  have hDeLeOne : (de : ℝ) ≤ 1 := (hDeLt.trans_le (min_le_left _ _)).le
  have hDeLtRatio : (de : ℝ) < B D D / (|B (finsetDivisor K ({1, x} : Finset K)) (finsetDivisor K ({1, x} : Finset K))| + 1) :=
    hDeLt.trans_le (min_le_right _ _)
  set a := B D D with ha
  set b := B (finsetDivisor K ({1, x} : Finset K)) D with hb
  set c := B (finsetDivisor K ({1, x} : Finset K)) (finsetDivisor K ({1, x} : Finset K)) with hc
  have hDeMulLt : (de : ℝ) * (|c| + 1) < a := by rwa [lt_div_iff₀ (by positivity)] at hDeLtRatio
  have key : (de : ℝ) ^ 2 * c < a := by
    have h1 : (de : ℝ) ^ 2 * c ≤ de ^ 2 * |c| := mul_le_mul_of_nonneg_left (le_abs_self c) (by positivity)
    have h2 : (de : ℝ) ^ 2 * |c| ≤ de * |c| := by
      have : (de : ℝ) ^ 2 ≤ de := by nlinarith
      exact mul_le_mul_of_nonneg_right this (abs_nonneg c)
    nlinarith [abs_nonneg c]
  have hint : b + de * c < a / (2 * de) + b + de * c / 2 := by
    have : de * c / 2 < a / (2 * de) := by
      rw [lt_div_iff₀ (by positivity)]; nlinarith
    linarith
  obtain ⟨T, hTLower, hTUpper⟩ := exists_rat_btwn hint
  have hBLeft : ∀ E, B (D + de • finsetDivisor K ({1, x} : Finset K) - T • eval2 K t) E =
      B D E + de * B (finsetDivisor K ({1, x} : Finset K)) E - T * B (eval2 K t) E := fun E => by
    simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      Rat.smul_def]
  have hBRight : ∀ E, B E (D + de • finsetDivisor K ({1, x} : Finset K) - T • eval2 K t) =
      B E D + de * B E (finsetDivisor K ({1, x} : Finset K)) - T * B E (eval2 K t) := fun E => by
    simp only [map_add, map_sub, map_smul, Rat.smul_def]
  have hfP : B (eval2 K t) (D + de • finsetDivisor K ({1, x} : Finset K) - T • eval2 K t) = de := by
    rw [hBRight, hD, hfH, hff]; ring
  have hBOne : B (finsetDivisor K ({1, x} : Finset K)) (D + de • finsetDivisor K ({1, x} : Finset K) - T • eval2 K t) = b + de * c - T := by
    rw [hBRight, s2]; ring
  have hBSelf : B (D + de • finsetDivisor K ({1, x} : Finset K) - T • eval2 K t) (D + de • finsetDivisor K ({1, x} : Finset K) - T • eval2 K t) =
      a + 2 * de * b + de ^ 2 * c - 2 * de * T := by
    rw [hBLeft, hBRight, hBRight, hBRight, hff, hfH, s1, s2, hBSymm, hD]; ring
  have e2 : 2 * (de : ℝ) * (a / (2 * de) + b + de * c / 2) = a + 2 * de * b + de ^ 2 * c := by
    field_simp
  have hE := hDHyp L Ω K t x ht hx B hB _ (by rw [hBSelf]; nlinarith) (by rw [hfP]; exact hDePosReal)
  have := pairing_closure_effective_nonneg hB (hasNonzero_pair_one x) hE
  rw [hBOne] at this
  linarith

end ArithmeticCore.BogomolovMiyaokaYauTheory.budget7
