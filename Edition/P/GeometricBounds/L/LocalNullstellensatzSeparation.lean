/- Reading edition
Builds a linear polynomial vanishing at one point but not another, and uses such
separating polynomials to prove a local Nullstellensatz step for finitely many points.
-/

import P.GeometricBounds.T.TowerVolumeArgumentCore
import Mathlib.RingTheory.Nullstellensatz

noncomputable section

open MvPolynomial

namespace ArithmeticCore.MilnorWood2.Core

private def separatingPolynomial {n : ℕ} (ξ η : Hyperbolic2.ComplexVec n) : MvPolynomial (Fin n) ℂ :=
  open Classical in
  if h : ∃ j, η j ≠ ξ j then X h.choose - C (η h.choose) else 1

private lemma eval_separating_ne_zero {n : ℕ} (ξ η : Hyperbolic2.ComplexVec n) : eval ξ (separatingPolynomial ξ η) ≠ 0 := by
  unfold separatingPolynomial
  split_ifs with h
  · simpa [sub_eq_zero] using (h.choose_spec).symm
  · simp

private lemma eval_separating_eq_zero {n : ℕ} {ξ η : Hyperbolic2.ComplexVec n} (hNonzero : η ≠ ξ) :
    eval η (separatingPolynomial ξ η) = 0 := by
  have h : ∃ j, η j ≠ ξ j := Function.ne_iff.mp hNonzero
  simp [separatingPolynomial, h]

theorem local_nullstellensatz_step : LocalNullstellensatzStep := by
  intro hRadical n r Y _ U g hU hg hfin x hx
  classical
  obtain ⟨I, hIdealFg, hSpan⟩ := hRadical n r Y U g hU hg
  set ξ := U.p x
  have hS : (U.p '' {z ∈ U.Ω | ∀ i, g i z = 0}).Finite := hfin.image _
  set s : MvPolynomial (Fin n) ℂ := ∏ η ∈ hS.toFinset, separatingPolynomial ξ η with hs
  have hEvalNeZero : eval ξ s ≠ 0 := by
    rw [hs, map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun η _ => eval_separating_ne_zero ξ η
  have hDeltaEvalNeZero2 : eval ξ U.Δ ≠ 0 := hU.2.1 x hx
  have hRadicalMem : ∀ k, U.Δ * s * (MvPolynomial.X k - C (ξ k)) ∈ I.radical := by
    intro k
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ), mem_vanishingIdeal_iff]
    intro ζ hζ
    rw [mem_zeroLocus_iff] at hζ
    by_cases hDeltaEval2 : eval ζ U.Δ = 0
    · simp [hDeltaEval2]
    have hmem : ζ ∈ U.p '' {z ∈ U.Ω | ∀ i, g i z = 0} := by
      rw [hIdealFg]
      exact ⟨hDeltaEval2, hζ⟩
    by_cases hZetaEq5 : ζ = ξ
    · simp [hZetaEq5]
    have : eval ζ s = 0 := by
      rw [hs, map_prod]
      exact Finset.prod_eq_zero (hS.mem_toFinset.mpr hmem) (eval_separating_eq_zero hZetaEq5)
    simp [this]
  choose m hm using fun k => (hRadicalMem k)
  set E := ∑ k, m k
  refine ⟨E, (U.Δ * s) ^ E, ?_, fun k => ?_⟩
  · rw [map_pow, map_mul]
    exact pow_ne_zero _ (mul_ne_zero hDeltaEvalNeZero2 hEvalNeZero)
  · have hPowMem : (U.Δ * s) ^ E * (MvPolynomial.X k - C (ξ k)) ^ E ∈ I := by
      rw [← mul_pow]
      exact I.pow_mem_of_pow_mem (hm k) (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ k))
    obtain ⟨a, ha, heq⟩ := hSpan _ hPowMem
    refine ⟨a, ha, fun z hz => ?_⟩
    rw [← heq z hz]
    simp

end ArithmeticCore.MilnorWood2.Core
