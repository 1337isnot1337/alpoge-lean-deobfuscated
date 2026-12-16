/- Reading edition
Shows the pairing is nonnegative against level-set divisors of nonzero tuples, then
combines splitting, box, basis and pairing identities to prove the no-concentration
statement.
-/

import P.SurfaceInequalities.L.LocalDropStatementGraph
import P.SurfaceInequalities.V.ValuationComapAndCofiniteFacts

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly

open Module ValuedFunctionFields IntermediateField ExistsParameterWitness
open scoped NNReal Classical Matrix

theorem nonneg_pairing_levelSet {L Ω K : Type} [Field L] [Field Ω] [Field K] [Algebra L Ω] [Algebra Ω K] {t : Ω} {x : K}
    {B : RationalDivisor K →ₗ[ℚ] RationalDivisor K →ₗ[ℚ] ℝ} (hI : IsIntersectionPairing L t x B) {ι : Type} [Fintype ι] {s : ι → K} (hs : s ≠ 0) :
    isNef L Ω B (localSelection s) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hs
  rw [localSelection, dif_pos ⟨s i, by simp, hi⟩]
  exact hI.hNonneg61 _

theorem no_concentration_proof : SelfIntersectionBoundOfInputs := by
  intro k hIgnore hGlConj hFormulaSetEq hQuadBound hT hG hN hF hS L Ω K _ _ _ _ _ t x hb hK A A' hA r κ ν P G D paddedTensor hIsFormula h B z hI hn hst
  obtain ⟨a, ha0, ha⟩ := h.flat
  obtain ⟨ε, hε, hg⟩ := hG L Ω t hb r ν P a h.degreeSub ha0
  obtain ⟨hFSpec, hfl⟩ := hF L Ω K t x hb hK A A' hA r κ ν P G D paddedTensor hIsFormula h
  obtain ⟨e, he⟩ := hfl ε hε
  obtain ⟨e', heOne⟩ := hfl 1 (by simp)
  obtain ⟨M, hM⟩ := hFormulaSetEq L Ω K t x hb hK _ _ G e hFSpec
  obtain ⟨M', hM'⟩ := hFormulaSetEq L Ω K t x hb hK _ _ G e' hFSpec
  obtain ⟨p1, p2, hBoundA, hBoundB⟩ := hS L Ω K t x hb hK A A' hA r κ ν P G D paddedTensor hIsFormula h B z hI hn ε e M hε he hM
  obtain ⟨hEUnit, hEPos, hEBound, -⟩ := hS L Ω K t x hb hK A A' hA r κ ν P G D paddedTensor hIsFormula h B z hI hn 1 e' M' (by simp) heOne hM'
  have s1 := (hT L Ω t hb _ ν h.degreeSub ε hε).2.1
  have s2 := (hT L Ω t hb _ ν h.degreeSub 1 (by simp)).2.1
  set δ := avgLogCovolume ν (⊤ : Submodule Ω (Fin (r + 1) → Ω))
  have hδ : 0 ≤ δ := s2 ▸ Finset.sum_nonneg fun i _ => hst i
  have hf : isNef L Ω B (eval2 K t) := nonneg_pairing_levelSet hI (Function.ne_iff.2 ⟨0, by simp⟩)
  have fL := hn.fL
  have riemannRochSpace2 := hn.riemannRochSpace2
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨q, hqLower, hqUpper⟩ := exists_rat_btwn (lt_add_of_pos_right δ (div_pos hη fL))
  have hqPos : (0 : ℝ) < q := hδ.trans_lt hqLower
  have ev : ∀ N, B (paddedTensor + q • eval2 K t) N = B paddedTensor N + q * B (eval2 K t) N := fun N => by
    simp [Rat.smul_def]
  have HH : B (paddedTensor + q • eval2 K t) (paddedTensor + q • eval2 K t) = B paddedTensor paddedTensor + 2 * q * B (eval2 K t) paddedTensor := by
    rw [ev, hI.symm paddedTensor, hI.symm (eval2 K t) (_ + _), ev, ev, hn.hFiberIsotropic, hI.symm paddedTensor (eval2 K t)]
    ring
  have Hc : B (paddedTensor + q • eval2 K t) (∑ i, (M i - D)) = B paddedTensor paddedTensor + (q + δ) * B (eval2 K t) paddedTensor := by
    rw [map_sum, Fin.sum_univ_castSucc, ev, p1, p2, ← s1, add_mul, Finset.sum_mul,
      Finset.sum_congr rfl fun i _ => by rw [ev, (hBoundA i).1, (hBoundA i).2, mul_zero, add_zero]]
    ring
  have hH : 0 < B paddedTensor paddedTensor + 2 * q * B (eval2 K t) paddedTensor := by positivity
  have key := hQuadBound L Ω K t x hb hK B hI _ _ G e e' M M' D (paddedTensor + q • eval2 K t) hM hM'.1 (fun i => ?_) (fun N hN' => ?_)
    (HH ▸ hH) (hN L Ω K t x hb hK A A' hA r κ ν P G D paddedTensor hIsFormula h)
  · rw [HH, Hc] at key
    have hSqLe : (B paddedTensor paddedTensor + (q + δ) * B (eval2 K t) paddedTensor) ^ 2 ≤ (B paddedTensor paddedTensor + 2 * q * B (eval2 K t) paddedTensor) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by nlinarith) 2
    have hResidueMem := hBoundB a hg ha
    have hSumLe : 3 * ∑ i, B (M i - D) (M i - D) ≤ B paddedTensor paddedTensor + 2 * q * B (eval2 K t) paddedTensor :=
      le_of_mul_le_mul_right (by nlinarith) hH
    have hMulLt := mul_lt_mul_of_pos_right hqUpper fL
    rw [add_mul, div_mul_cancel₀ _ fL.ne'] at hMulLt
    linarith
  · rw [ev]
    refine Fin.lastCases ?_ (fun i => ?_) i
    · rw [hEUnit, hEPos]
      positivity
    · rw [(hEBound i).1, (hEBound i).2, mul_zero, add_zero]
      exact mul_nonneg (hst i) fL.le
  · rw [ev]
    exact add_nonneg (hn.hFormTensor N hN') (mul_nonneg hqPos.le (hf N hN'))

end ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly
