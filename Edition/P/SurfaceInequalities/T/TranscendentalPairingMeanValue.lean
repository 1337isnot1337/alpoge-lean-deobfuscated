/- Reading edition
Proves that pairing a divisor with the generic fiber equals the negative mean of
logarithmic local sizes, using budget realizations and degree comparisons for adjoined
transcendental elements.
-/

import P.SurfaceInequalities.F.FlagFiltrationReductionChain
import P.SurfaceInequalities.V.VolumeAndDivisorBasicLemmas
import P.SurfaceInequalities.M.MeanValueClosureProperties

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.budget7

open Module ValuedFunctionFields IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

set_option linter.unusedSectionVars false

namespace PairingMeanFormula

variable {L Ω K : Type} [Field L] [Field Ω] [Field K] [Algebra L Ω] [Algebra Ω K] {t : Ω} {x : K}

theorem finrank_adjoin_eq (N : FiniteIntermediateField Ω x) (y : N.1) (hy : (y : K) = x) : finrank Ω⟮y⟯ N.1 = finrank Ω⟮x⟯ N.1 := by
  have : IsScalarTower Ω N.1 K := .of_algebraMap_eq fun _ => rfl
  have h := IntermediateField.adjoin_map Ω {y} (IsScalarTower.toAlgHom Ω N.1 K)
  rw [Set.image_singleton, show IsScalarTower.toAlgHom Ω N.1 K y = x from hy] at h
  exact Algebra.finrank_eq_of_equiv_equiv ((Ω⟮y⟯.equivMap _).trans (equivOfEq h)).toRingEquiv (.refl _)
    (RingHom.ext fun _ => rfl)

theorem genericFiber_intersection (hC : FunctionFieldInputs) (hA : NormMeanDegreeAxioms) (hSliceProp : CurveDivisorFacts) (hx : FunctionFieldBase Ω x) {B : RationalDivisor K →ₗ[ℚ] RationalDivisor K →ₗ[ℚ] ℝ}
    (hB : IsIntersectionPairing L t x B) {S : Finset K} (hS : HasNonzero2 S) :
    Inter.HasMeanValue (fun p : NormalizedPlace Ω x => size2 (S.sup p.1)) (-B (eval2 K t) (finsetDivisor K S)) := by
  have := hx.closed
  have hm := hA.mean Ω K x hx
  obtain ⟨N, -, hN, -⟩ := hm.level FiniteIntermediateField.baseField9 S
  obtain ⟨hc, π, -, -, p1, p2, -⟩ := hm.slot_optional_label_card_le N
  have : IsScalarTower Ω N.1 K := .of_algebraMap_eq fun _ => rfl
  obtain ⟨S', rfl⟩ : ∃ S' : Finset N.1, S'.image (↑) = S :=
    ⟨S.preimage (↑) Subtype.val_injective.injOn, by
      rw [Finset.image_preimage, Finset.filter_true_of_mem fun a ha => ⟨⟨a, hN a ha⟩, rfl⟩]⟩
  have hS' : HasNonzero2 S' := by
    obtain ⟨_, h, h0⟩ := hS
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 h
    exact ⟨s, hs, fun h => h0 (by simp [h])⟩
  have e := (hB.saturated_of_lift_base N.1 ⟨x, N.1.algebraMap_mem (AdjoinSimple.gen Ω x)⟩ rfl _ _ hS'.coe_ne_zero2).fibre
  rw [finrank_adjoin_eq N _ rfl] at e
  rw [LinearlyEquivalent.right hB (MutuallyComparable.toMvPolynomial3 (D' := finsetDivisor K S') fun V _ => by rw [budget_valClosure_eq_sup hS, budget_valClosure_eq_sup hS', Finset.sup_image]; rfl)]
  obtain ⟨s1, -, s2⟩ := (hSliceProp Ω N.1).1 S' hS'
  obtain ⟨hBoundedDef, hCoordWeight⟩ := p2 ((-divisorOfFinset Ω S').mapRange Int.cast Int.cast_zero)
  have e1 : (fun p : NormalizedPlace Ω x => size2 ((S'.image (↑)).sup p.1)) =
      fun p => (-divisorOfFinset Ω S').mapRange Int.cast Int.cast_zero (π p) * p.positiveOrderInf N := funext fun p => by
    obtain ⟨s, hs, h0, h⟩ := (s2 (π p)).2
    rw [Finsupp.mapRange_apply, Finsupp.neg_apply, ← h, ← p1]
    refine congrArg size2 (le_antisymm (Finset.sup_le fun a ha => ?_) (Finset.le_sup (Finset.mem_image_of_mem _ hs)))
    obtain ⟨a, ha', rfl⟩ := Finset.mem_image.1 ha
    rcases eq_or_ne a 0 with rfl | h1
    · simp
    rw [← negLog_le_iff (by simpa using h0) (by simpa using h1), p1, p1, h]
    exact mul_le_mul_of_nonneg_right (Int.cast_le.2 (((π p).upperTail_iff_of_ne_zero h1).1 ((hC.spaceMono Ω _ _ _).1 (s1 a ha') _)))
      (hm.exists_local_uniformizer_pow_factorization N p).1.le
  have := N.2
  have hp : (finrank Ω⟮x⟯ N.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.2 finrank_pos.ne'
  refine ⟨e1 ▸ hBoundedDef, ?_⟩
  rw [e1, hCoordWeight, Finsupp.sum_mapRange_index (by simp), div_eq_iff hp, neg_mul, mul_comm, finsetDivisor, e, ← Int.cast_neg,
    ← Divisor2.degree_neg2, Divisor2.indexWeight, Finsupp.sum, Finsupp.sum, Int.cast_sum]
  rfl

theorem top [IsAlgClosed K] (v : Valuation K ℝ≥0) {S : Finset K} (hS : HasNonzero2 S) :
    ∃ s, s ≠ 0 ∧ v s = S.sup v ∧ v.valuationSubring.valuation s = divisorValue (finsetDivisor K S) v.valuationSubring := by
  obtain ⟨s, hs, e⟩ := exists_valuation_eq_budget_valClosure (K := K) hS v.valuationSubring
  exact ⟨s, fun h => budget_ne_zero (finsetDivisor K S) v.valuationSubring (by simp [← e, h]),
    le_antisymm (Finset.le_sup hs) (Finset.sup_le fun a ha =>
    (v.isEquiv_valuation_valuationSubring a s).2 ((valuation_le_budget_valClosure hS _ ha).trans_eq e.symm)), e⟩

end PairingMeanFormula

theorem pairing_eq_neg_mean_of_base : PairingMeanReduction := by
  intro ⟨hC, hA⟩ hSliceProp hSp L Ω K _ _ _ _ _ t x ht hx B hB D l hl
  have := hx.closed
  obtain ⟨S, T, hS, hT, e⟩ := hSp L Ω K t x ht hx D
  have h := ((PairingMeanFormula.genericFiber_intersection hC hA hSliceProp hx hB hS).sub2 (hA.mean Ω K x hx) (PairingMeanFormula.genericFiber_intersection hC hA hSliceProp hx hB hT)).2
  rw [LinearlyEquivalent.right hB e.toMvPolynomial3, map_sub, show (fun p => size2 (l p)) = _ from funext fun p => ?_, h]
  · ring
  obtain ⟨s, a0, a1, a2⟩ := PairingMeanFormula.top p.1 hS
  obtain ⟨s', hProdB, hScaledLe, hTagCapacity⟩ := PairingMeanFormula.top p.1 hT
  rw [← hl p (s / s') (by rw [e _ fun c => p.valuation_algebra_map_le_one12 _, budget_sub, map_div₀, a2, hTagCapacity]), ← a1, ← hScaledLe]
  exact (Inter.is_multiplicative_log_valuation p.1).isBetweenAt_of_affine a0 hProdB

end ArithmeticCore.BogomolovMiyaokaYauTheory.budget7
