/- Reading edition
Combines local comparisons at finite and infinite places to bound one logarithmic Jacobian
sum by another plus error terms and exceptional prime contributions.
-/

module
public import P.Vojta.P.PairHeightConjectureReduction

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.LocalDerivativeReduction
open NumberField ArithmeticCore.V

private theorem exists_finset_places_unit_outside {F : Type} [Field F] [NumberField F] {ι : Type} [Finite ι]
    (f : ι → F) : ∃ T : Finset (FinitePlace F), ∀ w ∉ T, ∀ i, f i ≠ 0 → w (f i) = 1 := by
  classical
  have hfin : (⋃ i ∈ {i | f i ≠ 0}, Function.mulSupport fun w : FinitePlace F => w (f i)).Finite :=
    Set.Finite.biUnion (Set.toFinite _) fun i hi => FinitePlace.hasFiniteMulSupport hi
  refine ⟨hfin.toFinset, fun w hw i hi => ?_⟩
  by_contra hNonzero
  exact hw ((Set.Finite.mem_toFinset _).2 (Set.mem_biUnion hi hNonzero))

open Classical in
private theorem finite_support_log_jacobian_term {F B κ : Type} [Field F] [NumberField F] [Finite B] [Finite κ]
    (j : B → F) (u : B → κ → F) (b : FinitePlace F → B) (hu : ∀ β t, u β t ≠ 0) :
    (Function.support fun w : FinitePlace F => Real.log (w (j (b w))) -
      (if ∃ t, w (u (b w) t) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0)).Finite := by
  obtain ⟨hMulLe17, hUpperBound⟩ := exists_finset_places_unit_outside j
  obtain ⟨hBetaLe5, hTCube⟩ := exists_finset_places_unit_outside fun p : B × κ => u p.1 p.2
  refine (hMulLe17 ∪ hBetaLe5).finite_toSet.subset fun w hw => ?_
  by_contra hTEstimate
  simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, not_or] at hTEstimate
  apply hw
  show Real.log (w (j (b w))) - _ = 0
  have hc : ¬ ∃ t, w (u (b w) t) ≠ 1 := by
    push_neg
    exact fun t => hTCube w hTEstimate.2 (b w, t) (hu _ t)
  rw [if_neg hc, sub_zero]
  by_cases hj : j (b w) = 0
  · rw [hj, map_zero, Real.log_zero]
  · rw [hUpperBound w hTEstimate.1 _ hj, Real.log_one]

open Classical in
theorem place_log_jacobian_sum_le_of_local {F B B' κ κ' : Type} [Field F] [NumberField F] [Finite B] [Finite B']
    [Finite κ] [Finite κ'] (j : B → F) (u : B → κ → F) (a : InfinitePlace F → B) (b : FinitePlace F → B)
    (j' : B' → F) (u' : B' → κ' → F) (a' : InfinitePlace F → B') (b' : FinitePlace F → B')
    (hu : ∀ β t, u β t ≠ 0) (hu' : ∀ β t, u' β t ≠ 0)
    (hHeightAux4 : InfinitePlace F → ℝ) (PrimeFieldClosure : FinitePlace F → ℝ) (hKBound5 : (Function.support PrimeFieldClosure).Finite)
    (P : FinitePlace F → Prop) (hP : {w | P w}.Finite)
    (hinf : ∀ v, Real.log (v (j (a v))) ≤ hHeightAux4 v + Real.log (v (j' (a' v))))
    (hfin : ∀ w, Real.log (w (j (b w))) -
        (if ∃ t, w (u (b w) t) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) ≤
      PrimeFieldClosure w + (Real.log (w (j' (b' w))) -
        (if ∃ t, w (u' (b' w) t) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0)) +
        (if P w then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0)) :
    placeLogSum j u a b ≤ placeLogSum j' u' a' b' + ∑ v, (v.mult : ℝ) * hHeightAux4 v + ∑ᶠ w, PrimeFieldClosure w +
      ∑ᶠ w : FinitePlace F, (if P w then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) := by
  have hf := finite_support_log_jacobian_term j u b hu
  have hg := finite_support_log_jacobian_term j' u' b' hu'
  have hPs : (Function.support fun w : FinitePlace F =>
      if P w then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0).Finite :=
    hP.subset fun w hw => by
      by_contra h
      exact hw (if_neg h)
  have hGrowthBound7 : (Function.support fun w : FinitePlace F => PrimeFieldClosure w + (Real.log (w (j' (b' w))) -
      (if ∃ t, w (u' (b' w) t) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0))).Finite :=
    (hKBound5.union hg).subset (Function.support_add _ _)
  have hsum := finsum_le_finsum hf ((hGrowthBound7.union hPs).subset (Function.support_add _ _)) hfin
  rw [finsum_add_distrib hGrowthBound7 hPs, finsum_add_distrib hKBound5 hg] at hsum
  have hA : ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (j (a v))) ≤
      ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (j' (a' v))) + ∑ v, (v.mult : ℝ) * hHeightAux4 v := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    rw [← mul_add, add_comm (Real.log _)]
    exact mul_le_mul_of_nonneg_left (hinf v) (Nat.cast_nonneg _)
  unfold placeLogSum
  linarith

end ArithmeticResults.LogCotangent2.LocalDerivativeReduction
