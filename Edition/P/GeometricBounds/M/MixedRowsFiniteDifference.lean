/- Reading edition
Shows integer multiples and row mixtures of bounded differences remain bounded
differences, relates finite differences of rescaled integer sequences, and combines these
with dimension monotonicity into a mixed degree step.
-/

import P.GeometricBounds.T.TowerVolumeArgumentCore

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace ArithmeticCore.MilnorWood2.Core
open Hyperbolic2 (ComplexVec normSq2)

section Weights
variable {X : Type} [TopologicalSpace X] {n : ℕ}

private lemma bounded_independent_derivations_nat_smul2 (hM : RegularFunctionFacts) {U : BranchedDomain X n} (hU : U.IsFiniteCover) {B : X → ℝ}
    (hB : U.IsLogSumOfSquares B) (k : ℕ) : U.IsLogSumOfSquares ((k : ℝ) • B) := by
  obtain ⟨-, -, -, -, -, hz, -, hAddRelation, -⟩ := hM n X U hU
  induction k with
  | zero => simpa using hz
  | succ k ih => rw [Nat.cast_succ, add_smul, one_smul]; exact hAddRelation _ _ ih hB

private lemma difference_of_bounds_add (hM : RegularFunctionFacts) {U : BranchedDomain X n} (hU : U.IsFiniteCover) {φ ψ : X → ℝ}
    (hφ : U.IsDifferenceOfLogWeights φ) (hψ : U.IsDifferenceOfLogWeights ψ) : U.IsDifferenceOfLogWeights (φ + ψ) := by
  obtain ⟨B, B', hB, hB', rfl⟩ := hφ
  obtain ⟨C, C', hC, hC', rfl⟩ := hψ
  obtain ⟨-, -, -, -, -, -, -, hAddRelation, -⟩ := hM n X U hU
  exact ⟨B + C, B' + C', hAddRelation _ _ hB hC, hAddRelation _ _ hB' hC', by abel⟩

private lemma difference_nsmul (hM : RegularFunctionFacts) {U : BranchedDomain X n} (hU : U.IsFiniteCover) {φ : X → ℝ}
    (hφ : U.IsDifferenceOfLogWeights φ) (k : ℕ) : U.IsDifferenceOfLogWeights ((k : ℝ) • φ) := by
  obtain ⟨B, B', hB, hB', rfl⟩ := hφ
  exact ⟨(k : ℝ) • B, (k : ℝ) • B', bounded_independent_derivations_nat_smul2 hM hU hB k, bounded_independent_derivations_nat_smul2 hM hU hB' k,
    smul_sub _ _ _⟩

private lemma difference_zsmul (hM : RegularFunctionFacts) {U : BranchedDomain X n} (hU : U.IsFiniteCover) {φ : X → ℝ}
    (hφ : U.IsDifferenceOfLogWeights φ) (k : ℤ) : U.IsDifferenceOfLogWeights ((k : ℝ) • φ) := by
  obtain ⟨B, B', hB, hB', rfl⟩ := hφ
  obtain ⟨j, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · exact ⟨(j : ℝ) • B, (j : ℝ) • B', bounded_independent_derivations_nat_smul2 hM hU hB j, bounded_independent_derivations_nat_smul2 hM hU hB' j,
      by push_cast; rw [smul_sub]⟩
  · exact ⟨(j : ℝ) • B', (j : ℝ) • B, bounded_independent_derivations_nat_smul2 hM hU hB' j, bounded_independent_derivations_nat_smul2 hM hU hB j,
      by push_cast; rw [neg_smul, smul_sub, neg_sub]⟩

private lemma nonvanishing_near_cusp_of_difference2 {U : BranchedDomain X n} {φ : X → ℝ} (hφ : U.IsDifferenceOfLogWeights φ) : U.IsAdmissibleFunction φ := by
  obtain ⟨B, B', hB, hB', rfl⟩ := hφ
  exact Submodule.sub_mem _ (Submodule.subset_span hB) (Submodule.subset_span hB')

private lemma difference_mixRows (hM : RegularFunctionFacts) {U : BranchedDomain X n} (hU : U.IsFiniteCover) {ψ κ : X → ℝ}
    (hψ : U.IsDifferenceOfLogWeights ψ) (hκ : U.IsDifferenceOfLogWeights κ) (v : ℤ × ℤ × ℤ) : U.IsDifferenceOfLogWeights (U.mixRows ψ κ v) := by
  obtain ⟨-, -, -, -, -, hz, hα, -, -⟩ := hM n X U hU
  have hα' : U.IsDifferenceOfLogWeights U.α := ⟨U.α, 0, hα, hz, (sub_zero _).symm⟩
  exact difference_of_bounds_add hM hU (difference_of_bounds_add hM hU (difference_zsmul hM hU hα' _)
    (difference_zsmul hM hU hψ _)) (difference_zsmul hM hU hκ _)

end Weights

private lemma mixRows_nsmul {X : Type} {n : ℕ} (U : BranchedDomain X n) (ψ κ : X → ℝ) (v : ℤ × ℤ × ℤ) (k : ℕ) :
    U.mixRows ψ κ ((k : ℤ) * v.1, (k : ℤ) * v.2.1, (k : ℤ) * v.2.2) = (k : ℝ) • U.mixRows ψ κ v := by
  simp only [BranchedDomain.mixRows, Int.cast_mul, Int.cast_natCast, mul_smul, smul_add]

private lemma iterate_fwdDiff_div (f : ℕ → ℤ) (c : ℝ) (n k : ℕ) :
    (fwdDiff 1)^[n] (fun i => (f i : ℝ) / c) k = (((fwdDiff 1)^[n] f k : ℤ) : ℝ) / c := by
  rw [fwdDiff_iter_eq_sum_shift, fwdDiff_iter_eq_sum_shift, Int.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [zsmul_eq_mul, smul_eq_mul, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast]
  ring

private lemma dim_mono5 {X : Type} {A B : Set (X → ℂ)} (hAB : A ⊆ B)
    [Module.Finite ℂ (Submodule.span ℂ B)] : dim A ≤ dim B :=
  Submodule.finrank_mono (Submodule.span_mono hAB)

theorem mixed_rows_degree_step : TowerVolumeBoundsOfArithmeticInputs := by
  intro l hLeftIndep hFieldArith hDualRed deep hGenusBound n m M X _ A U V ψ κ θ v hD hVSub η hη
  obtain ⟨⟨J, hUV⟩, h, hh, hVSubProp⟩ := hVSub
  have hUSpec : U.IsConnectedFiniteCover := hD.regular8
  have hUs : U.IsFiniteCover := hUSpec.1
  obtain ⟨-, -, -, -, -, hNormLe, hCoordNondeg, -, hRegularAux⟩ := l.hData27 (n + 1) X U hUs
  obtain ⟨c, hcProp, hFree⟩ := hD.free
  have hAlphaAux : U.IsLogSumOfSquares ((c : ℝ) • U.α) := bounded_independent_derivations_nat_smul2 l.hData27 hUs hCoordNondeg c
  have hκ : U.IsDifferenceOfLogWeights κ := ⟨κ + (c : ℝ) • U.α, (c : ℝ) • U.α, hcProp, hAlphaAux, (add_sub_cancel_right _ _).symm⟩
  have hScaledPsi : U.IsDifferenceOfLogWeights ((m : ℝ) • ψ) :=
    ⟨(m : ℝ) • ψ + (c : ℝ) • U.α, (c : ℝ) • U.α, hFree, hAlphaAux, (add_sub_cancel_right _ _).symm⟩
  have hψ : U.IsAdmissibleFunction ψ := by
    have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast hD.pos.ne'
    have := Submodule.smul_mem _ (m : ℝ)⁻¹ (nonvanishing_near_cusp_of_difference2 hScaledPsi)
    rwa [smul_smul, inv_mul_cancel₀ hm0, one_smul] at this
  have hTransformed : U.IsDifferenceOfLogWeights (U.mixRows ((m : ℝ) • ψ) κ v) := difference_mixRows l.hData27 hUs hScaledPsi hκ v
  obtain ⟨hVAdmissible, hChangeMono, hNonvanish, hChangeSpec⟩ := l.change (n + 1) X U V J hUSpec hUV
  have hVs : V.IsFiniteCover := hVAdmissible.1
  obtain ⟨-, -, -, -, -, -, hVCoordNondeg, -, hVRegularAux⟩ := l.hData27 (n + 1) X V hVs
  obtain ⟨T, I, -, hTSpec, hISpec, -⟩ := hFieldArith.common (n + 1) X U V V J J hUSpec hUV hUV
  obtain ⟨-, -, hNonvanishV, hChangeV⟩ := l.change (n + 1) X V T I hVAdmissible hISpec
  have hEventually : ∀ i : Fin (M + 1), ∀ᶠ j in atTop, ((n + 1).factorial *
      dim ((U.pull (A.proj j)).boundedStepPoints ((κ + ((i : ℕ) : ℝ) • U.mixRows ((m : ℝ) • ψ) κ v) ∘ A.proj j)) : ℝ) ≤
      (A.N j).index * (U.volume3 (κ + ((i : ℕ) : ℝ) • U.mixRows ((m : ℝ) • ψ) κ v - (1 / 2 : ℝ) • ψ) + η) := fun i =>
    deep n X A U ψ _ hUSpec hD.bound hD.thetaEstimate hψ
      (difference_of_bounds_add l.hData27 hUs hκ (difference_nsmul l.hData27 hUs hTransformed i)) η hη
  have hGenus := hGenusBound n X A U V J κ θ hUSpec hκ hD.boundary.1 hD.spanning2 hD.finite hUV η hη
  obtain ⟨j, hdj, hGj⟩ := ((Filter.eventually_all.2 hEventually).and hGenus).exists
  obtain ⟨hProj, affine_pair_cover, -⟩ := hDualRed X A j
  set π := A.proj j with hπ
  set e := (A.N j).index with he
  have hcov : U.IsCoveringOfDegree π e := affine_pair_cover (n + 1) U
  obtain ⟨hChange, -, -, -, hChangePull⟩ := hChangeSpec _ π e hcov
  obtain ⟨hLowerHyp, -, -, -, hPullbackProp⟩ := hChangeV _ π e hChange
  obtain ⟨hWs, hCoverProp, -⟩ := l.cover (n + 1) X _ V π e hVs hChange
  have hePos2 : (0 : ℝ) < e := by exact_mod_cast hProj
  refine ⟨fun k => (((dim ((V.pull π).bergmanSpaceWithPotential ((k : ℝ) • (V.pull π).α)) : ℤ) : ℝ) / e), ?_, ?_, ?_⟩
  · obtain ⟨hLineBase, -, -, -, -, hLine⟩ := l.line n
    obtain ⟨-, -, -, -, -, hNo, -, -, -⟩ := l.hData27 (n + 1) _ (V.pull π) hWs
    have hLeftIndepN := hLeftIndep.pointConsequence n _ (V.pull π) 0 hWs hNo
    obtain ⟨L, hLLeft, hL2, hLRest⟩ := (hLeftIndepN.and ((hLine _ (V.pull π) hWs).and hGj)).exists
    obtain ⟨hCs, hL2Bound, -⟩ := hL2
    obtain ⟨-, -, -, -, -, hzAux, -, -, -⟩ := l.hData27 1 _ ((V.pull π).joinedRays L) hCs
    have hCoeffZero : ((V.pull π).joinedRays L).degree3 0 = 0 := by
      have := ((l.degree _ _ hCs).2.2.2.2 0 (Submodule.zero_mem _)).2.1 0
      simpa using this
    intro k hk
    have hLkBound := hLLeft k hk
    simp only [zero_add] at hLkBound
    have hEstimate := hLeftIndep.riemannRochStep _ ((V.pull π).joinedRays L) 0 k hCs hzAux hk
    simp only [zero_add] at hEstimate
    rw [iterate_fwdDiff_div (fun i => (dim ((V.pull π).bergmanSpaceWithPotential ((i : ℝ) • (V.pull π).α)) : ℤ)), hLkBound,
      Int.cast_natCast, hEstimate, hCoeffZero, hL2Bound, hCoverProp, le_div_iff₀ hePos2]
    have hGenusCastBound := hLRest
    push_cast at hGenusCastBound ⊢
    nlinarith
  · intro k hk
    have hkPos : (0 : ℝ) < k := by exact_mod_cast hk
    set t : ℝ := -(2 * n + 4) / k with ht
    have hAlphaInV : V.IsLogSumOfSquares U.α := hChangeMono _ hCoordNondeg
    have hφ : V.IsAdmissibleFunction (V.α + t • U.α) :=
      Submodule.add_mem _ (Submodule.subset_span hVCoordNondeg) (Submodule.smul_mem _ t (Submodule.subset_span hAlphaInV))
    have hAlphaSpec := (hFieldArith.slope_gap_input n X V hVAdmissible).2.2 U.α hAlphaInV t
    have hhom := (hFieldArith.slopeLower n X V _ hVAdmissible hφ).2.1 k hkPos
    have hSmulBound := (hFieldArith.slopeUpper n X V T I _ hVAdmissible hISpec (Submodule.smul_mem _ (k : ℝ) hφ)).1
    have hAlphaTEqU : T.α = U.α := by
      funext x
      simp only [BranchedDomain.α, hTSpec]
    have hScaledMem2 : V.IsAdmissibleFunction ((k : ℝ) • V.α) := Submodule.smul_mem _ _ (Submodule.subset_span hVCoordNondeg)
    have hLowerBound := hFieldArith.lowerBound n e X _ T π ((k : ℝ) • V.α) (hISpec.1) hLowerHyp (hNonvanishV _ hScaledMem2)
    have hcont : ContinuousOn (((k : ℝ) • V.α) ∘ π) (π ⁻¹' V.Ω) :=
      ((hVRegularAux _ hScaledMem2).1.comp hChange.1.continuousOn fun _ hx => hx)
    rw [(hPullbackProp _ hcont).2.2.1] at hLowerBound
    have hsplit : (k : ℝ) • V.α - (2 * n + 4 : ℝ) • T.α = (k : ℝ) • (V.α + t • U.α) := by
      rw [hAlphaTEqU, smul_add, smul_smul, ht, mul_div_cancel₀ _ hkPos.ne', neg_smul, sub_eq_add_neg]
    rw [hsplit, hSmulBound, hhom] at hLowerBound
    have key : (k : ℝ) ^ (n + 1) * (V.indexWeight + t * ((n + 1) * V.genericLineDegree U.α)) =
        (k : ℝ) ^ (n + 1) * V.indexWeight - (2 * n + 4) * k ^ n * ((n + 1) * V.genericLineDegree U.α) := by
      rw [ht, pow_succ]
      field_simp
      ring
    have hkPowNonneg : (0 : ℝ) ≤ (k : ℝ) ^ (n + 1) := by positivity
    beta_reduce
    rw [Int.cast_natCast, ← mul_div_assoc, le_div_iff₀ hePos2, ← key]
    have := mul_le_mul_of_nonneg_left hAlphaSpec hkPowNonneg
    have hdim : (((V.pull π).bergmanSpaceWithPotential (((k : ℝ) • V.α) ∘ π))) = (V.pull π).bergmanSpaceWithPotential ((k : ℝ) • (V.pull π).α) := rfl
    rw [hdim] at hLowerBound
    nlinarith
  · intro k hk2
    beta_reduce
    have hb := hdj ⟨k, by omega⟩
    simp only at hb
    have hNonvanishingMix : U.IsAdmissibleFunction (U.mixRows ((m : ℝ) • ψ) κ v) := nonvanishing_near_cusp_of_difference2 hTransformed
    have hScaledMem2 : V.IsAdmissibleFunction ((k : ℝ) • V.α) := Submodule.smul_mem _ _ (Submodule.subset_span hVCoordNondeg)
    have hβ : V.IsAdmissibleFunction (U.mixRows ((m : ℝ) • ψ) κ v - V.α) :=
      Submodule.sub_mem _ (hNonvanish _ hNonvanishingMix) (Submodule.subset_span hVCoordNondeg)
    have hmul := (hFieldArith.lawExists (n + 1) X _ V π e ((k : ℝ) • V.α) (U.mixRows ((m : ℝ) • ψ) κ v - V.α) h k hVAdmissible
      hChange hScaledMem2 hβ hh hVSubProp).2
    rw [← smul_add, add_sub_cancel] at hmul
    have hcont : ContinuousOn (((k : ℝ) • U.mixRows ((m : ℝ) • ψ) κ v) ∘ π) (π ⁻¹' U.Ω) :=
      ((hRegularAux _ (Submodule.smul_mem _ _ hNonvanishingMix)).1.comp hcov.1.continuousOn fun _ hx => hx)
    rw [(hChangePull _ hcont).2.2.1] at hmul
    have hsub := hD.admissible6 ((k : ℤ) * v.1, (k : ℤ) * v.2.1, (k : ℤ) * v.2.2) j
    rw [mixRows_nsmul] at hsub
    obtain ⟨hCoverBase, -, -, -, -, hCoverProp2, -⟩ := l.cover (n + 1) X _ U π e hUs hcov
    have hNonvanishingShift : U.IsAdmissibleFunction (κ + (k : ℝ) • U.mixRows ((m : ℝ) • ψ) κ v) :=
      Submodule.add_mem _ (nonvanishing_near_cusp_of_difference2 hκ) (Submodule.smul_mem _ _ hNonvanishingMix)
    have := ((l.chartAux (n + 1) _ (U.pull π) hCoverBase).2 _ (hCoverProp2 _ hNonvanishingShift)).2.1
    have hle : dim ((V.pull π).bergmanSpaceWithPotential ((k : ℝ) • (V.pull π).α)) ≤
        dim ((U.pull π).boundedStepPoints ((κ + (k : ℝ) • U.mixRows ((m : ℝ) • ψ) κ v) ∘ π)) :=
      hmul.trans (dim_mono5 hsub)
    have hle' : ((n + 1).factorial * dim ((V.pull π).bergmanSpaceWithPotential ((k : ℝ) • (V.pull π).α)) : ℝ) ≤
        e * (U.volume3 (κ + (k : ℝ) • U.mixRows ((m : ℝ) • ψ) κ v - (1 / 2 : ℝ) • ψ) + η) :=
      le_trans (by gcongr) hb
    rw [Int.cast_natCast, ← mul_div_assoc, div_le_iff₀ hePos2]
    linarith

end ArithmeticCore.MilnorWood2.Core
