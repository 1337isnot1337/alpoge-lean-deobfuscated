/- Reading edition
Uses determinant-one matrices with pairwise independent first rows to bound a support
fiber limit distance by individual approximation errors, a cardinality term, tolerance,
and a first-moment correction.
-/

module

public import P.Zeta.H.HeightBoundStatements
public import P.ZeroEstimates.U.UnimodularMatrixFiberInterpolation
public import P.ZeroEstimates.F.FiniteBasicGenericFiber

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZetaTheory.GridApproximation.RenamingEquivariance
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 ZeroEstimates.Field.Quantitative2.MatrixCombinationDistance

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
open Classical in
theorem dist_support_fiber_limit_le (w : Setup2 L) (ω : PrimeWeights2) {S δ : ℝ} (hS : 100 ≤ S) (hω : w.Support2 ω)
    (hc : w.supportedSet ≤ S) (hδ : 1 / S ≤ δ) (hδ₁ : δ ≤ 1) {k : ℕ}
    (mappedLift : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L)) (hDetOne5 : ∀ v, (mappedLift v).det = 1)
    (hap : Pairwise fun v v' => mappedLift v 0 0 * mappedLift v' 0 1 - mappedLift v 0 1 * mappedLift v' 0 0 ≠ 0) {Hn houseBound2 : ℕ}
    (hH : ∀ v i j, NumberField.house ((mappedLift v i j : 𝓞 L) : L) ≤ Hn) (hOneLeHn4 : 1 ≤ Hn) (hLogBound28 : Real.log Hn ≤ S)
    (s₀ : 𝓞 L) (hs₀ : NumberField.house ((s₀ : 𝓞 L) : L) ≤ houseBound2) (hoff : ∀ v, mappedLift v 0 0 * s₀ + mappedLift v 0 1 ≠ 0)
    {C : ℝ} (hC : 0 ≤ C) (hHouseBound8 : ZetaTheory.GridApproximation.Scatter.heightBoundAtShift w.toLocalExpansionData k Hn houseBound2 C)
    {y : Fin k → w.W.M.F} {R : ℝ} {B : Fin k → ℝ} (hy : ∀ v, w.IsRat (y v) R (B v)) (hR : 0 ≤ R)
    (hρ : (k : ℝ) * (R + 3) ≤ S) (hB : ∑ v, B v ≤ S) (hΛ : S ^ 20 ≤ ω.Λ) :
    ∃ x, w.IsRat x (k * (R + 3) + 2 * k)
        (∑ v, B v + C * ∑ v, (norm2 (y v) + 2) ^ 2 + C * (R + 3) * Real.log (2 * (R + 3))) ∧
      ω.ForMostGoodPrimes δ fun P => ∀ hP : P ∈ w.SubFamily, ∀ nd : Fin k → OnePoint (algClosureZMod P), Function.Injective nd →
        (∀ v, w.ι P hP (mappedLift v 0 0) * (LocalModels.point2 (nd v)).1 + w.ι P hP (mappedLift v 0 1) * (LocalModels.point2 (nd v)).2 = 0) →
        ∀ s : OnePoint (algClosureZMod P), s ∉ Set.range nd → (LocalModels.point2 s).1 = (LocalModels.point2 s).2 * w.ι P hP s₀ →
        ∀ z : OnePoint (algClosureZMod P) → (w.A.res P).M.F,
          dist (w.reduce2 P x) (supportFiberLimit (P : ℕ) (Finset.univ.image nd) z s) ≤
            ∑ v, dist (w.reduce2 P (y v)) (z (nd v)) + 2 * k + δ + |∑ v, (z (nd v)).mean2| := by
  classical
  have hSubUnitEqOne2 : mass2 (w.W.M.Sub Unit) = 1 := ForwardStep.mass_eq_one w.W
  have hValNonneg : (0 : ℝ) ≤ w.supportedSet := by linarith [w.growthBound4.hundred]
  have hRNonneg : 0 ≤ R := hR
  have hkNonneg : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  set R' : ℕ := ⌈R⌉₊ + 2 with hR'
  have hRPrimeLeRAddThree : (R' : ℝ) ≤ R + 3 := by
    have := Nat.ceil_lt_add_one hRNonneg
    rw [hR']; push_cast; linarith
  have hTwoLeRPrime : (2 : ℝ) ≤ R' := by
    have : (0 : ℝ) ≤ (⌈R⌉₊ : ℝ) := Nat.cast_nonneg _
    rw [hR']; push_cast; linarith
  have hOneLeRPrime : 1 ≤ R' := by rw [hR']; omega
  have hkRPrimeLe : (k : ℝ) * R' ≤ k * (R + 3) := mul_le_mul_of_nonneg_left hRPrimeLeRAddThree hkNonneg
  have hExistsU : ∀ v, ∃ u : w.W.M.F, w.isFiniteBasic u ∧ IsDiscreteBounded u 1 (R' : ℝ) ∧ w.integratedScore u ≤ B v ∧ dist u (y v) ≤ 2 ∧
      |u.mean2| ≤ 2 := by
    intro v
    obtain ⟨u, h1, h2, h3, h4, h5⟩ := Ext.IsRat.discretize (hy v) (δ := 1) (R' := (R' : ℝ)) one_pos
      (by rw [hR']; push_cast; have := Nat.le_ceil R; linarith)
    exact ⟨u, h1, h2, h3, by linarith, by linarith⟩
  choose lifted2 hFinite7 hInt7 hLiftLe3 hDist11 hNormLeTwo using hExistsU
  have hNatBound : ∀ {K : Type} [Field K] {M : FiniteRankModel.{0} K} (u : M.F), IsDiscreteBounded u 1 (R' : ℝ) → LocalModels.IsIntegerStep u R' := by
    intro K _ M u hu
    obtain ⟨hs, hr⟩ := hu
    refine ⟨fun a => by simpa using hs a, hr.1, ?_⟩
    simpa using hr.2 ((R' : ℝ) + 1) (by linarith)
  have hint : ∀ v, LocalModels.IsIntegerStep (lifted2 v) R' := fun v => hNatBound _ (hInt7 v)
  have hNatCoordLe : ∀ v, norm2 (lifted2 v) ≤ norm2 (y v) + 2 := by
    intro v
    have h1 : norm2 (lifted2 v) = dist (lifted2 v) 0 := rfl
    have h2 : norm2 (y v) = dist (y v) 0 := rfl
    rw [h1, h2]
    linarith [dist_triangle (lifted2 v) (y v) 0, hDist11 v]
  have hDetEqOne : ∀ v, (toF (𝔽 := L) (mappedLift v)).det = 1 := by
    intro v
    have h1 := (algebraMap (𝓞 L) L).map_det (mappedLift v)
    rw [RingHom.mapMatrix_apply, hDetOne5 v, map_one] at h1
    simpa [toF] using h1.symm
  obtain ⟨E, hEzEq, hMappedLiftEq, hEq, hBounds, hEAux⟩ : ∃ E : w.ExpansionData k, (∀ v, E.z v = lifted2 v) ∧ E.mappedLift = mappedLift ∧
      E.H = Hn ∧ (∀ v, E.R v = R') ∧ ∀ v, E.g v = toF (𝔽 := L) (mappedLift v) :=
    ⟨{ g := fun v => toF (𝔽 := L) (mappedLift v)
       det := fun v => by rw [hDetEqOne v]; exact one_ne_zero
       pairwise_first_rows_independent := fun v v' hvw h => hap hvw (by
         have h2 : (((mappedLift v 0 0 * mappedLift v' 0 1 - mappedLift v 0 1 * mappedLift v' 0 0 : 𝓞 L)) : L) = 0 := by
           simp only [toF, Matrix.map_apply] at h
           push_cast
           rw [h]; ring
         exact_mod_cast h2)
       z := lifted2
       R := fun _ => R'
       int := hint
       mappedLift := mappedLift
       cast := fun _ => rfl
       one := hDetOne5
       fin := hFinite7
       H := Hn
       one_le := hOneLeHn4
       bound := hH }, fun _ => rfl, rfl, rfl, fun _ => rfl, fun _ => rfl⟩
  set q : L × L := (((s₀ : 𝓞 L) : L), (1 : L)) with hq
  have hQNeZero : q ≠ 0 := by
    intro h0
    have h1 := congrArg Prod.snd h0
    simp [hq] at h1
  have hAdapted : E.IsAdapted q := by
    refine ⟨hQNeZero, fun v => ?_⟩
    intro h0
    apply hoff v
    have h2 : ((mappedLift v 0 0 * s₀ + mappedLift v 0 1 : 𝓞 L) : L) = 0 := by
      push_cast
      simpa [LocalModels.Data2.ratio_scalar_descends, hEAux, toF, hq] using h0
    exact_mod_cast h2
  have hFiberEstimate := HeightBounds18.finite_basic_data_fiber w.toLocalExpansionData E hAdapted
  set F := E.eval2 q with hF
  have hGenericFiberEq : E.supportFiltration.eval2 q = F := support_generic_fiber_of_adapted E.toData2 hAdapted
  have hFiberRadius : IsBoundedBy F E.degree2 := by
    rw [← hGenericFiberEq]; exact bounded_of_integerStep2 (LocalModels.Data2.supportFiltration_eval_boundedBy E.toData2 hQNeZero)
  have hTotalRadiusEq : (E.degree2 : ℝ) = k * R' := by simp [LocalModels.Data2.degree2, hBounds]
  have hSumHeightLe : ∑ v, w.integratedScore (E.z v) ≤ ∑ v, B v := Finset.sum_le_sum fun v _ => by rw [hEzEq v]; exact hLiftLe3 v
  have hRadiusNonneg : (0 : ℝ) ≤ E.degree2 := Nat.cast_nonneg _
  have hRadiusLeS : (E.degree2 : ℝ) ≤ S := by rw [hTotalRadiusEq]; linarith
  have hw := Ext.IsRat.center2 hFiberEstimate hFiberRadius
  have hOneLeHn : (1 : ℝ) ≤ Hn := by exact_mod_cast hOneLeHn4
  have hFiberHeightLe : w.integratedScore F ≤
      ∑ v, B v + C * ∑ v, (norm2 (y v) + 2) ^ 2 + C * (R + 3) * Real.log (2 * (R + 3)) := by
    have hM : w.integratedScore F ≤ ∑ v, w.integratedScore (E.z v) + C * ∑ v, norm2 (E.z v) ^ 2 +
        C * (R' : ℝ) * Real.log (2 * (R' : ℝ)) :=
      hHouseBound8 E s₀ R' hEq.le hs₀ hAdapted hOneLeRPrime (fun v => by rw [hEzEq v]; exact hint v)
    have hN : ∑ v, norm2 (E.z v) ^ 2 ≤ ∑ v, (norm2 (y v) + 2) ^ 2 := by
      refine Finset.sum_le_sum fun v _ => ?_
      rw [hEzEq v]
      have h0 : (0 : ℝ) ≤ norm2 (lifted2 v) := by
        have h1 : norm2 (lifted2 v) = dist (lifted2 v) 0 := rfl
        rw [h1]; exact dist_nonneg
      nlinarith [hNatCoordLe v, h0]
    have hL : (R' : ℝ) * Real.log (2 * (R' : ℝ)) ≤ (R + 3) * Real.log (2 * (R + 3)) := by
      have hLogRadiusNonneg : 0 ≤ Real.log (2 * (R' : ℝ)) := Real.log_nonneg (by linarith)
      have hl : Real.log (2 * (R' : ℝ)) ≤ Real.log (2 * (R + 3)) :=
        Real.log_le_log (by linarith) (by linarith)
      calc (R' : ℝ) * Real.log (2 * (R' : ℝ)) ≤ (R + 3) * Real.log (2 * (R' : ℝ)) :=
            mul_le_mul_of_nonneg_right hRPrimeLeRAddThree hLogRadiusNonneg
        _ ≤ (R + 3) * Real.log (2 * (R + 3)) := mul_le_mul_of_nonneg_left hl (by linarith)
    have h1 : C * ∑ v, norm2 (E.z v) ^ 2 ≤ C * ∑ v, (norm2 (y v) + 2) ^ 2 := mul_le_mul_of_nonneg_left hN hC
    have h2 : C * (R' : ℝ) * Real.log (2 * (R' : ℝ)) ≤ C * (R + 3) * Real.log (2 * (R + 3)) := by
      rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_left hL hC
    linarith only [hM, hSumHeightLe, h1, h2]
  have hFirstMomentEq : F.mean2 = ∑ v, (lifted2 v).mean2 := by
    rw [← hGenericFiberEq, LocalModels.Data2.supportFiltration_degree_eq_sum E.toData2 hQNeZero]; simp only [hEzEq]
  have hAbsFirstMomentLe : |F.mean2| ≤ 2 * k := by
    rw [hFirstMomentEq]
    calc |∑ v, (lifted2 v).mean2| ≤ ∑ v, |(lifted2 v).mean2| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _v : Fin k, (2 : ℝ) := Finset.sum_le_sum fun v _ => hNormLeTwo v
      _ = 2 * k := by simp [mul_comm]
  have hrange : (E.degree2 : ℝ) + |F.mean2| ≤ k * (R + 3) + 2 * k := by
    rw [hTotalRadiusEq]; linarith [hkRPrimeLe, hAbsFirstMomentLe]
  refine ⟨F.center2, Ext.IsRat.mono hw hrange hFiberHeightLe, ?_⟩
  obtain ⟨reductionDefect, hDefectBound, hReductionAux, hReductionEstimate⟩ := w.growthBound4.goodReduction E
  have hDeltaPos : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  set X : ℝ := 2 * E.degree2 * (∑ v, w.integratedScore (E.z v) + w.supportedSet * E.degree2 ^ 2 * Real.log (2 * E.H * E.degree2)) with hX
  set cardD : ℝ := (Fintype.card w.D : ℝ) with hDegreeLe
  have hCardDPos : 0 < cardD := by
    haveI := w.ω.index_nonempty
    rw [hDegreeLe]; exact_mod_cast Fintype.card_pos
  have hCardDLeS : cardD ≤ S := le_trans w.growthBound4.filtrationScore_le_genericInner hc
  have hCardDMulXLe : cardD * X ≤ 2 * S ^ 2 * (S + 3 * S ^ 4) := by
    have hr1 : (E.degree2 : ℝ) = 0 ∨ 1 ≤ (E.degree2 : ℝ) := by
      rcases Nat.eq_zero_or_pos E.degree2 with h | h
      · left; exact_mod_cast h
      · right; exact_mod_cast h
    have hOneLeHeight : (1 : ℝ) ≤ E.H := by rw [hEq]; exact hOneLeHn
    have hlH : Real.log (E.H : ℝ) ≤ S := by rw [hEq]; exact hLogBound28
    exact mul_log_expression_le hS hc hCardDPos.le hCardDLeS hRadiusNonneg hr1 hRadiusLeS (hSumHeightLe.trans hB) hOneLeHeight hlH
  let f : Place2 L → ℝ := fun r => 16 * E.degree2 * reductionDefect r / δ ^ 2
  let g : Nat.Primes → ℝ := fun P => if hP : P ∈ w.SubFamily then f (w.primePoint P hP) else 0
  have hg0 : ∀ P, 0 ≤ g P := fun P => by
    simp only [g]
    split_ifs
    · have := hDefectBound (w.primePoint P ‹_›); positivity
    · exact le_rfl
  have hWeightedLogSumLe : ∑ P ∈ ω.S, g P * Real.log P ≤ 16 * E.degree2 * (cardD * X) / δ ^ 2 := by
    let pa : ω.S → Place2 L := fun P => w.primePoint P.1 (hω (Finset.mem_coe.2 P.2))
    have hpa : Function.Injective pa := by
      intro a b hab
      have : (pa a).1.P = (pa b).1.P := by rw [hab]
      exact Subtype.ext this
    have key : ∀ P ∈ ω.S.attach, g P.1 * Real.log P.1 = cardD * (f (pa P) * w.logPrimeWeight (pa P)) := by
      intro P _
      have hP : P.1 ∈ w.SubFamily := hω (Finset.mem_coe.2 P.2)
      have hwt : w.logPrimeWeight (pa P) = Real.log (P.1 : ℕ) / cardD := rfl
      have hgEq4 : g P.1 = f (pa P) := by simp only [g, dif_pos hP]; rfl
      rw [hwt, hgEq4, mul_comm cardD, mul_assoc, div_mul_cancel₀ _ hCardDPos.ne']
    calc ∑ P ∈ ω.S, g P * Real.log P = ∑ P ∈ ω.S.attach, g P.1 * Real.log P.1 :=
          (Finset.sum_attach ω.S (fun P => g P * Real.log P)).symm
      _ = ∑ P ∈ ω.S.attach, cardD * (f (pa P) * w.logPrimeWeight (pa P)) := Finset.sum_congr rfl key
      _ = cardD * ∑ r ∈ ω.S.attach.image pa, f r * w.logPrimeWeight r := by
          rw [← Finset.mul_sum, Finset.sum_image (fun a _ b _ h => hpa h)]
      _ = cardD * (16 * E.degree2 / δ ^ 2 * ∑ r ∈ ω.S.attach.image pa, reductionDefect r * w.logPrimeWeight r) := by
          congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => ?_
          simp only [f]
          ring
      _ ≤ cardD * (16 * E.degree2 / δ ^ 2 * X) := by
          gcongr
          exact hReductionAux _
      _ = 16 * E.degree2 * (cardD * X) / δ ^ 2 := by ring
  refine PrimeWeights2.ForMostGoodPrimes.mono ω (PrimeWeights2.forMost_lt_of_weighted_log_sum ω g hg0 (K := 1) one_pos hWeightedLogSumLe)
    (scaled_ratio_le_delta hS hδ hRadiusNonneg hRadiusLeS hCardDMulXLe hΛ) ?_
  intro P _ hgEq4 hP nd hinj hnd s hs hSite z
  set pr := w.primePoint P hP
  have hfP : 16 * (E.degree2 : ℝ) * reductionDefect pr / δ ^ 2 < 1 := by
    have := hgEq4
    simp only [g, dif_pos hP] at this
    exact this
  have hScaledDefectLt : 4 * (E.degree2 : ℝ) * reductionDefect pr < (δ / 2) ^ 2 := by
    have h1 : 16 * (E.degree2 : ℝ) * reductionDefect pr < δ ^ 2 := by
      rwa [div_lt_one (by positivity)] at hfP
    have h2 : (δ / 2) ^ 2 = δ ^ 2 / 4 := by ring
    rw [h2]
    linarith only [h1]
  have hReductionEq : ∀ u : w.W.M.F, w.reduce2 P u = w.restrictValue pr u := fun u => by
    unfold Setup2.reduce2; rw [dif_pos hP]; rfl
  have hMappedRowNonzero : ∀ v, w.ι P hP (mappedLift v 0 0) ≠ 0 ∨ w.ι P hP (mappedLift v 0 1) ≠ 0 := by
    intro v
    by_contra hc
    push_neg at hc
    have h1 := congrArg (w.ι P hP) ((Matrix.det_fin_two (mappedLift v)).symm.trans (hDetOne5 v))
    simp [hc.1, hc.2] at h1
  obtain ⟨c, hc0, hcs⟩ := exists_smul_of_cross_mul_eq (q₁ := w.ι P hP s₀) (q₂ := (1 : algClosureZMod P))
    (Or.inr one_ne_zero) (by rw [mul_one]; exact hSite)
  have hMappedEvalNeZero : ∀ v, w.ι P hP (mappedLift v 0 0) * w.ι P hP s₀ + w.ι P hP (mappedLift v 0 1) * 1 ≠ 0 := by
    intro v h0
    apply hs
    refine ⟨v, eq_of_common_linear_relation (hMappedRowNonzero v) (hnd v) ?_⟩
    rw [hcs]
    simp only [Prod.smul_mk, smul_eq_mul]
    linear_combination c * h0
  have hMappedRowsPairwise : Pairwise fun v v' => w.ι P hP (mappedLift v 0 0) * w.ι P hP (mappedLift v' 0 1) ≠
      w.ι P hP (mappedLift v 0 1) * w.ι P hP (mappedLift v' 0 0) := by
    intro v v' hvw hm
    apply hvw
    apply hinj
    apply eq_of_common_linear_relation (hMappedRowNonzero v) (hnd v)
    have hw := hnd v'
    rcases hMappedRowNonzero v' with ha | hb
    · apply mul_left_cancel₀ ha
      linear_combination w.ι P hP (mappedLift v 0 0) * hw - (LocalModels.point2 (nd v')).2 * hm
    · apply mul_left_cancel₀ hb
      linear_combination (LocalModels.point2 (nd v')).1 * hm + w.ι P hP (mappedLift v 0 1) * hw
  have hMappedDetOne : ∀ v, ((mappedLift v).map (w.ι P hP)).det = 1 := by
    intro v
    have h1 := (w.ι P hP).map_det (mappedLift v)
    rw [RingHom.mapMatrix_apply, hDetOne5 v, map_one] at h1
    exact h1.symm
  let E' : LocalModels.Data2 (w.A.res P).M k :=
    { g := fun v => (mappedLift v).map (w.ι P hP)
      det := fun v => by rw [hMappedDetOne v]; exact one_ne_zero
      pairwise_first_rows_independent := hMappedRowsPairwise
      z := fun v => w.restrictValue pr (lifted2 v)
      R := fun _ => R'
      int := fun v => hNatBound _ ((LocalExpansionData.reduce_range_and_grid w.toLocalExpansionData pr).2 (hInt7 v)) }
  have hReductionData : E.IsReduction pr E' := by
    refine ⟨fun v => ?_, fun v => ?_, ?_⟩
    · show (mappedLift v).map (w.ι P hP) = (E.mappedLift v).map (w.ι P hP)
      rw [hMappedLiftEq]
    · show w.restrictValue pr (lifted2 v) = w.restrictValue pr (E.z v)
      rw [hEzEq v]
    · funext v
      exact (hBounds v).symm
  have hMappedAdapted : E'.IsAdapted (w.ι P hP s₀, (1 : algClosureZMod P)) := by
    refine ⟨?_, fun v => hMappedEvalNeZero v⟩
    intro h0
    have h1 := congrArg Prod.snd h0
    simp at h1
  have e2 : pr.1.ι (1 : 𝓞 L) = (1 : algClosureZMod P) := map_one _
  have hReducedAdapted : E'.IsAdapted (pr.1.ι s₀, pr.1.ι (1 : 𝓞 L)) := by
    rw [e2]; exact hMappedAdapted
  have hFiberDistLt : dist (w.restrictValue pr F) (E'.eval2 (w.ι P hP s₀, (1 : algClosureZMod P))) < δ / 2 := by
    have h := (hReductionEstimate pr E' hReductionData).2 (s₀, 1) hReducedAdapted
    have hCastOne : (((1 : 𝓞 L)) : L) = (1 : L) := map_one _
    have h' : dist (w.restrictValue pr F) (E'.eval2 (w.ι P hP s₀, (1 : algClosureZMod P))) ^ 2 ≤ 4 * E.degree2 * reductionDefect pr := by
      rw [hF, hq, ← e2, ← hCastOne]; exact h
    have h0 := dist_nonneg (x := w.restrictValue pr F) (y := E'.eval2 (w.ι P hP s₀, (1 : algClosureZMod P)))
    nlinarith only [h', h0, hScaledDefectLt, hDeltaPos]
  let z' : OnePoint (algClosureZMod P) → (w.A.res P).M.F := fun u =>
    if h : ∃ v, nd v = u then w.restrictValue pr (lifted2 h.choose) else 0
  have hz' : ∀ v, z' (nd v) = w.reduce2 P (lifted2 v) := by
    intro v
    have h : ∃ v', nd v' = nd v := ⟨v, rfl⟩
    show (if h : ∃ v', nd v' = nd v then w.restrictValue pr (lifted2 h.choose) else 0) = _
    rw [dif_pos h, hinj h.choose_spec, hReductionEq]
  have hSupportFiberLimitEq : supportFiberLimit (P : ℕ) (Finset.univ.image nd) z' s = E'.eval2 (w.ι P hP s₀, (1 : algClosureZMod P)) := by
    rw [supportFiberLimit_eq_filtration (p := (P : ℕ)) (N := Finset.univ.image nd) (z := z') (s := s) E' nd
      (fun u => by simp) (fun v => ?_) (fun v => ?_)]
    · rw [hcs, support_generic_fiber_smul E' _ hc0, support_generic_fiber_of_adapted E' hMappedAdapted]
    · exact hnd v
    · exact ((hz' v).trans (hReductionEq _)).symm
  have hSubUnitEqOne : mass2 ((w.A.res P).M.Sub Unit) = 1 := ForwardStep.mass_eq_one (w.A.res P)
  have hGH : dist (w.reduce2 P F) (supportFiberLimit (P : ℕ) (Finset.univ.image nd) z s) ≤
      δ / 2 + ∑ v, (dist (w.reduce2 P (y v)) (z (nd v)) + 2) := by
    calc dist (w.reduce2 P F) (supportFiberLimit (P : ℕ) (Finset.univ.image nd) z s)
        ≤ dist (w.reduce2 P F) (supportFiberLimit (P : ℕ) (Finset.univ.image nd) z' s) +
          dist (supportFiberLimit (P : ℕ) (Finset.univ.image nd) z' s) (supportFiberLimit (P : ℕ) (Finset.univ.image nd) z s) :=
          dist_triangle _ _ _
      _ ≤ δ / 2 + ∑ u ∈ Finset.univ.image nd, dist (z' u) (z u) := by
          gcongr
          · rw [hSupportFiberLimitEq, hReductionEq]; exact hFiberDistLt.le
          · exact dist_supportFiberLimit_le (p := (P : ℕ)) (N := Finset.univ.image nd) (z := z') (z' := z) (s := s)
      _ = δ / 2 + ∑ v, dist (w.reduce2 P (lifted2 v)) (z (nd v)) := by
          rw [Finset.sum_image (fun a _ b _ h => hinj h)]
          exact congrArg (δ / 2 + ·) (Finset.sum_congr rfl fun v _ => by rw [hz' v])
      _ ≤ δ / 2 + ∑ v, (dist (w.reduce2 P (y v)) (z (nd v)) + 2) := by
          refine add_le_add_right (Finset.sum_le_sum fun (v : Fin k) _ => ?_) (δ / 2)
          have h1 : dist (w.reduce2 P (lifted2 v)) (w.reduce2 P (y v)) ≤ 2 := by
            rw [hReductionEq, hReductionEq]; exact (LocalExpansionData.lipschitz_reduce w.toLocalExpansionData pr _ _).trans (hDist11 v)
          have h2 := dist_triangle (w.reduce2 P (lifted2 v)) (w.reduce2 P (y v)) (z (nd v))
          linarith
  have hFirstMomentEq2 : (supportFiberLimit (P : ℕ) (Finset.univ.image nd) z s).mean2 = ∑ v, (z (nd v)).mean2 := by
    rw [firstMoment_supportFiberLimit (p := (P : ℕ)) (N := Finset.univ.image nd) (z := z) (s := s),
      Finset.sum_image (fun a _ b _ h => hinj h)]
  have hCenteredDistLe : dist (w.reduce2 P F).center2 (supportFiberLimit (P : ℕ) (Finset.univ.image nd) z s) ≤
      dist (w.reduce2 P F) (supportFiberLimit (P : ℕ) (Finset.univ.image nd) z s) +
        |(supportFiberLimit (P : ℕ) (Finset.univ.image nd) z s).mean2| := by
    set G := w.reduce2 P F
    set H := supportFiberLimit (P : ℕ) (Finset.univ.image nd) z s
    have h1 := Filtration2.dist_sq_eq_truncation_add_degree hSubUnitEqOne G.center2 H
    rw [Filtration2.truncation_idempotent hSubUnitEqOne, Filtration2.degree_truncation hSubUnitEqOne] at h1
    have h2 := Filtration2.dist_truncation_le hSubUnitEqOne G H
    have h3 := dist_nonneg (x := G.center2) (y := H.center2)
    have h4 := dist_nonneg (x := G.center2) (y := H)
    have h5 := dist_nonneg (x := G) (y := H)
    have hAbsMomentNonneg := abs_nonneg H.mean2
    have h7 := sq_abs H.mean2
    have hb2 : dist G.center2 H.center2 ^ 2 ≤ dist G H ^ 2 := by nlinarith only [h2, h3]
    have hDistSqLe : dist G.center2 H ^ 2 ≤ (dist G H + |H.mean2|) ^ 2 := by nlinarith only [h1, hb2, h7, h5, hAbsMomentNonneg]
    nlinarith only [hDistSqLe, h4, h5, hAbsMomentNonneg]
  have hReductionCenteredEq : w.reduce2 P F.center2 = (w.reduce2 P F).center2 := by
    rw [hReductionEq, hReductionEq]; exact ReductionData6.reduce_centered (Z := w.res pr) (y := F)
  calc dist (w.reduce2 P F.center2) (supportFiberLimit (P : ℕ) (Finset.univ.image nd) z s)
      = dist (w.reduce2 P F).center2 (supportFiberLimit (P : ℕ) (Finset.univ.image nd) z s) := by rw [hReductionCenteredEq]
    _ ≤ dist (w.reduce2 P F) (supportFiberLimit (P : ℕ) (Finset.univ.image nd) z s) +
        |(supportFiberLimit (P : ℕ) (Finset.univ.image nd) z s).mean2| := hCenteredDistLe
    _ ≤ δ / 2 + ∑ v, (dist (w.reduce2 P (y v)) (z (nd v)) + 2) + |∑ v, (z (nd v)).mean2| := by
        rw [hFirstMomentEq2] at *
        linarith
    _ ≤ ∑ v, dist (w.reduce2 P (y v)) (z (nd v)) + 2 * k + δ + |∑ v, (z (nd v)).mean2| := by
        rw [Finset.sum_add_distrib]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        linarith

end ZetaTheory.GridApproximation.RenamingEquivariance
