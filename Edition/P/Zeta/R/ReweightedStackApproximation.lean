/- Reading edition
Establishes controlled approximation between reweighted glued and stacked families and
between a stack and its reconstruction from complementary coordinate projections.
-/

module

public import P.Zeta.A.ActionReweightingAndCarryDefinitions
public import P.Zeta.R.RegularizedFamilyProperties
public import P.Auxiliary.F.FiniteBoxSumsAndGramPairings
public import P.PrimeCoordinates.N.NondegenerateVariablesAndDigitRecombination
public import P.Zeta.I.IndependentSumGram
public import P.Zeta.L.LocalGluedPairDistanceEstimate
public import P.Zeta.L.LocalToGlobalGluedApproximation

@[expose] public section

open scoped NNReal

noncomputable section

namespace ZetaTheory.WeightedStepFiberCompatibility.ScaledBoxTransfer

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.WeightedStepFiberCompatibility.PairedProjectionTests

theorem fixed_by_stabilizer_finset_box_sum6 {w : ZeroEstimates.Setup2} {Γ ι : Type} {Z : SampleDomain → Γ} (s : Finset ι) (u : ι → w.A.M.F)
    (hu : ∀ i ∈ s, Invariant2 Z (u i)) : Invariant2 Z (coneSum s u) := by
  unfold coneSum
  have key : ∀ l : List ι, (∀ i ∈ l, Invariant2 Z (u i)) → Invariant2 Z ((l.map u).foldr (· ⊞₂ ·) 0) := by
    intro l
    induction l with
    | nil => intro _; exact ZetaTheory.PrimePowerApproximation.IndependentSums.fixedByStabilizer_zero Z
    | cons a l ih =>
      intro h
      simp only [List.map_cons, List.foldr_cons]
      exact (stabilizer_fixed_closed_subcone Z).1.box _ (h a (by simp)) _ (ih fun i hi => h i (by simp [hi]))
  exact key _ fun i hi => hu i (Finset.mem_toList.1 hi)

theorem parts_pair_injective {σ Pl Rest : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    [Fintype Rest] (e : PairDecomposition Pl Rest σ) {q' : σ → ℕ} :
    Function.Injective fun X : Box q' => (e.nonLowerPart X, e.maskedBox X) := by
  intro X Y h
  simp only [Prod.mk.injEq] at h
  funext α
  by_cases hα : e.isLower α
  · simpa [PairDecomposition.maskedBox, hα] using congrFun h.2 α
  · simpa [PairDecomposition.nonLowerPart, hα] using congrFun h.1 α

theorem reweighted_glued_approx_stack {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {σ Pl Rest : Type} [Fintype σ] [DecidableEq σ] [Nonempty σ] [Fintype Pl] [DecidableEq Pl]
    [Fintype Rest] {e : PairDecomposition Pl Rest σ} {q Q : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (Q α)] {a : ℕ}
    [∀ α, NeZero (e.scaledModuli a q α)] [∀ α, NeZero (e.scaledModuli a Q α)] (ha : e.AdmissibleScale a q) (hCompatible5 : e.AdmissibleScale a Q) (hALeTwo2 : a ≤ 2)
    (hT : PrimePowerApproximation.isAdmissible2 sc) (hlo : 3 ≤ sc.lo) (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {wi : ℤ} {Hn J : ℝ} (hw : 0 ≤ wi)
    (hwH : (wi : ℝ) ≤ Hn) (hOneLeHn3 : 1 ≤ Hn) (hGapBound4 : ∀ π, Hn * J * q (e.lo π) ≤ q (e.up π)) (hIndexJ : 4 ≤ J)
    (hQGrowth : ∀ π, Hn * sc.T ^ 4 * Q (e.lo π) ≤ Q (e.up π)) (hQ : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α)
    (hLogQBound4 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ)) {st' : σ → ℕ → ℝ → ℝ≥0}
    (J' : ∀ α, w.VanishingWeights sc (e.scaledModuli a Q α) (st' α)) (hVanishing : ∀ π, w.VanishingWeights sc (Q (e.lo π)) (st' (e.lo π))) :
    ControlledApprox (reweight 1 e.nonLowerPart (gluedFamily e hCompatible5 (fun α => (J' α).toRationalApproximantFamily.toStructuralData) (fun π => (hVanishing π).toRationalApproximantFamily.toStructuralData)))
      (reweight 1 e.nonLowerPart (StructuralData.stack fun α => (J' α).toRationalApproximantFamily.toStructuralData))
      (PrimePowerApproximation.lowDigitSum sc 2 * Real.sqrt (Fintype.card σ)) := by
  have hOneLeT : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have hTPos : (0 : ℝ) < sc.T := by linarith
  have hCardPlLeCardSigma : (Fintype.card Pl : ℝ) ≤ Fintype.card σ := by
    have h := Fintype.card_congr e
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at h
    exact_mod_cast (show Fintype.card Pl ≤ Fintype.card σ by omega)
  have hσ1 : (1 : ℝ) ≤ Real.sqrt (Fintype.card σ) :=
    Real.one_le_sqrt.mpr (by exact_mod_cast Fintype.card_pos)
  have hCardMulLowDigitSumLe : (Fintype.card Pl : ℝ) * PrimePowerApproximation.lowDigitSum sc 1 ≤ PrimePowerApproximation.lowDigitSum sc 2 := by
    have e1 : PrimePowerApproximation.lowDigitSum sc 1 = sc.T ^ (-(1 / 3 : ℝ)) := by unfold PrimePowerApproximation.lowDigitSum; norm_num
    have e2 : PrimePowerApproximation.lowDigitSum sc 2 = sc.T ^ (-(1 / 9 : ℝ)) := by unfold PrimePowerApproximation.lowDigitSum; norm_num
    rw [e1, e2]
    calc (Fintype.card Pl : ℝ) * sc.T ^ (-(1 / 3 : ℝ)) ≤ sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (-(1 / 3 : ℝ)) :=
          mul_le_mul_of_nonneg_right (hCardPlLeCardSigma.trans hσ) (Real.rpow_nonneg hTPos.le _)
      _ = sc.T ^ ((1 / 1000 : ℝ) + -(1 / 3)) := (Real.rpow_add hTPos _ _).symm
      _ ≤ sc.T ^ (-(1 / 9 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
  have hLowDigitSumTwoNonneg : 0 ≤ PrimePowerApproximation.lowDigitSum sc 2 := Real.rpow_nonneg hTPos.le _
  have hfin : (Fintype.card Pl : ℝ) * PrimePowerApproximation.lowDigitSum sc 1 ≤ PrimePowerApproximation.lowDigitSum sc 2 * Real.sqrt (Fintype.card σ) :=
    hCardMulLowDigitSumLe.trans (le_mul_of_one_le_right hLowDigitSumTwoNonneg hσ1)
  have hP := GluedApproximationAssembly.glued_stack_approx_of_local_bounds hCompatible5 (fun α => (J' α).toRationalApproximantFamily.toStructuralData) (fun π => (hVanishing π).toRationalApproximantFamily.toStructuralData)
    (e₁ := PrimePowerApproximation.lowDigitSum sc 1) (Real.rpow_nonneg hTPos.le _)
    (fun X hX π => LocalGluedComparison.glued_pair_dist_le_scale_one ha hCompatible5 hALeTwo2 hT hlo hσ hw hwH hOneLeHn3 hGapBound4 hIndexJ hQGrowth hQ hLogQBound4 J' hVanishing X hX π)
  intro X hX
  exact (hP X hX).trans hfin

theorem split_reconstruction_approx_stack {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {σ Pl Rest : Type} [Fintype σ] [DecidableEq σ] [Nonempty σ] [Fintype Pl] [DecidableEq Pl]
    [Fintype Rest] {e : PairDecomposition Pl Rest σ} {q Q : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (Q α)] {a : ℕ}
    [∀ α, NeZero (e.scaledModuli a q α)] [∀ α, NeZero (e.scaledModuli a Q α)] (ha : e.AdmissibleScale a q) (hCompatible5 : e.AdmissibleScale a Q) (hALeTwo2 : a ≤ 2)
    (hT : PrimePowerApproximation.isAdmissible2 sc) (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {wi : ℤ} {Hn J : ℝ} (hw : 0 ≤ wi)
    (hwH : (wi : ℝ) ≤ Hn) (hOneLeHn3 : 1 ≤ Hn) (hGapBound4 : ∀ π, Hn * J * q (e.lo π) ≤ q (e.up π)) (hIndexJ : 4 ≤ J)
    (hQGrowth : ∀ π, Hn * sc.T ^ 4 * Q (e.lo π) ≤ Q (e.up π)) (hQ : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α)
    (hLogQBound4 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ)) {st' : σ → ℕ → ℝ → ℝ≥0}
    (J' : ∀ α, w.VanishingWeights sc (e.scaledModuli a Q α) (st' α)) (hVanishing : ∀ π, w.VanishingWeights sc (Q (e.lo π)) (st' (e.lo π))) :
    ControlledApprox (doubleReweightAndCut 1 e.nonLowerPart e.maskedBox (StructuralData.stack fun α => (J' α).toRationalApproximantFamily.toStructuralData))
      (StructuralData.stack fun α => (J' α).toRationalApproximantFamily.toStructuralData)
      (PrimePowerApproximation.lowDigitSum sc 2 * Real.sqrt (Fintype.card σ)) := by
  classical
  intro X hX
  have hCoordNondegenerate : ∀ α, Uniform2 fun o => X o α := (nondegenerate_family_iff.1 hX).1
  have hXI : mutuallyIndep fun α o => X o α := (nondegenerate_family_iff.1 hX).2
  set u : σ → w.A.M.F := fun α => (J' α).toRationalApproximantFamily.toStructuralData.Y fun o => X o α with hu
  have hFixedCoord : ∀ α, Invariant2 (fun o => X o α) (u α) := fun α => (J' α).toRationalApproximantFamily.toStructuralData.fix _ (hCoordNondegenerate α)
  have hCoordInFixedPolar : ∀ α, InFixedPolar (u α) := fun α => polar_of_mean_zero_of_dimensionProduct w.A.prod ((J' α).toRationalApproximantFamily.toStructuralData.mean _ (hCoordNondegenerate α))
  obtain ⟨K, hK, hKSpec, hKN⟩ := exists_flatSubcone_of_indep hXI (x := u) fun α => ⟨hCoordInFixedPolar α, hFixedCoord α⟩
  have hy : (StructuralData.stack fun α => (J' α).toRationalApproximantFamily.toStructuralData).Y X =
      coneSum (Finset.univ.filter fun α => ¬ e.isLower α) u ⊞₂ coneSum (Finset.univ.filter fun α => e.isLower α) u := by
    have hU : (Finset.univ : Finset σ) =
        (Finset.univ.filter fun α => ¬ e.isLower α) ∪ Finset.univ.filter fun α => e.isLower α := by
      ext α; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and]; tauto
    show coneSum Finset.univ u = _
    rw [← hK.cone_sum_union (Finset.disjoint_filter.2 fun _ _ h h' => h h') fun i _ => hKSpec i]
    exact congrArg (coneSum · u) hU
  have hm : ∀ T : Finset σ, (coneSum T u).mean2 = 0 := fun T => InFixedPolar.mean2 (hKN _ (hK.finsetBoxSum_mem fun i _ => hKSpec i))
  have hsplit : Uniform2 (pair2 (fun o (i : {α // ¬ e.isLower α}) => X o i) (fun o (i : {α // ¬¬ e.isLower α}) => X o i)) :=
    Locality.nondegenerate_comp_equiv hX (Equiv.piEquivPiSubtypeProd (fun α => ¬ e.isLower α) fun α => ZMod (e.scaledModuli a Q α))
  have hI : Indep (fun o => e.nonLowerPart (X o)) (fun o => e.maskedBox (X o)) := by
    refine (nondegenerate_pair_iff.1 hsplit).2.2.mono (fun ω ω' h => ?_) (fun ω ω' h => ?_)
    · funext α; by_cases hα : e.isLower α
      · simp [PairDecomposition.nonLowerPart, hα]
      · simpa [PairDecomposition.nonLowerPart, hα] using congrFun h ⟨α, hα⟩
    · funext α; by_cases hα : e.isLower α
      · simpa [PairDecomposition.maskedBox, hα] using congrFun h ⟨α, not_not.2 hα⟩
      · simp [PairDecomposition.maskedBox, hα]
  have hx : Invariant2 (fun o => e.nonLowerPart (X o)) (coneSum (Finset.univ.filter fun α => ¬ e.isLower α) u) :=
    fixed_by_stabilizer_finset_box_sum6 _ u fun α hα => (hFixedCoord α).mono fun ω ω' h => by
      have hα' : ¬ e.isLower α := (Finset.mem_filter.1 hα).2
      simpa [PairDecomposition.nonLowerPart, hα'] using congrFun h α
  have hx' : Invariant2 (fun o => e.maskedBox (X o)) (coneSum (Finset.univ.filter fun α => e.isLower α) u) :=
    fixed_by_stabilizer_finset_box_sum6 _ u fun α hα => (hFixedCoord α).mono fun ω ω' h => by
      have hα' : e.isLower α := (Finset.mem_filter.1 hα).2
      simpa [PairDecomposition.maskedBox, hα'] using congrFun h α
  rw [regularize_Y_eq_of_split 1 (parts_pair_injective e) _ X hX hI hx hx' (hm _) (hm _) hy, dist_self]
  exact mul_nonneg (Real.rpow_nonneg (le_trans (by positivity) hT.1) _)
    (Real.sqrt_nonneg _)

end ZetaTheory.WeightedStepFiberCompatibility.ScaledBoxTransfer
