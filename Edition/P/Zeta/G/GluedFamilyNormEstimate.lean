/- Reading edition
Uses finite cone sums and Gram additivity on flat subcones to bound the norm of a glued
family at scale one.
-/

module

public import P.Zeta.B.BalancedProjectionsAndPrimeTests
public import P.Zeta.S.ShearedBoxFamilies
public import P.Zeta.P.PrimePowerApproximationConditions
public import P.ZeroEstimates.M.MixedRowsBoxSumSplitting
public import P.PrimeCoordinates.F.FixedPolarOrthogonalityAndBoxSums
public import P.Auxiliary.F.FiniteBoxSumsAndGramPairings
public import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence

@[expose] public section

open scoped NNReal

noncomputable section

namespace ZetaTheory.WeightedStepFiberCompatibility.GluedFamilyNorm

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.WeightedStepFiberCompatibility.PairedProjectionTests

private theorem sum_family_y_eq_finset_box_sum {w : ZeroEstimates.Setup2} {Γ ι : Type} [Fintype Γ] [Fintype ι] (F : ι → StructuralData w Γ)
    (X : SampleDomain → Γ) : (sumFamilies F).Y X = coneSum Finset.univ fun i => (F i).Y X := by
  unfold sumFamilies coneSum
  generalize (Finset.univ : Finset ι).toList = l
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact congrArg (fun t => (F a).Y X ⊞₂ t) ih

private theorem finset_box_sum_mem_flat_subcone {X' : Type} [MetricSpace X'] [MetricCone X'] [CompleteCATZeroSpace X'] {𝒦 : Set X'}
    (h : FlatSubcone 𝒦) {ι : Type} (s : Finset ι) {u : ι → X'} (hu : ∀ i, u i ∈ 𝒦) : coneSum s u ∈ 𝒦 := by
  unfold coneSum
  generalize s.toList = l
  induction l with
  | nil => exact h.zero
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact h.box _ (hu a) _ ih

private theorem gram_finset_box_sum2 {X' : Type} [MetricSpace X'] [MetricCone X'] [CompleteCATZeroSpace X'] {𝒦 : Set X'}
    (h : FlatSubcone 𝒦) {ι : Type} (s : Finset ι) {z : X'} (hz : z ∈ 𝒦) {u : ι → X'}
    (hu : ∀ i, u i ∈ 𝒦) : pairing2 z (coneSum s u) = ∑ i ∈ s, pairing2 z (u i) := by
  have e1 : coneSum ({()} : Finset Unit) (fun _ => z) = z := by simp [coneSum]
  have := h.inner_cone_sum_cone_sum (s := ({()} : Finset Unit)) (u := fun _ => z) (fun _ _ => hz)
    (fun i _ => hu i) (t := s)
  rw [e1] at this
  simpa using this


theorem glued_family_norm_le_scale_one {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {σ Pl Rest : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] [Fintype Rest] (e : PairDecomposition Pl Rest σ)
    {Q : σ → ℕ} [∀ α, NeZero (Q α)] [∀ α, NeZero (e.scaledModuli 1 Q α)] (ha : e.AdmissibleScale 1 Q) (hT : PrimePowerApproximation.isAdmissible2 sc)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {st' : σ → ℕ → ℝ → ℝ≥0}
    (J' : ∀ α, w.VanishingWeights sc (e.scaledModuli 1 Q α) (st' α)) (hVanishing : ∀ π, w.VanishingWeights sc (Q (e.lo π)) (st' (e.lo π)))
    (X : SampleDomain → Box (e.scaledModuli 1 Q)) (hX : Uniform2 X) :
    norm2 ((gluedFamily e ha (fun α => (J' α).toRationalApproximantFamily.toStructuralData) (fun π => (hVanishing π).toRationalApproximantFamily.toStructuralData)).Y X) ≤
      Real.sqrt (∑ α, crossEnergy sc.n (st' α) (st' α)) + Fintype.card σ * PrimePowerApproximation.lowDigitSum sc 1 := by
  classical
  have hXComponents := (nondegenerate_family_iff (E := fun α ω => X ω α)).1 hX
  have hProjNondegenerate : ∀ π, Uniform2 fun o => lowerResidueProj e (Q := Q) 1 π (X o) :=
    fun π => nondegenerate_comp_balanced (lower_residue_proj_balanced e ha π) X hX
  obtain ⟨U, hUDef⟩ : ∃ U : Pl → w.A.M.F,
      U = fun π => (J' (e.up π)).toRationalApproximantFamily.toStructuralData.Y (fun o => proj (e.up π) (X o)) := ⟨_, rfl⟩
  obtain ⟨L, hLDef⟩ : ∃ L : Pl → w.A.M.F,
      L = fun π => (hVanishing π).toRationalApproximantFamily.toStructuralData.Y (fun o => lowerResidueProj e 1 π (X o)) := ⟨_, rfl⟩
  obtain ⟨I, hId⟩ : ∃ I : Rest → w.A.M.F,
      I = fun i => (J' (e (Sum.inr i))).toRationalApproximantFamily.toStructuralData.Y (fun o => proj (e (Sum.inr i)) (X o)) :=
    ⟨_, rfl⟩
  obtain ⟨pc, hpc⟩ : ∃ pc : (Pl × Fin 2) ⊕ Rest → w.A.M.F,
      pc = Sum.elim (fun p => ![U p.1, L p.1] p.2) I := ⟨_, rfl⟩
  obtain ⟨x, hxd⟩ : ∃ x : σ → w.A.M.F, x = fun α => pc (e.symm α) := ⟨_, rfl⟩
  have hxe : ∀ k, x (e k) = pc k := fun k => by simp [hxd]
  have hXSpec : ∀ α, (x α).mean2 = 0 ∧ Invariant2 (fun ω => X ω α) (x α) ∧
      norm2 (x α) ^ 2 ≤ crossEnergy sc.n (st' α) (st' α) + 100 * sc.e * sc.T := by
    intro α
    obtain ⟨k, rfl⟩ := e.surjective α
    rw [hxe, hpc]
    rcases k with ⟨π, j⟩ | i
    · fin_cases j
      · have hu := hXComponents.1 (e (Sum.inl (π, 0)))
        simp only [Sum.elim_inl, Fin.zero_eta, Matrix.cons_val_zero, hUDef]
        refine ⟨(J' (e.up π)).toRationalApproximantFamily.toStructuralData.mean _ hu, (J' (e.up π)).toRationalApproximantFamily.toStructuralData.fix _ hu, ?_⟩
        exact sub_le_iff_le_add'.1 (abs_le.1 ((J' (e.up π)).normSq_sub_crossEnergy_le w hu)).2
      · have hu := hProjNondegenerate π
        simp only [Sum.elim_inl, Fin.mk_one, Matrix.cons_val_one, hLDef]
        refine ⟨(hVanishing π).toRationalApproximantFamily.toStructuralData.mean _ hu, ?_, ?_⟩
        · refine Invariant2.mono ((hVanishing π).toRationalApproximantFamily.toStructuralData.fix _ hu) ?_
          intro ω ω' h
          simp only [lowerResidueProj, PairDecomposition.recoveredLowerValue, Nat.mod_one, add_zero, one_mul]
          exact congrArg (fun t : ZMod (e.scaledModuli 1 Q (e.lo π)) => ((t.val : ℕ) : ZMod (Q (e.lo π)))) h
        · exact sub_le_iff_le_add'.1 (abs_le.1 ((hVanishing π).normSq_sub_crossEnergy_le w hu)).2
    · have hu := hXComponents.1 (e (Sum.inr i))
      simp only [Sum.elim_inr, hId]
      refine ⟨(J' (e (Sum.inr i))).toRationalApproximantFamily.toStructuralData.mean _ hu,
        (J' (e (Sum.inr i))).toRationalApproximantFamily.toStructuralData.fix _ hu, ?_⟩
      exact sub_le_iff_le_add'.1 (abs_le.1 ((J' (e (Sum.inr i))).normSq_sub_crossEnergy_le w hu)).2
  obtain ⟨𝒦, hFamilySpec, hmem, -⟩ := exists_flatSubcone_of_indep hXComponents.2 (fun α => ⟨polar_of_firstMoment_eq_zero (hXSpec α).1, (hXSpec α).2.1⟩)
  have hPcMem : ∀ k, pc k ∈ 𝒦 := fun k => hxe k ▸ hmem (e k)
  have hUMem : ∀ π, U π ∈ 𝒦 := fun π => by simpa [hpc] using hPcMem (Sum.inl (π, 0))
  have hLMem : ∀ π, L π ∈ 𝒦 := fun π => by simpa [hpc] using hPcMem (Sum.inl (π, 1))
  have hIm : ∀ i, I i ∈ 𝒦 := fun i => by simpa [hpc] using hPcMem (Sum.inr i)
  have hf : (gluedFamily e ha (fun α => (J' α).toRationalApproximantFamily.toStructuralData) (fun π => (hVanishing π).toRationalApproximantFamily.toStructuralData)).Y X =
      coneSum Finset.univ (fun π => U π ⊞₂ L π) ⊞₂ coneSum Finset.univ I := by
    show (sumFamilies _).Y X ⊞₂ (sumFamilies _).Y X = _
    rw [sum_family_y_eq_finset_box_sum, sum_family_y_eq_finset_box_sum, hUDef, hLDef, hId]
    rfl
  have hBoxMem2 : ∀ π, U π ⊞₂ L π ∈ 𝒦 := fun π => hFamilySpec.box _ (hUMem π) _ (hLMem π)
  have hfm : coneSum Finset.univ (fun π => U π ⊞₂ L π) ⊞₂ coneSum Finset.univ I ∈ 𝒦 :=
    hFamilySpec.box _ (finset_box_sum_mem_flat_subcone hFamilySpec _ hBoxMem2) _ (finset_box_sum_mem_flat_subcone hFamilySpec _ hIm)
  have hfx : coneSum Finset.univ (fun π => U π ⊞₂ L π) ⊞₂ coneSum Finset.univ I = coneSum Finset.univ x := by
    have h1 := hFamilySpec.cone_sum_eq_of_inner_sum_eq (s := ({()} : Finset Unit))
      (u := fun _ => coneSum Finset.univ (fun π => U π ⊞₂ L π) ⊞₂ coneSum Finset.univ I)
      (t := Finset.univ) (v := x) (fun _ _ => hfm) (fun α _ => hmem α) ?_
    · simpa [coneSum] using h1
    intro z hz
    rw [Finset.sum_singleton, hFamilySpec.add _ (finset_box_sum_mem_flat_subcone hFamilySpec _ hBoxMem2) _ (finset_box_sum_mem_flat_subcone hFamilySpec _ hIm) z hz,
      gram_finset_box_sum2 hFamilySpec _ hz hBoxMem2, gram_finset_box_sum2 hFamilySpec _ hz hIm,
      ← e.sum_comp (fun α => pairing2 z (x α))]
    simp only [hxe, Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_two, hpc, Sum.elim_inl,
      Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one]
    congr 1
    exact Finset.sum_congr rfl fun π _ => hFamilySpec.add _ (hUMem π) _ (hLMem π) z hz
  have hreg := splitPowerCoordinates hXComponents.2 (x := x) (y := x) (fun α => ⟨(hXSpec α).1, (hXSpec α).2.1⟩)
    (fun α => ⟨(hXSpec α).1, (hXSpec α).2.1⟩)
  rw [hf, hfx]
  set G := ∑ α, crossEnergy sc.n (st' α) (st' α) with hG
  set c : ℝ := (Fintype.card σ : ℝ) with hc
  obtain ⟨-, -, hTAux⟩ := hT
  have hHundredLeT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hTPos : 0 < sc.T := by linarith
  have he0 : 0 ≤ sc.e := sc.tPowInvPos.le
  have hsq : norm2 (coneSum Finset.univ x) ^ 2 ≤ G + c * (100 * sc.e * sc.T) := by
    rw [hreg.2.1, hG, hc]
    refine (Finset.sum_le_sum fun α _ => (hXSpec α).2.2).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hGNonneg : 0 ≤ G := by
    refine Finset.sum_nonneg fun α _ => Finset.sum_nonneg fun m _ => ?_
    refine MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun μ hμ => ?_
    exact div_nonneg (mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)) (le_of_lt hμ)
  have hDigitSumSqEq : PrimePowerApproximation.lowDigitSum sc 1 ^ 2 = sc.T ^ (-(2 / 3 : ℝ)) := by
    unfold PrimePowerApproximation.lowDigitSum
    rw [← Real.rpow_natCast, ← Real.rpow_mul hTPos.le]
    norm_num
  have hE : 100 * sc.e * sc.T ≤ PrimePowerApproximation.lowDigitSum sc 1 ^ 2 := by
    rw [hDigitSumSqEq]
    have h1 : 100 * sc.e * sc.T ≤ 100 * sc.T ^ (-19 : ℝ) := by
      have h2 : sc.T ^ (-19 : ℝ) = sc.T ^ (-20 : ℝ) * sc.T := by
        rw [show (-19 : ℝ) = -20 + 1 by norm_num, Real.rpow_add hTPos, Real.rpow_one]
      rw [h2]
      have := mul_le_mul_of_nonneg_right hTAux hTPos.le
      nlinarith
    have h3 : sc.T ^ (-(2 / 3 : ℝ)) = sc.T ^ (-19 : ℝ) * sc.T ^ (55 / 3 : ℝ) := by
      rw [← Real.rpow_add hTPos]
      norm_num
    have h4 : sc.T ≤ sc.T ^ (55 / 3 : ℝ) := by
      calc sc.T = sc.T ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ sc.T ^ (55 / 3 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have h5 : 0 ≤ sc.T ^ (-19 : ℝ) := Real.rpow_nonneg hTPos.le _
    rw [h3]
    nlinarith
  have hc0 : 0 ≤ c := Nat.cast_nonneg _
  have hcc : c ≤ c ^ 2 := by
    rw [hc]
    rcases Nat.eq_zero_or_pos (Fintype.card σ) with h0 | h0
    · simp [h0]
    · have : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast h0
      nlinarith
  have hLowOneNonneg : 0 ≤ PrimePowerApproximation.lowDigitSum sc 1 := Real.rpow_nonneg hTPos.le _
  have hsG := Real.sq_sqrt hGNonneg
  have hSqrtGNonneg := Real.sqrt_nonneg G
  have hNormSqBound : norm2 (coneSum Finset.univ x) ^ 2 ≤ (√G + c * PrimePowerApproximation.lowDigitSum sc 1) ^ 2 := by
    have hce : c * (100 * sc.e * sc.T) ≤ c ^ 2 * PrimePowerApproximation.lowDigitSum sc 1 ^ 2 := by
      have := mul_le_mul_of_nonneg_left hE hc0
      have hScaledDigitSumSqLe : c * PrimePowerApproximation.lowDigitSum sc 1 ^ 2 ≤ c ^ 2 * PrimePowerApproximation.lowDigitSum sc 1 ^ 2 :=
        mul_le_mul_of_nonneg_right hcc (sq_nonneg _)
      linarith
    nlinarith [mul_nonneg hSqrtGNonneg (mul_nonneg hc0 hLowOneNonneg)]
  calc norm2 (coneSum Finset.univ x) = √(norm2 (coneSum Finset.univ x) ^ 2) := (Real.sqrt_sq (normOf_nonneg _)).symm
    _ ≤ √((√G + c * PrimePowerApproximation.lowDigitSum sc 1) ^ 2) := Real.sqrt_le_sqrt hNormSqBound
    _ = √G + c * PrimePowerApproximation.lowDigitSum sc 1 := Real.sqrt_sq (by positivity)

end ZetaTheory.WeightedStepFiberCompatibility.GluedFamilyNorm
