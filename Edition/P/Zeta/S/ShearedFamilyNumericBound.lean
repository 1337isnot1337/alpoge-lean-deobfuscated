/- Reading edition
Proves the elementary inequality 2((P²t⁴)⁻¹ + √(2(P²t⁴)⁻¹ + 2(P²t⁴)⁻¹s)) ≤ P⁻¹ for t ≥
100, P ≥ 1 and 0 ≤ s ≤ t, which is used to bound cell comparison errors.
-/

module

public import P.Zeta.S.ShearedBoxFamilies
public import P.Zeta.C.CellStableGradedFamily
public import P.ZeroEstimates.D.DyadicBandProfilesAndScaleParameters
public import P.ZeroEstimates.C.ComponentStatementsForMainAssembly
public import P.Zeta.L.LevelInductionHypotheses
public import P.Zeta.S.ShearedFamilyPartitionGramBound
public import P.Zeta.R.ReducedBoxFamilyApproximation
public import P.Zeta.P.ProjectedPartitionSumApproximation
public import P.Zeta.G.GradedFamilyProjection
public import P.ZeroEstimates.C.CenteredPartitionsAndIndependentGramPairs

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.IsAdmissibleZeta.ShearedCellApprox

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.IsAdmissibleZeta

theorem inv_sq_pow_sqrt_error_le_inv {t P s : ℝ} (ht : 100 ≤ t) (hP : 1 ≤ P) (hs0 : 0 ≤ s) (hs : s ≤ t) :
    2 * ((P ^ 2 * t ^ 4)⁻¹ + Real.sqrt (2 * (P ^ 2 * t ^ 4)⁻¹ + 2 * (P ^ 2 * t ^ 4)⁻¹ * s)) ≤ P⁻¹ := by
  have htPos : 0 < t := by linarith
  have hP0 : 0 < P := by linarith
  set a : ℝ := (P * t)⁻¹ with ha
  have ha0 : 0 < a := by positivity
  have hOneLePt : 1 ≤ P * t := by nlinarith
  have haLeOne : a ≤ 1 := by rw [ha]; exact inv_le_one_of_one_le₀ hOneLePt
  have hE : (P ^ 2 * t ^ 4)⁻¹ = a ^ 2 * (t ^ 2)⁻¹ := by rw [ha]; ring
  have htSqPos : 0 < t ^ 2 := by positivity
  have hb1 : (t ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
  have hb : (t ^ 2)⁻¹ * (1 + s) ≤ 1 := by
    rw [inv_mul_le_iff₀ htSqPos]
    nlinarith
  have hInvSumLeTwoASq : 2 * (P ^ 2 * t ^ 4)⁻¹ + 2 * (P ^ 2 * t ^ 4)⁻¹ * s ≤ (2 * a) ^ 2 := by
    have h3 := mul_le_mul_of_nonneg_left hb (sq_nonneg a)
    rw [hE]
    nlinarith [h3, sq_nonneg a]
  have hsq : Real.sqrt (2 * (P ^ 2 * t ^ 4)⁻¹ + 2 * (P ^ 2 * t ^ 4)⁻¹ * s) ≤ 2 * a :=
    calc Real.sqrt (2 * (P ^ 2 * t ^ 4)⁻¹ + 2 * (P ^ 2 * t ^ 4)⁻¹ * s) ≤ Real.sqrt ((2 * a) ^ 2) :=
          Real.sqrt_le_sqrt hInvSumLeTwoASq
      _ = 2 * a := Real.sqrt_sq (by positivity)
  have he : (P ^ 2 * t ^ 4)⁻¹ ≤ a := by
    rw [hE]
    calc a ^ 2 * (t ^ 2)⁻¹ ≤ a ^ 2 * 1 := mul_le_mul_of_nonneg_left hb1 (sq_nonneg a)
      _ = a * a := by ring
      _ ≤ a * 1 := mul_le_mul_of_nonneg_left haLeOne ha0.le
      _ = a := mul_one a
  have hti : 6 * t⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one htPos]
    linarith
  have hSixALeInvP : 6 * a ≤ P⁻¹ := by
    rw [ha, mul_inv]
    calc 6 * (P⁻¹ * t⁻¹) = P⁻¹ * (6 * t⁻¹) := by ring
      _ ≤ P⁻¹ * 1 := mul_le_mul_of_nonneg_left hti (inv_nonneg.2 hP0.le)
      _ = P⁻¹ := mul_one _
  linarith

theorem opposite_cell_gram_lower (hS : BandApproximantExists) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), ScaleConditions2 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl Rest σ : Type} [Fintype Pl] [Fintype Rest] [Fintype σ] [DecidableEq σ] (e : PairDecomposition Pl Rest σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      LevelInductionData c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.VanishingWeights sc (Q α) (st α)) (u : ℤ), (|u| : ℝ) ≤ H →
      ∀ (B' : SampleDomain → Box Q) (Z : SampleDomain → Box N), Uniform2 (pair2 B' Z) →
        dist ((shearedFamily e (fun α => (J α).toRationalApproximantFamily.toStructuralData) u).Y (fun o => liftAdd (B' o) (Z o)) ⊞₂
            partitionValue w.A.toEquivariantModel B')
          ((gradedComponent e (fun α => (J α).toRationalApproximantFamily.toStructuralData) u N).Y Z ⊞₂ partitionValue w.A.toEquivariantModel B') ≤ (sc.T ^ c₁)⁻¹ := by
  obtain ⟨c₂, hIp⟩ := ShearedFamilyPartitionBounds.sheared_family_partition_gram_le hS (2 * c₁ + 4)
  obtain ⟨c₃, hCThree⟩ := ShearedFamilyPartitionBounds.exists_reduced_box_family_approx hS (2 * c₁ + 4)
  refine ⟨max c₂ c₃, ?_⟩
  intro c hc w sc g hR hG Pl Rest σ _ _ _ _ e st m l L q₀ N Q _ _ H hC J u hu B' Z hPairNondeg
  have hip := hIp c (le_of_max_le_left hc) w sc g hR hG e st m l L q₀ N Q H hC J u hu B' Z hPairNondeg
  obtain ⟨Q₂, _, D, a₂, hU, ha₂, hDAux, hd⟩ :=
    hCThree c (le_of_max_le_right hc) w sc g hR hG e st m l L q₀ N Q H hC J u hu B' Z hPairNondeg
  have hT : 100 ≤ sc.T := sc.hundred_le_T
  have hOneLeT : 1 ≤ sc.T := by linarith
  have hB' : Uniform2 B' := (nondegenerate_pair_iff.1 hPairNondeg).1
  have hV : Uniform2 fun o => liftAdd (B' o) (Z o) :=
    TransferCertificate.nondegenerate_comp_balanced (shiftAdd_isBalanced (Q := Q) (N := N)) _ hPairNondeg
  set a := (shearedFamily e (fun α => (J α).toRationalApproximantFamily.toStructuralData) u).Y (fun o => liftAdd (B' o) (Z o)) with haDef2
  have ha : a.mean2 = 0 := (shearedFamily e (fun α => (J α).toRationalApproximantFamily.toStructuralData) u).mean _ hV
  have hPairCondition : Invariant2 (pair2 B' Z) a := by
    refine ((shearedFamily e (fun α => (J α).toRationalApproximantFamily.toStructuralData) u).fix _ hV).mono ?_
    intro ω ω' h
    simp only [pair2, Prod.mk.injEq] at h
    show liftAdd (B' ω) (Z ω) = liftAdd (B' ω') (Z ω')
    rw [h.1, h.2]
  have hcell : (gradedComponent e (fun α => (J α).toRationalApproximantFamily.toStructuralData) u N).Y Z = stabilizerProj Z (a ⊞₂ partitionValue w.A.toEquivariantModel B') := by
    unfold gradedComponent
    rw [StructuralData.proj_Y_eq _ B' Z hPairNondeg]
    show stabilizerProj Z (a ⊞₂ (1 : ℝ≥0) • partitionValue w.A.toEquivariantModel B') = _
    rw [one_smul]
  have hBoxConclusion := (ZetaTheory.SelectedCoordinatePairs.dist_projected_partition_sum_le w.A hU
    (fun b : Box Q => ((fun α => ((b α).val : ZMod (Q₂ α))) : Box Q₂)) ha hPairCondition ha₂ hDAux hd hip).2.2
  have hK : (Fintype.card σ : ℝ) ≤ sc.T := by
    refine hC.card_le.trans ?_
    calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
      _ = sc.T := Real.rpow_one _
  have hH : AuxiliaryTheory.PrimeCoordinates.H B' ≤ sc.T ^ 2 := by
    rw [entropy_eq_log_card_of_uniform hB', Fintype.card_pi]
    simp only [ZMod.card]
    rw [Nat.cast_prod, Real.log_prod (fun α _ => by exact_mod_cast (NeZero.ne (Q α)))]
    calc ∑ α, Real.log (Q α : ℝ) ≤ ∑ _α : σ, sc.T / 100 := Finset.sum_le_sum fun α _ => hC.hLogQLe6 α
      _ = Fintype.card σ * (sc.T / 100) := by simp
      _ ≤ sc.T ^ 2 := by nlinarith
  have hSqrtHLeT : Real.sqrt (AuxiliaryTheory.PrimeCoordinates.H B') ≤ sc.T :=
    calc Real.sqrt (AuxiliaryTheory.PrimeCoordinates.H B') ≤ Real.sqrt (sc.T ^ 2) := Real.sqrt_le_sqrt hH
      _ = sc.T := Real.sqrt_sq (by linarith)
  rw [hcell]
  refine hBoxConclusion.trans ?_
  have hTPowSplit : sc.T ^ (2 * c₁ + 4) = (sc.T ^ c₁) ^ 2 * sc.T ^ 4 := by ring
  rw [hTPowSplit]
  exact inv_sq_pow_sqrt_error_le_inv hT (one_le_pow₀ hOneLeT) (Real.sqrt_nonneg _) hSqrtHLeT

end ZetaTheory.IsAdmissibleZeta.ShearedCellApprox
