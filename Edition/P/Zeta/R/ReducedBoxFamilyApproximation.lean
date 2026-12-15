/- Reading edition
Establishes an approximation using reduced box coordinates whose error remains bounded by
an inverse power of T after adding a common partition element.
-/

module

public import P.Zeta.S.ShearedBoxFamilies
public import P.Zeta.C.CellStableGradedFamily
public import P.ZeroEstimates.D.DyadicBandProfilesAndScaleParameters
public import P.ZeroEstimates.C.ComponentStatementsForMainAssembly
public import P.Zeta.L.LevelInductionHypotheses
public import P.Zeta.R.RefinedScaleExistence
public import P.Zeta.S.ShiftedFamilyApproximationBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.IsAdmissibleZeta.ShearedFamilyPartitionBounds

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.IsAdmissibleZeta

theorem exists_reduced_box_family_approx (hS : BandApproximantExists) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), ScaleConditions2 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl Rest σ : Type} [Fintype Pl] [Fintype Rest] [Fintype σ] [DecidableEq σ] (e : PairDecomposition Pl Rest σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      LevelInductionData c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.VanishingWeights sc (Q α) (st α)) (u : ℤ), (|u| : ℝ) ≤ H →
      ∀ (B' : SampleDomain → Box Q) (Z : SampleDomain → Box N), Uniform2 (pair2 B' Z) →
        ∃ (Q₂ : σ → ℕ) (_ : ∀ α, NeZero (Q₂ α)) (D : SampleDomain → Box Q₂) (a₂ : w.A.M.F),
          Uniform2 (fun o => (B' o, Z o, D o)) ∧ a₂.mean2 = 0 ∧
          Invariant2 (pair2 (fun o => D o + (fun α => ((B' o α).val : ZMod (Q₂ α)))) Z) a₂ ∧
          dist ((shearedFamily e (fun α => (J α).toRationalApproximantFamily.toStructuralData) u).Y (fun o => liftAdd (B' o) (Z o)) ⊞₂
              partitionValue w.A.toEquivariantModel D) (a₂ ⊞₂ partitionValue w.A.toEquivariantModel D) ≤ (sc.T ^ c₁)⁻¹ := by
  obtain ⟨cS, hN⟩ := ZetaTheory.IsAdmissibleZeta.ShearedOrthogonality.shifted_family_dist_le_inv_pow hS c₁
  obtain ⟨auxiliaryOffset, hC⟩ := ZetaTheory.IsAdmissibleZeta.exists_refined_scale hS (max cS 1) (le_max_right _ _)
  refine ⟨max cS auxiliaryOffset, fun c hc w sc g hR hG Pl Rest σ _ _ _ _ e st m l L q₀ N Q _ _ H hLevelSet J u hu B' Z hPairNondeg => ?_⟩
  obtain ⟨sc₂, Q₂, hQ₂, J₂, hω, hn, hlo, hY, hT, he, hG₂, hτ, hR₂, hExp, hLogLt, hGapLe⟩ :=
    hC c (le_of_max_le_right hc) w sc g hR hG e st m l L q₀ N Q H hLevelSet
  have hle : ∀ α, (Q α : ℝ) * sc.T ^ c ≤ Q₂ α := by
    intro α
    have hpos : (0 : ℝ) < Q α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q α))
    have hQLeExp : (Q α : ℝ) ≤ Real.exp (sc.T / 100) := by
      rw [← Real.exp_log hpos]; exact Real.exp_le_exp.mpr (hLevelSet.hLogQLe6 α)
    have hTPowNonneg : (0 : ℝ) ≤ sc.T ^ c := pow_nonneg (by linarith [sc.hundred_le_T]) c
    exact (mul_le_mul_of_nonneg_right hQLeExp hTPowNonneg).trans (hExp α)
  obtain ⟨D, hD, hDIndepPair⟩ := exists_nondegenerate_indep (Box Q₂) hPairNondeg.1
  have hP : Uniform2 (pair2 D (pair2 B' Z)) := nondegenerate_pair_iff.2 ⟨hD, hPairNondeg, hDIndepPair⟩
  have hU : Uniform2 (fun o => (B' o, Z o, D o)) :=
    hP.comp (uniform_fibers_equiv ((Equiv.prodComm _ _).trans (Equiv.prodAssoc _ _ _)))
  have hTranslatedIndep := Indep.shearMatrix hD hDIndepPair
    (fun boxPair : Box Q × Box N => Equiv.addRight (fun α => ((boxPair.1 α).val : ZMod (Q₂ α))))
  have hV : Uniform2 (pair2 (fun o => D o + fun α => ((B' o α).val : ZMod (Q₂ α))) Z) :=
    nondegenerate_pair_iff.2 ⟨hTranslatedIndep.1, Locality.nondegenerate_snd_of_pair hPairNondeg,
      Indep.mono hTranslatedIndep.2 (Locality.factors_through_self _) (Locality.determined_comp (pair2 B' Z) (fun boxPair : Box Q × Box N => boxPair.2))⟩
  have hW : Uniform2 (fun o => liftAdd (D o + fun α => ((B' o α).val : ZMod (Q₂ α))) (Z o)) :=
    hV.comp shiftAdd_isBalanced
  refine ⟨Q₂, hQ₂, D, (shearedFamily e (fun α => (J₂ α).toRationalApproximantFamily.toStructuralData) u).Y
    (fun o => liftAdd (D o + fun α => ((B' o α).val : ZMod (Q₂ α))) (Z o)), hU,
    (shearedFamily e (fun α => (J₂ α).toRationalApproximantFamily.toStructuralData) u).mean _ hW, ?_, ?_⟩
  · exact Invariant2.mono ((shearedFamily e (fun α => (J₂ α).toRationalApproximantFamily.toStructuralData) u).fix _ hW)
      (fun o o' h => congrArg (fun p : Box Q₂ × Box N => liftAdd p.1 p.2) h)
  · exact hN c (le_of_max_le_left hc) w sc g hR hG e st m l L q₀ N Q H hLevelSet J u hu sc₂ Q₂ J₂
      hω hn hlo hY hT he hG₂ hτ (max cS 1) (le_max_left _ _) hR₂ hle hLogLt hGapLe B' Z D hU

end ZetaTheory.IsAdmissibleZeta.ShearedFamilyPartitionBounds
