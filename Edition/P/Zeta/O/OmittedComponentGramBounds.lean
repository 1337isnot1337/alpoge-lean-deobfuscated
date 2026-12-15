/- Reading edition
Bounds the transformed Gram pairing above and the original pairing below when a weighted
box sum omits the chosen component.
-/

module

public import P.Zeta.C.ConfigurationDepthProfileBounds
public import P.Zeta.G.GramBoundAgainstStabilizerFixedElements
public import P.Zeta.I.IndependentCopyCompanionApproximation
public import P.Zeta.C.CopyFrameSizeAndStabilizer
public import P.Zeta.C.CopyFrameGramLowerBound

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem gram_bounds_of_zero_weight (hH : Quantitative2.BandApproximantExists L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c → ∀ F : E.CopyFrame, (F.M : ℝ) ≤ E.Z ^ κ →
    ∀ (w : Fin F.M → ℝ≥0) (j : Fin F.M), w ≤ 1 → w j = 0 →
      pairing2 (E.S.reduce2 (F.gatheredCopy j)) (E.S.reduce2 (F.weightedCopySum w)) ≤ (E.Z ^ k)⁻¹ ∧ -(E.Z ^ k)⁻¹ ≤ pairing2 (F.gatheredCopy j) (F.weightedCopySum w) := by
  intro κ k
  obtain ⟨k', c₁, hKPrimeBound⟩ := gram_le_of_fixed_and_approx_reduction (L := L) (κ + 1) k
  obtain ⟨c₂, hHBound⟩ := approximation_stable_for_profiles hH k'
  obtain ⟨c₃, hSizeP⟩ := exists_const_size_conditions (L := L)
  obtain ⟨c₄, hCApply⟩ := combination_flat_and_norm_le (L := L) κ
  obtain ⟨applicationConstant, hFApplied⟩ := CopyFrameEstimates2.gram_le_of_joint_nondegeneracy (L := L)
  obtain ⟨c₆, hPointwise⟩ := CopyFrameEstimates2.gram_lower_of_zero_weight hH κ k
  refine ⟨max c₁ (max c₂ (max c₃ (max c₄ (max applicationConstant c₆)))), ?_⟩
  intro E hE F hM w j hw1 hwBound
  refine ⟨?_, hPointwise E (withinBounds.mono (by simp) hE) F hM w j hw1 hwBound⟩
  obtain ⟨sizeWitness, hValid, -, -⟩ := hSizeP E (withinBounds.mono (by simp) hE) F
  obtain ⟨hBoundsLeft, -⟩ := hHBound E (withinBounds.mono (by simp) hE) F
  obtain ⟨applicationWitness, -, hApplicationBound⟩ := hCApply E (withinBounds.mono (by simp) hE) F hM w hw1
  obtain ⟨Ê, hEHatBound, hApproxSpec2⟩ := hFApplied E (withinBounds.mono (by simp) hE) F j
  have hZ2 : (2 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hundred_le
  have hm1 : (1 : ℝ) ≤ F.m := by exact_mod_cast F.hOneLeM6
  have hrm : (F.r : ℝ) ≤ F.m := by exact_mod_cast F.r_le
  have hmLeZ : (F.m : ℝ) ≤ E.Z := F.m_le_Z
  have hcard : (Fintype.card Unit : ℝ) ≤ E.Z ^ (κ + 1) := by
    simp only [Fintype.card_unit, Nat.cast_one]
    exact one_le_pow₀ (by linarith)
  have hTwoRLeZCube : ((2 * F.r : ℕ) : ℝ) ≤ E.Z ^ 3 := by
    have h4 : (4 : ℝ) ≤ E.Z ^ 2 := by nlinarith
    have hTwoZLeZCube : 2 * E.Z ≤ E.Z ^ 3 := by
      have : E.Z ^ 3 = E.Z * E.Z ^ 2 := by ring
      rw [this]
      nlinarith
    push_cast
    linarith
  have hUnitFamily : E.jointlyNondegenerate (fun _ : Unit => E.addLiftedResidues F.X (F.coords3 j)) :=
    Locality.nondegenerate_comp_equiv ((nondegenerate_digit_families F).2.2.1 j) (Equiv.funUnique Unit _).symm
  have key := hKPrimeBound E (withinBounds.mono (by simp) hE) (ν := Unit) F.m (2 * F.r) (fun _ => F.c) (fun _ => F.q)
    (fun _ => E.addLiftedResidues F.X (F.coords3 j)) (fun _ => Ê) (fun ω => (F.X ω, fun i : {i : Fin F.M // i ≠ j} => F.coords3 i.1 ω))
    (F.weightedCopySum w) hcard hmLeZ hTwoRLeZCube (fun _ => sizeWitness F.c (by simp) F.q (by simp)) (fun _ => hBoundsLeft)
    (fun _ => hValid F.q (by simp)) hUnitFamily hEHatBound (fun _ => hApproxSpec2) applicationWitness hApplicationBound (CopyFrameEstimates2.fixed_by_stabilizer_of_zero_weight E F w j hwBound)
  have hsum : E.combinedOutput (fun _ : Unit => F.c) (fun _ => F.q) (fun _ => E.addLiftedResidues F.X (F.coords3 j)) = F.gatheredCopy j := by
    simp only [combinedOutput, Finset.univ_unique, finsetBoxSum_singleton, CopyFrame.gatheredCopy]
  rw [hsum] at key
  exact key

end ZetaTheory.ZeroDensityData2

end
