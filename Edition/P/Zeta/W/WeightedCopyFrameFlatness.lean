/- Reading edition
Uses finite box sum estimates to establish flatness, zero first moment, and a norm bound
of Zᵏ⁺¹ for weights at most one when M ≤ Zᵏ.
-/

module
public import P.Zeta.W.WeightedBoxSumCombinations
public import P.Zeta.G.GatheredPartitionSumFlatness
public import P.Zeta.N.NormBoundsForGatheredProfiles
public import P.Zeta.C.CopyFrameUniformSizeParameters
public import P.Zeta.C.CopyFrameJointNondegeneracy

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.CopyFrameEstimates.WeightedCopyFlatness
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem normFromZero_boxAdd_le {E : ZeroDensityData2 L} (x y : E.w.W.M.F) : norm2 (x ⊞₂ y) ≤ norm2 x + norm2 y := by
  have h1 : dist (x ⊞₂ y) x = norm2 y := by
    rw [dist_comm]
    exact MetricCone.dist_self_box x y
  have h2 := dist_triangle (x ⊞₂ y) x 0
  change dist (x ⊞₂ y) 0 ≤ dist x 0 + norm2 y
  linarith

theorem norm_from_zero_finset_box_sum_le3 {E : ZeroDensityData2 L} {ι : Type} (s : Finset ι) (u : ι → E.w.W.M.F) :
    norm2 (coneSum s u) ≤ ∑ i ∈ s, norm2 (u i) := by
  unfold coneSum
  rw [← Finset.sum_map_toList]
  generalize s.toList = l
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (normFromZero_boxAdd_le _ _).trans (by linarith)

theorem finsetBoxSum_empty {E : ZeroDensityData2 L} (u : Empty → E.w.W.M.F) : coneSum Finset.univ u = 0 := by
  simp [coneSum]

theorem finset_box_sum_unit {E : ZeroDensityData2 L} (u : Unit → E.w.W.M.F) : coneSum Finset.univ u = u () := by
  simp [coneSum]

theorem weighted_copy_flat_moment_and_norm_bounds : ∀ κ : ℕ, ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c → ∀ F : E.CopyFrame, (F.M : ℝ) ≤ E.Z ^ κ →
    ∀ w : Fin F.M → ℝ≥0, w ≤ 1 → E.IsFlatAt (F.weightedCopySum w) ∧ (F.weightedCopySum w).mean2 = 0 ∧ norm2 (F.weightedCopySum w) ≤ E.Z ^ (κ + 1) := by
  intro κ
  obtain ⟨c₁, h₁⟩ := ZetaTheory.GatheredSumEstimates.isFlatAt_boxSum_gather_partition (L := L) κ
  obtain ⟨c₂, h₂⟩ := UniformSizeParameters.uniform_copy_frame_size_params (L := L)
  obtain ⟨c₃, h₃⟩ := ZetaTheory.ZeroDensityData2.norm_sum_gather_le (L := L) 0
  refine ⟨max c₁ (max c₂ c₃), fun E hE F hM w hw => ?_⟩
  have hWithinFirstBound : E.withinBounds c₁ := hE.mono (le_max_left _ _)
  have hWithinSecondBound : E.withinBounds c₂ := hE.mono (le_trans (le_max_left _ _) (le_max_right _ _))
  have hWithinThirdBound : E.withinBounds c₃ := hE.mono (le_trans (le_max_right _ _) (le_max_right _ _))
  have hOneLeZ : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hundred_le
  have hMCQ : E.SizeParams F.m F.c F.q := (h₂ E hWithinSecondBound F).1 F.c (by simp) F.q (by simp)
  have hU : ∀ k, Uniform2 (E.addLiftedResidues F.X (F.coords3 k)) := (CopyFrameInputFamily.copy_frame_nondegeneracy F).2.2.1
  have hT : E.IsFlatAt (F.weightedCopySum w) := by
    have h := h₁ E hWithinFirstBound (ν := Fin F.M) (μ := Empty) F.m (fun _ => F.c) (fun _ => F.q)
      (fun k => E.addLiftedResidues F.X (F.coords3 k)) (fun _ => PUnit) (fun j => j.elim) w (fun _ => 0)
      (by simpa using hM) (by simp; positivity) (fun _ => hMCQ) hU (fun j => j.elim) (fun j => j.elim)
      (fun k => hw k) (fun j => j.elim)
    rw [finsetBoxSum_empty, box_zero] at h
    exact h
  refine ⟨hT, hT.1.1, ?_⟩
  have hNormLeZ : ∀ k, norm2 (F.gatheredCopy k) ≤ E.Z := by
    intro k
    have h := h₃ E hWithinThirdBound (ν := Unit) F.m (fun _ => F.c) (fun _ => F.q) (fun _ => E.addLiftedResidues F.X (F.coords3 k))
      (by simp) (fun _ => hMCQ) (fun _ => hU k)
    simpa [ZeroDensityData2.combinedOutput, finset_box_sum_unit, CopyFrame.gatheredCopy] using h
  calc norm2 (F.weightedCopySum w) ≤ ∑ k, norm2 (w k • F.gatheredCopy k) := norm_from_zero_finset_box_sum_le3 _ _
    _ ≤ ∑ _k : Fin F.M, E.Z := by
        gcongr with k
        rw [normOf_smul]
        have hwk : (w k : ℝ) ≤ 1 := by exact_mod_cast hw k
        have hn := normOf_nonneg (F.gatheredCopy k)
        nlinarith [hNormLeZ k, (w k).2]
    _ = F.M * E.Z := by simp
    _ ≤ E.Z ^ κ * E.Z := by gcongr
    _ = E.Z ^ (κ + 1) := by ring

end ZetaTheory.ZeroDensityData2.CopyFrameEstimates.WeightedCopyFlatness

end
