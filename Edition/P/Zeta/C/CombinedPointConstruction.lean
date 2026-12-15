/- Reading edition
Shows that independent lifted layers yield a good combined point, and that good combined
points are preserved by tag-swap reindexing of profiles and coordinates.
-/

module

public import P.Zeta.T.TransvectionCertificateSetup
public import P.Zeta.W.WeightLevelSetIncrement
public import P.Zeta.D.DepthTruncatedScalesAndRealizations
public import P.ZeroEstimates.G.GoodCombinedPointReindexing
public import P.ZeroEstimates.T.TransvectionRenamingSymmetry
public import P.ZeroEstimates.S.ShiftedIntegerLiftMismatch

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.LocalCoverBounds2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone LocalModels ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 ZeroEstimates.Field.Quantitative2.LowerBound ZeroEstimates.Field.Quantitative2.LowerBound.HeightEstimates14 ZetaTheory.ZeroDensityData2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (E : ZeroDensityData2 L)

theorem combined_point_of_layers {ν : Type} [Fintype ν] [DecidableEq ν] {m : ℕ} (a : ν → GaloisWeightFamily L) (q : ν → ℕ)
    [∀ i, NeZero (q i)] (Y : ∀ i, SampleDomain → ResidueVector E.w.D (q i)) (hcard : (Fintype.card ν : ℝ) ≤ E.sc.T)
    (hConstantCase2 : ∀ i, E.SizeParams m (a i) (q i)) (hY : ∀ i, Uniform2 (Y i)) :
    E.w.IsGoodCombinedPoint (InfiniteDepthScaling.depth E.sc m) (fun p => a p.1 p.2) (fun i => E.w.galoisIntegerLift 1 (Y i)) (E.combinedOutput a q Y) := by
  have hT : ∀ i, ShiftChainCondition E.w E.sc E.depth6 E.B m (a i) := fun i =>
    ⟨(hConstantCase2 i).1, (hConstantCase2 i).2.1, E.g, E.width_params_exist, E.hAdmit, (hConstantCase2 i).2.2.2.1⟩
  have h := E.ℛ.hApproximation8 m a q Y (fun _ => 1) hcard hT (fun i => (hConstantCase2 i).2.2.2.2) hY (fun _ => le_rfl)
  simp only [one_smul] at h
  exact h

theorem combined_point_tag_swap {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ E.sc.n)
    {x y : ι} (hxy : x ≠ y) (a : ι → GaloisWeightFamily L) (hProfile2 : ∀ z, GaloisWeightFamily.On2 E.g m (a z)) {V : ι → SampleDomain → 𝓞 L}
    {z : E.w.W.M.F} (h : E.w.IsGoodCombinedPoint (InfiniteDepthScaling.depth E.sc m) (fun p => a p.1 p.2) V z) :
    E.w.IsGoodCombinedPoint (InfiniteDepthScaling.depth E.sc m) (fun i => a (optionOtherIndicesEquiv x y hxy i.1) i.2)
      (fun β => V (optionOtherIndicesEquiv x y hxy β)) z := by
  have hω : E.w.Support2 (InfiniteDepthScaling.depth E.sc m).ω := E.width_params_exist.2.2.1.supported4
  have hs : ∀ i : ι × (L ≃ₐ[ℚ] L), IsDecreasingProfile (InfiniteDepthScaling.depth E.sc m).n (a i.1 i.2) := by
    intro i
    rw [InfiniteDepthScaling.depth_n_of_bounds hm hmn]
    exact ((hProfile2 i.1) i.2).1
  have h2 := ZeroEstimates.Field.Quantitative2.Setup2.IsGoodCombinedPoint.reindex3 E.w hω (optionOtherIndicesEquiv x y hxy).symm hs h
  simpa only [Equiv.symm_symm] using h2

theorem nondegenerate_update_transvection {ι : Type} [Fintype ι] [DecidableEq ι] {q : ι → ℕ} [∀ z, NeZero (q z)]
    {X : ∀ z, SampleDomain → ResidueVector E.w.D (q z)} (hX : E.jointlyNondegenerate X) {x y : ι} (hxy : x ≠ y) (u : 𝓞 L) :
    ∀ z, Uniform2 (Function.update X x (E.w.shiftByIntegralVector 1 (X x) fun o => u * E.w.galoisIntegerLift 1 (X y) o) z) := by
  obtain ⟨g, hg1, -⟩ := ShiftedModelComparison.Gluing2.exists_rename_transvection_pair E.w X hX hxy u
  intro z
  by_cases hz : z = x
  · subst hz
    rw [Function.update_self, ← hg1]
    exact Uniform2.rename2 (ShiftedModelComparison.Gluing2.nondegenerate_component4 E.w X hX z) g
  · rw [Function.update_of_ne hz]
    exact ShiftedModelComparison.Gluing2.nondegenerate_component4 E.w X hX z

end ZetaTheory.LocalCoverBounds2

end
