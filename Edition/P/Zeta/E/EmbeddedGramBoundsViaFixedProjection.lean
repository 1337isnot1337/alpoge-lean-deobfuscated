/- Reading edition
Identifies embedded Gram pairings on suitable finite supports with pairings of fixed
projections and uses density to derive a lower bound for arbitrary first arguments.
-/

module

public import P.Zeta.C.CanonicalEmbeddingConstruction
public import P.Zeta.C.CopyZeroPermutationEmbedding
public import P.ZeroEstimates.D.DisjointSupportDecompositionAndGram
public import P.ZeroEstimates.C.ConjugatePairingByApproximation

@[expose] public section

noncomputable section

namespace ZetaTheory.ScalarExtensionEquiv.FixedProjectionPairings

open AuxiliaryTheory AuxiliaryTheory.MetricCone AuxiliaryTheory.PrimeCoordinates ZeroEstimates.Field ZetaTheory.ScalarExtensionEquiv

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem norm_from_zero_fixed_proj_le (h : Ext L) (z : h.W.M.F) : norm2 (fixedProj z) ≤ norm2 z := by
  obtain ⟨-, hip, -⟩ := subcone_projection_estimates (globally_fixed_closed_subcone (X := h.W.M.F)).1 (globally_fixed_closed_subcone (X := h.W.M.F)).2 z
  have hGramProjEqNormSq : pairing2 z (fixedProj z) = norm2 (fixedProj z) ^ 2 := hip
  have h1 := (abs_le.1 (abs_inner_le_norm_mul_norm z (fixedProj z))).2
  have ha : 0 ≤ norm2 (fixedProj z) := dist_nonneg
  have hb : 0 ≤ norm2 z := dist_nonneg
  nlinarith

theorem disjoint_image_zero_of_avoids_zero {I J : Finset CoordSlot} (hIndexJ : AvoidsZeroDirection J) : Disjoint (I.image (CoordSlot.copyIndex 0)) J := by
  rw [Finset.disjoint_left]
  intro n hn hNCondition
  obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hn
  exact hIndexJ _ hNCondition m rfl

theorem gram_embedded_eq_gram_fixedProj (h : Ext L) {I J : Finset CoordSlot} (hIndexJ : AvoidsZeroDirection J) {y z : h.W.M.F}
    (hy : SupportedOn I y) (hz : SupportedOn J z) :
    pairing2 ((permutingSymmetry h).φ y) z = pairing2 (fixedProj y) (fixedProj z) := by
  obtain ⟨g, hg⟩ := (permutingSymmetry h).spec I
  have hc : SupportedOn (I.image (CoordSlot.copyIndex 0)) ((permutingSymmetry h).φ y) := supportedOn_copyEmbed (ext_generatedDense h) hy
  rw [(h.box_interchange_and_gram_of_disjoint _ J (disjoint_image_zero_of_avoids_zero hIndexJ) _ _ z z hc hc hz hz).2.1, hg y hy, (fixed_proj_invariant_and_fixed g y).1]

theorem mem_closure_finitelySupported (h : Ext L) (y : h.W.M.F) : y ∈ closure {y : h.W.M.F | FinitelySupported y} := by
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  obtain ⟨I, y', hd, -, hw⟩ := FiniteApproximation2.exists_close_supported_approx h y hε
  exact ⟨y', ⟨I, supported_of_steps_in_approx_closure fun t => FiniteRankModel.generated_mem_approxClosure (hw t)⟩, hd⟩

theorem neg_fixedProj_norm_mul_le_gram (h : Ext L) {z : h.W.M.F} {J : Finset CoordSlot} (hIndexJ : AvoidsZeroDirection J) (hzJ : SupportedOn J z)
    (y : h.W.M.F) : -(norm2 (fixedProj y) * norm2 z) ≤ pairing2 ((permutingSymmetry h).φ y) z := by
  have h1 : Continuous (permutingSymmetry h).φ := (FiniteRankModel.isometry_isoTransfer (chosenEndomorphism (ext_generatedDense h))
    (fun A => copyEndo_preservesDim (ext_generatedDense h) Unit A)).continuous
  have h2 : Continuous (fixedProj : h.W.M.F → h.W.M.F) :=
    (CompleteCATZeroSpace.lipschitz_proj ((globally_fixed_closed_subcone (X := h.W.M.F)).1.closed_convex_nonempty (globally_fixed_closed_subcone (X := h.W.M.F)).2)).continuous
  have hcont : Continuous fun y : h.W.M.F => pairing2 ((permutingSymmetry h).φ y) z + norm2 (fixedProj y) * norm2 z :=
    (continuous_inner2.comp (h1.prodMk continuous_const)).add
      ((continuous_dist.comp (h2.prodMk continuous_const)).mul continuous_const)
  have hclosed : IsClosed {y : h.W.M.F | 0 ≤ pairing2 ((permutingSymmetry h).φ y) z + norm2 (fixedProj y) * norm2 z} :=
    isClosed_le continuous_const hcont
  have hsub : {y : h.W.M.F | FinitelySupported y} ⊆
      {y : h.W.M.F | 0 ≤ pairing2 ((permutingSymmetry h).φ y) z + norm2 (fixedProj y) * norm2 z} := by
    rintro y ⟨I, hI⟩
    simp only [Set.mem_ofPred_eq]
    rw [gram_embedded_eq_gram_fixedProj h hIndexJ hI hzJ]
    have e1 := (abs_le.1 (abs_inner_le_norm_mul_norm (fixedProj y) (fixedProj z))).1
    have e2 := norm_from_zero_fixed_proj_le h z
    have hProjNormNonneg : 0 ≤ norm2 (fixedProj y) := dist_nonneg
    nlinarith
  have := closure_minimal hsub hclosed (mem_closure_finitelySupported h y)
  simp only [Set.mem_ofPred_eq] at this
  linarith

end ZetaTheory.ScalarExtensionEquiv.FixedProjectionPairings
