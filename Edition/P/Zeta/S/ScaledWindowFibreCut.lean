/- Reading edition
Shows that scaled window fibre sums are fixed by the stabilizer after a weight cut and
that the cut Gram pairing with monomial sums is at least the uncut pairing minus an
explicit error term.
-/

module

public import P.Zeta.K.KappaFoldGramLowerBound
public import P.Zeta.T.ThreeNodeGramAndInterpolationBounds
public import P.ZeroEstimates.L.LayeredDigitIncrementsAndSummationByParts
public import P.ZeroEstimates.P.ProfileSuperpositionAndGramFormulas
public import P.PrimeCoordinates.C.CutOutWeightProjections
public import P.PrimeCoordinates.F.FixedPointProjectionsInConeGeometry
public import P.PrimeCoordinates.P.ProjectiveInterpolationClosedCones
public import P.PrimeCoordinates.C.CoordinateBlocksAndIndependentCopies
public import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence
public import P.Auxiliary.B.BoxMidpointGramIdentities
public import P.Auxiliary.M.MetricConeGramBasics

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Filter.WindowRefinementStep

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.Filter

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} (S : Scheme2 D) {r n : ℕ}

private theorem admissible_smul_indicator_profile {𝒥 : Set ℝ} (hMeasurable : MeasurableSet 𝒥) (hrn : r ≤ n) (t : ℝ≥0) :
    IsDecreasingTable n (t • descendingProfileFamily r r (𝒥.indicator fun _ => (1 : ℝ≥0))) := fun i => by
  rw [ZetaTheory.ThreeNodeInterpolation.smul_profile_apply]
  refine ZeroEstimates.Independence5.isDecreasingProfile_smul3 (ZeroEstimates.Cone.isDecreasingProfile_truncatedRamp (measurable_const.indicator hMeasurable) ⟨1, fun μ => ?_⟩ hrn) _
  by_cases h : μ ∈ 𝒥
  · simp [Set.indicator_of_mem h]
  · simp [Set.indicator_of_notMem h]

theorem le_gram_cut_out_box_sum (hW : ZeroEstimates.StandardWindowConventions) (hp : 7 ≤ p) (hrp : r < p) (hn : 1 ≤ n) (hrn : r ≤ n)
    {κ : ℕ} {Z : SampleDomain → Fin κ → Fin (r + 1) → ZMod (p ^ n)} (hDataZ : Uniform2 Z) {level2 : ℝ≥0} (hOneLeLevel : 1 ≤ level2)
    {𝒥 : Set ℝ} (hMeasurable : MeasurableSet 𝒥) (hWindowSubset : 𝒥 ⊆ admissibleWindow p) :
    Invariant2 Z (AuxiliaryTheory.PrimeCoordinates.cut2 W (level2 * r) (scaledWindowFibreSum S level2 𝒥 Z)) ∧
    ∀ t : ProfileFamily r, IsDecreasingTable n t → (∀ i j μ, t i j μ ≤ 1) → ∀ u : IntegralProjectivePoint,
      pairing2 (scaledWindowFibreSum S level2 𝒥 Z) (coneSum Finset.univ fun k : Fin κ => nodeShellPoint S n t (fun ω => Z ω k) u) -
               level2 * r * κ * hCellDim p n t ≤
        pairing2 (AuxiliaryTheory.PrimeCoordinates.cut2 W (level2 * r) (scaledWindowFibreSum S level2 𝒥 Z))
          (coneSum Finset.univ fun k : Fin κ => nodeShellPoint S n t (fun ω => Z ω k) u) := by
  have hCoordNondeg : ∀ k, Uniform2 fun ω => Z ω k := fun k =>
    hDataZ.comp (uniform_fibers_surjective_add_hom (Pi.evalAddMonoidHom (fun _ : Fin κ => Fin (r + 1) → ZMod (p ^ n)) k)
      fun y => ⟨fun _ => y, rfl⟩)
  have hCoordsDeterminedByZ : ∀ k : Fin κ, determinedBy (fun ω => Z ω k) Z := fun k ω ω' h => by simp only [h]
  have hSecondFixed : ∀ t : ProfileFamily r, IsDecreasingTable n t → ∀ u : IntegralProjectivePoint,
      Invariant2 Z (coneSum Finset.univ fun k : Fin κ => nodeShellPoint S n t (fun ω => Z ω k) u) := fun t ht u =>
    (stabilizer_fixed_closed_subcone (X := W.M.F) Z).1.coneSum fun k _ => (nodeShellPoint_fixedByStabilizer S ht (hCoordNondeg k) u).mono (hCoordsDeterminedByZ k)
  have hFixedByZStabilizer : Invariant2 Z (scaledWindowFibreSum S level2 𝒥 Z) :=
    (stabilizer_fixed_closed_projective_op (W := W) Z).fib _ _ _ fun x _ => hSecondFixed _ (admissible_smul_indicator_profile hMeasurable hrn _) _
  refine ⟨weight_cut_preserves_fixed hDataZ.1 hFixedByZStabilizer _, fun t ht _ u => ?_⟩
  obtain ⟨J, hAgreeOnJ⟩ := hDataZ.1
  have hDeterminedByRestriction : determinedBy Z (restrictTo J) := fun ω ω' h => hAgreeOnJ fun i hi => congrFun h ⟨i, hi⟩
  have hB : (SignedDigitExpansion.copySupport J).Is (restrictTo J) := Locality.copySupport_is_iff_ker_eq_agreeOn.mpr (ker_restrict J)
  have hFixedByRestriction := (hSecondFixed t ht u).mono hDeterminedByRestriction
  rw [signedStep_eq hB (hFixedByZStabilizer.mono hDeterminedByRestriction)]
  have h1 := (subcone_projection_estimates (stabilizer_fixed_closed_subcone (X := W.M.F) (restrictTo J)).1 (stabilizer_fixed_closed_subcone (X := W.M.F) (restrictTo J)).2
    (scaledWindowFibreSum S level2 𝒥 Z ⊞₂ (level2 * r : ℝ≥0) • (SignedDigitExpansion.copySupport J).neg2 W)).2.2.1 _ hFixedByRestriction
  have h2 := MetricCone2.inner_box_left_of_compatible (coneSum Finset.univ fun k : Fin κ => nodeShellPoint S n t (fun ω => Z ω k) u)
    (scaledWindowFibreSum S level2 𝒥 Z) ((level2 * r : ℝ≥0) • (SignedDigitExpansion.copySupport J).neg2 W)
  have h3 := sum_inner_le_inner_finset_box_sum ((SignedDigitExpansion.copySupport J).neg2 W) Finset.univ fun k : Fin κ => nodeShellPoint S n t (fun ω => Z ω k) u
  have h4 : ∀ k ∈ (Finset.univ : Finset (Fin κ)),
      -hCellDim p n t ≤ pairing2 ((SignedDigitExpansion.copySupport J).neg2 W) (nodeShellPoint S n t (fun ω => Z ω k) u) := fun k _ => by
    rw [MetricCone2.inner_comm]; exact gram_nodeShellPoint_neg_ge_mass S ht (hCoordNondeg k) u _
  have h5 := Finset.sum_le_sum h4
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h5
  rw [MetricCone2.inner_smul_right2, MetricCone2.inner_comm _ (scaledWindowFibreSum S level2 𝒥 Z),
    MetricCone2.inner_comm _ ((SignedDigitExpansion.copySupport J).neg2 W),
    MetricCone2.inner_comm _ (scaledWindowFibreSum S level2 𝒥 Z ⊞₂ (level2 * r : ℝ≥0) • (SignedDigitExpansion.copySupport J).neg2 W)] at h2
  have hθ : (0 : ℝ) ≤ ((level2 * r : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
  have hThetaMulLe := mul_le_mul_of_nonneg_left (h5.trans h3) hθ
  push_cast at hThetaMulLe h2 ⊢
  unfold stabilizerProj
  linarith

end ZetaTheory.Filter.WindowRefinementStep
