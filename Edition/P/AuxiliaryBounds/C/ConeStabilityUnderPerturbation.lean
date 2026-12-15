/- Reading edition
Shows closed balls in complete CAT(0) spaces are convex, and bounds the cone distance
between families that mostly agree, or between a family and its conditional projection,
via approximation error.
-/

module
public import P.AuxiliaryBounds.L.LayeredConeProfilesAndPairings
public import P.AuxiliaryBounds.W.WeightedRationalApproximationConditions
import P.AuxiliaryBounds.L.LayeredDigitSumIdentities
import P.AuxiliaryBounds.C.ConeSumGramAndDistanceBounds
import P.AuxiliaryBounds.E.EntropyBoundsForConePerturbations
import P.PrimeCoordinates.L.LocalEntropyAndDisagreementBounds
import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence
import P.PrimeCoordinates.L.LocalConfigurationsAndEventProbabilities
import P.PrimeCoordinates.F.FiniteProbabilityRenamingCouplings
import P.PrimeCoordinates.R.RenamingSupportsAndConjugationPart2
import P.PrimeCoordinates.F.FixedPointProjectionStabilizer
import P.Auxiliary.C.ConeMetricInnerProductLemmas
import P.Auxiliary.N.NonpositivelyCurvedSpaceBasicsPart2

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportData W} (hScheme : AuxiliaryTheory.CoordinateModels.Scheme2 D) {n : ℕ}
variable {σ : Type} [Fintype σ] [DecidableEq σ]

private theorem closedBall_isConvex {X : Type*} [MetricSpace X] [CompleteCATZeroSpace X] (x : X) {r : ℝ} (hr : 0 ≤ r) :
    CompleteCATZeroSpace.ClosedConvexSet (Metric.closedBall x r) := by
  refine ⟨Metric.isClosed_closedBall, ?_, ⟨x, Metric.mem_closedBall_self hr⟩⟩
  intro y hy z hz t ht
  rw [Metric.mem_closedBall] at hy hz ⊢
  have h := CompleteCATZeroSpace.dist_sq_interp_le y z x ht
  have hy2 : dist x y ^ 2 ≤ r ^ 2 := by
    rw [dist_comm]; exact pow_le_pow_left₀ dist_nonneg hy 2
  have hz2 : dist x z ^ 2 ≤ r ^ 2 := by
    rw [dist_comm]; exact pow_le_pow_left₀ dist_nonneg hz 2
  have hTNonneg : 0 ≤ t := ht.1
  have hOneSubTNonneg : 0 ≤ 1 - t := sub_nonneg.2 ht.2
  have hm : 0 ≤ t * (1 - t) * dist y z ^ 2 := mul_nonneg (mul_nonneg hTNonneg hOneSubTNonneg) (sq_nonneg _)
  have hsq : dist x (CompleteCATZeroSpace.interp y z t) ^ 2 ≤ r ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hy2 hOneSubTNonneg, mul_le_mul_of_nonneg_left hz2 hTNonneg]
  rw [dist_comm]
  exact (pow_le_pow_iff_left₀ dist_nonneg hr two_ne_zero).1 hsq

private theorem cone_dist_le_of_mostly_equal {A : σ → ℕ → ℝ → ℝ≥0} (hA : ∀ α, IsDecreasingProfile n (A α)) {ϱ : ℝ≥0}
    (hGammaLe10 : ∀ α i μ, A α i μ ≤ ϱ) {F F' : SampleDomain → σ → ZMod (p ^ n)} (hF : Uniform2 F) (hF' : Uniform2 F') {τ'' : ℝ}
    (hτ : ∀ α, prob (fun o => F o α ≠ F' o α) ≤ τ'') :
    dist (Cone.coneSum2 hScheme n A F) (Cone.coneSum2 hScheme n A F') ≤
      4 * ϱ * Fintype.card σ * hKBound6 τ'' (n * Real.log p) := by
  have hu := (nondegenerate_family_iff (E := fun α o => F o α)).1 hF
  have hu' := (nondegenerate_family_iff (E := fun α o => F' o α)).1 hF'
  have hCoordDistBound : ∀ α, dist (layeredDigitSum hScheme n (A α) fun o => F o α) (layeredDigitSum hScheme n (A α) fun o => F' o α) ≤
      4 * ϱ * hKBound6 τ'' (n * Real.log p) := by
    intro α
    have hm := Cone.dist_layeredDigitSum_le_entropy (S := hScheme) (hA α) (ϱ := ϱ) (fun μ _ => hGammaLe10 α 0 μ) (hu.1 α) (hu'.1 α)
    refine hm.trans ?_
    gcongr
    have hloc : Loc fun o => F o α - F' o α :=
      ((hu.1 α).1.pair2 (hu'.1 α).1).comp fun x : ZMod (p ^ n) × ZMod (p ^ n) => x.1 - x.2
    have hH := entropy_le_fano_const hloc 0
    have hpr : (prob fun o => F o α - F' o α ≠ 0) = prob fun o => F o α ≠ F' o α :=
      Locality.prob_congr fun o => sub_ne_zero
    rw [hpr, ZMod.card, Nat.cast_pow, Real.log_pow] at hH
    have h0 := Locality.prob_nonneg (fun o => F o α ≠ F' o α)
    have h1 := Locality.prob_le_one2 (fun o => F o α ≠ F' o α)
    have hb := binEntropy_le_three_mul_rpow h0 h1
    have hr : (prob fun o => F o α ≠ F' o α) ^ ((3 : ℝ) / 4) ≤ τ'' ^ ((3 : ℝ) / 4) :=
      Real.rpow_le_rpow h0 (hτ α) (by norm_num)
    have hl : 0 ≤ (n : ℝ) * Real.log p :=
      mul_nonneg (Nat.cast_nonneg n) (Real.log_natCast_nonneg _)
    rw [hKBound6]
    apply Real.sqrt_le_sqrt
    nlinarith [mul_le_mul_of_nonneg_right (hτ α) hl]
  calc dist (Cone.coneSum2 hScheme n A F) (Cone.coneSum2 hScheme n A F')
      ≤ ∑ α ∈ Finset.univ, dist (layeredDigitSum hScheme n (A α) fun o => F o α) (layeredDigitSum hScheme n (A α) fun o => F' o α) :=
        dist_finset_box_sum_le_sum_dist _ _ _
    _ ≤ ∑ _α ∈ (Finset.univ : Finset σ), 4 * ϱ * hKBound6 τ'' (n * Real.log p) :=
        Finset.sum_le_sum fun α _ => hCoordDistBound α
    _ = 4 * ϱ * Fintype.card σ * hKBound6 τ'' (n * Real.log p) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

theorem cone_dist_conditional_le {A : σ → ℕ → ℝ → ℝ≥0} (hA : ∀ α, IsDecreasingProfile n (A α)) {ϱ : ℝ≥0}
    (hGammaLe10 : ∀ α i μ, A α i μ ≤ ϱ) {F : SampleDomain → σ → ZMod (p ^ n)} (hF : Uniform2 F) {Γ : Type} {Z : SampleDomain → Γ} (hDataZ : Loc Z)
    {f : σ → Γ → ZMod (p ^ n)} {τ' : ℝ} (hTauBound7 : 0 ≤ τ') (hτ₁ : τ' ≤ 1 / 4)
    (hf : ∀ α, prob (fun o => F o α ≠ f α (Z o)) ≤ τ') :
    dist (Cone.coneSum2 hScheme n A F) (stabilizerProj Z (Cone.coneSum2 hScheme n A F)) ≤
      4 * ϱ * Fintype.card σ * hKBound6 (2 * τ') (n * Real.log p) := by
  have hu := (nondegenerate_family_iff (E := fun α o => F o α)).1 hF
  have hDistBoundNonneg : 0 ≤ 4 * (ϱ : ℝ) * Fintype.card σ * hKBound6 (2 * τ') (n * Real.log p) :=
    mul_nonneg (by positivity) (Real.sqrt_nonneg _)
  have hRenameDiffBound : ∀ g : RenamingGroup, rename2 g Z = Z → ∀ α, prob (fun o => F o α ≠ rename2 g F o α) ≤ 2 * τ' := by
    intro g hg α
    have hZ' : ∀ o, Z (g.1.symm o) = Z o := fun o => congrFun hg o
    have hloc : Loc (fun o => F o α ≠ f α (Z o)) :=
      FiniteProbability.loc_comp_binary (hu.1 α).1 hDataZ (fun x y => x ≠ f α y)
    have hC : prob (fun o => rename2 g F o α ≠ f α (Z o)) = prob (fun o => F o α ≠ f α (Z o)) := by
      rw [← prob_rename g hloc]
      congr 1
      funext o
      simp only [rename2, Function.comp_apply, hZ']
    calc prob (fun o => F o α ≠ rename2 g F o α)
        ≤ prob (fun o => F o α ≠ f α (Z o)) + prob (fun o => rename2 g F o α ≠ f α (Z o)) :=
          FiniteProbability.event_measure_le_add_of_imp_or fun o h1 h2 h3 => h3 ((not_not.1 h1).trans (not_not.1 h2).symm)
      _ ≤ 2 * τ' := by rw [hC]; linarith [hf α]
  obtain ⟨I, hI⟩ := hDataZ
  obtain ⟨J, hFDependsJ⟩ := hF.1
  have hFDependsUnion : DependsOn F ((I ∪ J : Finset CoordSlot) : Set CoordSlot) :=
    hFDependsJ.mono (Finset.coe_subset.2 Finset.subset_union_right)
  have hZDependsUnion : DependsOn Z ((I ∪ J : Finset CoordSlot) : Set CoordSlot) :=
    hI.mono (Finset.coe_subset.2 Finset.subset_union_left)
  have hConeSupportedUnion : SupportedOn (I ∪ J) (Cone.coneSum2 hScheme n A F) := (Cone.cone_sum_fixed_by_stabilizer hScheme hA hF).supported_on_of_depends_on hFDependsUnion
  have hmem := EquivariantIndependence.stabilizerProj_mem_of_orbit_subset (I₀ := ∅) (Finset.disjoint_empty_right _) hZDependsUnion hConeSupportedUnion
    (closedBall_isConvex (Cone.coneSum2 hScheme n A F) hDistBoundNonneg) (fun g _ hg _ _ => by
      rw [Metric.mem_closedBall, (Cone.cone_sum_equivariant_polar hScheme hA).eqv g F hF, dist_comm]
      exact cone_dist_le_of_mostly_equal hScheme hA hGammaLe10 hF (hF.rename2 g) (hRenameDiffBound g hg))
  rw [Metric.mem_closedBall] at hmem
  rw [dist_comm]
  exact hmem

end ZeroEstimates
