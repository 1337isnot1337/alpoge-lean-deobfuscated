/- Reading edition
Defines when all paired layered cones are nearly fixed, shows closed balls are convex in
complete CAT(0) spaces, bounds entropy of sparse residues, and derives near fixedness from
approximating integer data.
-/

module
public import P.AuxiliaryBounds.N.NearFixedVectorsAndPartitionCancellation
public import P.AuxiliaryBounds.W.WeightedRationalApproximationConditions
import P.AuxiliaryBounds.L.LayeredDigitSumIdentities
import P.PrimeCoordinates.A.ApproximateShiftInvarianceOrder
import P.PrimeCoordinates.L.LocalEntropyAndDisagreementBounds
import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence
import P.PrimeCoordinates.L.LocalConfigurationsAndEventProbabilities
import P.PrimeCoordinates.F.FiniteProbabilityRenamingCouplings
import P.PrimeCoordinates.R.RenamingSupportsAndConjugationPart2
import P.PrimeCoordinates.F.FixedPointProjectionStabilizer
import P.AuxiliaryBounds.N.NondegeneratePairToolkit
import P.AuxiliaryBounds.N.NondegenerateDigitsAndResiduePartitions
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
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportData W}

def PairConesNearFixed (S : Scheme2 D) (n : ℕ) (I₀ : Finset CoordSlot) (E : Fin 2 → SampleDomain → ZMod (p ^ n)) (η ϱ : ℝ) : Prop :=
  ∀ a c : ℕ → ℝ → ℝ≥0, IsDecreasingProfile n a → IsDecreasingProfile n c → (∀ i μ, (a i μ : ℝ) ≤ ϱ) → (∀ i μ, (c i μ : ℝ) ≤ ϱ) →
    ∀ v : ℤ, nearFixed I₀ η (layeredDigitSum S n a (fun o => E 0 o + (v : ZMod (p ^ n)) * E 1 o) ⊞₂ layeredDigitSum S n c (E 1))

theorem isClosedConvex_closedBall {X : Type*} [MetricSpace X] [CompleteCATZeroSpace X] (x : X) {r : ℝ} (hr : 0 ≤ r) :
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

theorem entropy_le_binEntropy_of_sparse {n : ℕ} {residueMap6 : SampleDomain → ZMod (p ^ n)} (hD : Loc residueMap6) {τ : ℝ} (hτ : τ ≤ 1 / 8)
    (hq : prob (fun o => residueMap6 o ≠ 0) ≤ 4 * τ) :
    H residueMap6 ≤ Real.binEntropy (4 * τ) + 4 * τ * (n * Real.log p) := by
  have h := entropy_le_fano_const hD (0 : ZMod (p ^ n))
  have hProbNonneg : 0 ≤ prob (fun o => residueMap6 o ≠ 0) := FiniteProbability.prob_nonneg _
  have hcard : Real.log (Fintype.card (ZMod (p ^ n)) : ℝ) = n * Real.log p := by
    rw [ZMod.card, Nat.cast_pow, Real.log_pow]
  have hmono : Real.binEntropy (prob fun o => residueMap6 o ≠ 0) ≤ Real.binEntropy (4 * τ) :=
    Real.binEntropy_strictMonoOn.monotoneOn ⟨hProbNonneg, by norm_num; linarith⟩ ⟨by linarith, by norm_num; linarith⟩ hq
  have hNLogPNonneg : 0 ≤ (n : ℝ) * Real.log p :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le))
  rw [hcard] at h
  nlinarith [mul_le_mul_of_nonneg_right hq hNLogPNonneg]

theorem pairConesNearFixed_of_approx (S : Scheme2 D) {n : ℕ} {I₀ : Finset CoordSlot} {V : Fin 2 → SampleDomain → ℤ}
    (hV : ∀ i, DependsOn (V i) (I₀ : Set CoordSlot)) {E : Fin 2 → SampleDomain → ZMod (p ^ n)} {τ : ℝ} (hE : Bounds5 τ E V)
    (hτ : τ ≤ 1 / 8) {ϱ : ℝ} (hGammaLe10 : 0 ≤ ϱ) :
    PairConesNearFixed S n I₀ E (8 * ϱ * Real.sqrt (Real.binEntropy (4 * τ) + 4 * τ * (n * Real.log p))) ϱ := by
  unfold PairConesNearFixed
  intro a c ha hc hab hcb v
  have hEPairVecEq : (fun o α => E α o) = fun o α => ![E 0, E 1] α o := by
    funext o α; fin_cases α <;> rfl
  have hP : Uniform2 (pair2 (E 0) (E 1)) := nondegenerate_fin_two_iff_pair.1 (hEPairVecEq ▸ hE.1)
  set L : SampleDomain → ZMod (p ^ n) := fun o => E 0 o + (v : ZMod (p ^ n)) * E 1 o with hLDef
  have hL : Uniform2 L := (hP.pair_add_comp_left fun y => (v : ZMod (p ^ n)) * y).of_pair_left
  have hEOneNondeg : Uniform2 (E 1) := hP.snd
  set B := Real.binEntropy (4 * τ) + 4 * τ * (n * Real.log p)
  have hCoeToNNRealRho : ((ϱ.toNNReal : ℝ≥0) : ℝ) = ϱ := Real.coe_toNNReal _ hGammaLe10
  have hTauNonneg : 0 ≤ τ := le_trans (FiniteProbability.prob_nonneg _) (hE.2 0)
  have hELoc : ∀ α, Loc (E α) := fun α => Loc.comp hE.1.1 (fun e : Fin 2 → ZMod (p ^ n) => e α)
  have hRenameInv : ∀ g : RenamingGroup, rename2 g (restrictTo I₀) = restrictTo I₀ → ∀ α,
      prob (fun o => E α o ≠ rename2 g (E α) o) ≤ 2 * τ := by
    intro g hg α
    have hRenameV : rename2 g (V α) = V α := RenamingInvariance.rename_eq_of_determinedBy (RenamingInvariance.pair_index_mutual_dependence (hV α)) hg
    have hV' : ∀ o, V α (g.1.symm o) = V α o := fun o => congrFun hRenameV o
    have hloc : Loc (fun o => E α o ≠ project2 (p ^ n) (V α) o) :=
      FiniteProbability.loc_comp_binary (hELoc α) ⟨I₀, hV α⟩ (fun x y => x ≠ (y : ZMod (p ^ n)))
    have hC : prob (fun o => rename2 g (E α) o ≠ project2 (p ^ n) (V α) o) =
        prob (fun o => E α o ≠ project2 (p ^ n) (V α) o) := by
      rw [← prob_rename g hloc]
      congr 1
      funext o
      simp only [rename2, Function.comp_apply, project2, hV']
    calc prob (fun o => E α o ≠ rename2 g (E α) o)
        ≤ prob (fun o => E α o ≠ project2 (p ^ n) (V α) o) + prob (fun o => rename2 g (E α) o ≠ project2 (p ^ n) (V α) o) :=
          FiniteProbability.event_measure_le_add_of_imp_or fun o h1 h2 h3 => h3 ((not_not.1 h1).trans (not_not.1 h2).symm)
      _ ≤ 2 * τ := by rw [hC]; linarith [hE.2 α]
  have hBoundOfLeRho : ∀ {b : ℕ → ℝ → ℝ≥0}, IsDecreasingProfile n b → (∀ i μ, (b i μ : ℝ) ≤ ϱ) →
      ∀ {F F' : SampleDomain → ZMod (p ^ n)}, Uniform2 F → Uniform2 F' → prob (fun o => F o - F' o ≠ 0) ≤ 4 * τ →
      dist (layeredDigitSum S n b F) (layeredDigitSum S n b F') ≤ 4 * ϱ * √B := by
    intro b hb hBLeRho F F' hF hF' hq
    have hle : Le (layeredDigitSum S n b) fun E => ϱ.toNNReal • partitionValue W E :=
      Cone.layeredDigitSum_le_const_smul S hb fun μ _ => by
        rw [← NNReal.coe_le_coe, hCoeToNNRealRho]; exact hBLeRho 0 μ
    have h := AsympMonotone (Cone.equivariant_polar_layered_digit_sum S hb).eqv (app_le_app_iff.1 hle) hF hF'
    have hloc : Loc (fun o => F o - F' o) := FiniteProbability.loc_comp_binary hF.1 hF'.1 (fun x y => x - y)
    have hH : √(H fun o => F o - F' o) ≤ √B := Real.sqrt_le_sqrt (entropy_le_binEntropy_of_sparse hloc hτ hq)
    rw [hCoeToNNRealRho] at h
    have := mul_le_mul_of_nonneg_left hH (by linarith : (0 : ℝ) ≤ 4 * ϱ)
    linarith
  have hRenameStep : ∀ g : RenamingGroup, rename2 g (restrictTo I₀) = restrictTo I₀ →
      dist (layeredDigitSum S n a L ⊞₂ layeredDigitSum S n c (E 1)) (g • (layeredDigitSum S n a L ⊞₂ layeredDigitSum S n c (E 1))) ≤
        8 * ϱ * √B := by
    intro g hg
    have h0 := hRenameInv g hg 0
    have h1 := hRenameInv g hg 1
    rw [smul_box2, (Cone.equivariant_polar_layered_digit_sum S ha).eqv g L hL, (Cone.equivariant_polar_layered_digit_sum S hc).eqv g (E 1) hEOneNondeg]
    have hLDiffProbLe : prob (fun o => L o - rename2 g L o ≠ 0) ≤ 4 * τ := by
      calc prob (fun o => L o - rename2 g L o ≠ 0)
          ≤ prob (fun o => E 0 o ≠ rename2 g (E 0) o) + prob (fun o => E 1 o ≠ rename2 g (E 1) o) :=
            FiniteProbability.event_measure_le_add_of_imp_or fun o hNotZero hNotOne h => h (by
              have e0 := not_not.1 hNotZero
              have e1 := not_not.1 hNotOne
              simp only [hLDef, rename2, Function.comp_apply] at e0 e1 ⊢
              rw [← e0, ← e1, sub_self])
        _ ≤ 4 * τ := by linarith
    have hEOneDiffProbLe : prob (fun o => E 1 o - rename2 g (E 1) o ≠ 0) ≤ 4 * τ := by
      have e : prob (fun o => E 1 o - rename2 g (E 1) o ≠ 0) = prob (fun o => E 1 o ≠ rename2 g (E 1) o) := by
        congr 1; funext o; simp only [ne_eq, sub_eq_zero]
      rw [e]; linarith
    calc dist (layeredDigitSum S n a L ⊞₂ layeredDigitSum S n c (E 1))
          (layeredDigitSum S n a (rename2 g L) ⊞₂ layeredDigitSum S n c (rename2 g (E 1)))
        ≤ dist (layeredDigitSum S n a L) (layeredDigitSum S n a (rename2 g L)) +
            dist (layeredDigitSum S n c (E 1)) (layeredDigitSum S n c (rename2 g (E 1))) := dist_box_eq_of_compatible _ _ _ _
      _ ≤ 4 * ϱ * √B + 4 * ϱ * √B :=
          add_le_add (hBoundOfLeRho ha hab hL (hL.rename2 g) hLDiffProbLe) (hBoundOfLeRho hc hcb hEOneNondeg (hEOneNondeg.rename2 g) hEOneDiffProbLe)
      _ = 8 * ϱ * √B := by ring
  have hEightRhoSqrtBNonneg : 0 ≤ 8 * ϱ * √B := mul_nonneg (by linarith) (Real.sqrt_nonneg _)
  obtain ⟨J, hDependsJ⟩ := hE.1.1
  have hJ' : DependsOn (fun o α => E α o) ((I₀ ∪ J : Finset CoordSlot) : Set CoordSlot) :=
    hDependsJ.mono (Finset.coe_subset.2 Finset.subset_union_right)
  have hDependsL : DependsOn L ((I₀ ∪ J : Finset CoordSlot) : Set CoordSlot) := fun x y hxy => by
    have h := congrArg (fun e : Fin 2 → ZMod (p ^ n) => e 0 + (v : ZMod (p ^ n)) * e 1) (hJ' hxy)
    simpa [hLDef] using h
  have hDependsEOne : DependsOn (E 1) ((I₀ ∪ J : Finset CoordSlot) : Set CoordSlot) := fun x y hxy =>
    congrFun (hJ' hxy) 1
  have hDependsRestrict : DependsOn (restrictTo I₀) ((I₀ ∪ J : Finset CoordSlot) : Set CoordSlot) :=
    (RenamingInvariance.restrict_dependsOn I₀).mono (Finset.coe_subset.2 Finset.subset_union_left)
  have hUnionProp : SupportedOn (I₀ ∪ J) (layeredDigitSum S n a L ⊞₂ layeredDigitSum S n c (E 1)) :=
    (supported_on_closed_subcone (X := W.M.F) (I₀ ∪ J)).1.box _ (((Cone.equivariant_polar_layered_digit_sum S ha).eqv.perm_apply_eq_of_fixes_torsion hL).supported_on_of_depends_on hDependsL) _
      (((Cone.equivariant_polar_layered_digit_sum S hc).eqv.perm_apply_eq_of_fixes_torsion hEOneNondeg).supported_on_of_depends_on hDependsEOne)
  have hmem := EquivariantIndependence.stabilizerProj_mem_of_orbit_subset (I₀ := ∅) (Finset.disjoint_empty_right _) hDependsRestrict hUnionProp
    (isClosedConvex_closedBall _ hEightRhoSqrtBNonneg) (fun g _ hg _ _ => by
      rw [Metric.mem_closedBall, dist_comm]; exact hRenameStep g hg)
  rw [Metric.mem_closedBall] at hmem
  show dist _ _ ≤ _
  rw [dist_comm]
  exact hmem

end ZeroEstimates
