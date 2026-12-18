/- Reading edition
Stabilizer projection distributes over the cone sum of centered points. Each point `y α` has
mean zero and is invariant under the coordinate pair `(X α, U α)`. The pair family satisfies
`Uniform2`. The conclusion identifies the projection of the full cone sum under `X` with the
cone sum of the coordinate projections. A private lemma gives independence of one coordinate
from the restriction to a finset not containing it, under the same uniformity hypothesis.

Warning: `nondegenerate_family_iff` characterizes `Uniform2` uniformity and mutual
independence. The hypothesis here is uniformity, not a nondegeneracy condition stated in the
module.
-/

module
public import P.Zeta.G.GradedFamilyChartAveraging
import P.PrimeCoordinates.A.ApproximateShiftInvarianceOrder
import P.PrimeCoordinates.F.FixedPolarOrthogonalityAndBoxSums
import P.PrimeCoordinates.C.ClosedSubconeAndFixedProjectionEstimates
import P.PrimeCoordinates.B.BoxSumAndControlledApproxCalculus
import P.PrimeCoordinates.F.FixedPointProjectionStabilizer
import P.PrimeCoordinates.B.BoxSumAndIndependenceToolkit
import P.PrimeCoordinates.R.RenamingGroupConjugationLemmas

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.TransferCertificate.CoordinatewiseProjection

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {w : ZeroEstimates.Setup2} {σ : Type} [Fintype σ] [DecidableEq σ] {Γ Φ : σ → Type} [∀ α, Fintype (Γ α)]
  [∀ α, Fintype (Φ α)]

private theorem indep_coord_restrict_of_not_mem {Θ : σ → Type} [∀ α, Fintype (Θ α)] {V : SampleDomain → ∀ α, Θ α} (hV : Uniform2 V) {b : σ}
    {s : Finset σ} (hb : b ∉ s) : Indep (fun ω => V ω b) (fun ω (β : s) => V ω β) := by
  obtain ⟨g, I, hd, hDependsOn⟩ := mutuallyIndep.exists_injective_variable_code ((nondegenerate_family_iff (E := fun α ω => V ω α)).1 hV).2
  have h1 : DependsOn (rename2 g (fun ω => V ω b)) (I b : Set CoordSlot) := hDependsOn b
  have h2 : DependsOn (rename2 g (fun ω (β : s) => V ω β)) ((s.biUnion I : Finset CoordSlot) : Set CoordSlot) := by
    intro ω ω' h
    funext β
    exact hDependsOn β fun n hn => h n (by simp only [Finset.coe_biUnion, Set.mem_iUnion]; exact ⟨β, β.2, hn⟩)
  have hdisj : Disjoint (I b) (s.biUnion I) := by
    rw [Finset.disjoint_biUnion_right]
    intro β hβ
    exact hd fun e => hb (e ▸ hβ)
  have hi := (indep_of_disjoint_supports h1 h2 hdisj).rename2 g⁻¹
  rwa [← Locality.rename_mul, ← Locality.rename_mul, inv_mul_cancel] at hi

private theorem stabilizer_proj_zero {Θ : Type} (Z : SampleDomain → Θ) : stabilizerProj Z (0 : w.A.M.F) = 0 :=
  EquivariantIndependence.proj_eq_of_gram_bounds (stabilizer_fixed_closed_subcone Z).1 (stabilizer_fixed_closed_subcone Z).2 (stabilizer_fixed_closed_subcone Z).1.zero (fun v _ => le_rfl) (inner_self _).ge

theorem stabilizer_proj_box_sum (y : σ → w.A.M.F) (X : SampleDomain → ∀ α, Γ α) (U : SampleDomain → ∀ α, Φ α)
    (hPairUniform : Uniform2 fun ω α => (X ω α, U ω α))
    (hy : ∀ α, (y α).mean2 = 0 ∧ Invariant2 (fun ω => (X ω α, U ω α)) (y α)) :
    stabilizerProj X (coneSum Finset.univ y) = coneSum Finset.univ fun α => stabilizerProj (fun ω => X ω α) (y α) := by
  classical
  have hV := (nondegenerate_family_iff (E := fun α ω => (X ω α, U ω α))).1 hPairUniform
  set z : σ → w.A.M.F := fun α => stabilizerProj (fun ω => X ω α) (y α) with hz
  have hfst : ∀ α, determinedBy (fun ω => X ω α) (fun ω => (X ω α, U ω α)) := fun α ω ω' e => congrArg Prod.fst e
  have hYPolarFixed : ∀ α, InFixedPolar (y α) ∧ Invariant2 (fun ω => (X ω α, U ω α)) (y α) := fun α =>
    ⟨polar_of_mean_zero_of_dimensionProduct w.A.prod (hy α).1, (hy α).2⟩
  have hZPolarFixed : ∀ α, InFixedPolar (z α) ∧ Invariant2 (fun ω => (X ω α, U ω α)) (z α) := fun α =>
    ⟨polar_of_mean_zero_of_dimensionProduct w.A.prod (ForwardStep.firstMoment_stabilizerProj_eq_zero _ (hy α).1), (ForwardStep.fixed_proj _ (y α)).mono (hfst α)⟩
  obtain ⟨K, hK, hKFlat, -⟩ := exists_flatSubcone_of_indep hV.2 hYPolarFixed
  obtain ⟨K', hK', hSubconeFlat, hSubconeIndep⟩ := exists_flatSubcone_of_indep hV.2 hZPolarFixed
  have key : ∀ s : Finset σ, stabilizerProj (fun ω (β : s) => X ω β) (coneSum s y) = coneSum s z := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa [coneSum] using stabilizer_proj_zero (w := w) (fun ω (β : (∅ : Finset σ)) => X ω β)
    | @insert b s hb ih =>
      rw [finset_box_sum_insert_of_flat hK hb (fun i _ => hKFlat i), finset_box_sum_insert_of_flat hK' hb (fun i _ => hSubconeFlat i)]
      have hc : stabilizerProj (fun ω (β : ↥(insert b s : Finset σ)) => X ω β) (y b ⊞₂ coneSum s y) =
          stabilizerProj (pair2 (fun ω => X ω b) (fun ω (β : s) => X ω β)) (y b ⊞₂ coneSum s y) := by
        refine stabilizer_proj_eq_of_mutual_dep (fun ω ω' e => ?_) (fun ω ω' e => ?_) _
        · have e1 := congrArg Prod.fst e
          have e2 := congrArg Prod.snd e
          simp only at e1 e2
          funext ⟨β, hβ⟩
          rcases Finset.mem_insert.1 hβ with h | h
          · subst h
            exact e1
          · exact congrFun e2 ⟨β, h⟩
        · refine Prod.ext ?_ ?_
          · exact congrFun e ⟨b, Finset.mem_insert_self b s⟩
          · funext β
            exact congrFun e ⟨β, Finset.mem_insert_of_mem β.2⟩
      rw [hc]
      have hind : Indep (fun ω => (X ω b, U ω b)) (fun ω (β : s) => (X ω β, U ω β)) :=
        indep_coord_restrict_of_not_mem hPairUniform hb
      have hfix : Invariant2 (fun ω (β : s) => (X ω β, U ω β)) (coneSum s y) := by
        intro g hg
        rw [smul_finset_box_sum]
        exact DigitPartitions.finsetBoxSum_congr fun β hβ =>
          ((hYPolarFixed β).2.mono (fun ω ω' e => congrFun e ⟨β, hβ⟩)) g hg
      have hd := dist_pair_proj_sq_le_of_indep hind (Z := fun ω => X ω b) (Z' := fun ω (β : s) => X ω β) (hfst b)
        (fun ω ω' e => funext fun β => congrArg Prod.fst (congrFun e β)) (hYPolarFixed b).2 hfix (hYPolarFixed b).1 (hZPolarFixed b).1
      have hpr : fixedProj (stabilizerProj (fun ω (β : s) => X ω β) (coneSum s y)) = 0 := by
        rw [ih]
        exact (fixed_polar_iff_fixed_proj_eq_zero _).1 (hSubconeIndep _ ((WeightedDigitApproximation.subcone_of_flatSubcone hK').coneSum fun i _ => hSubconeFlat i))
      rw [hpr, show norm2 (0 : w.A.M.F) = 0 from dist_self 0, mul_zero] at hd
      have h2 := le_antisymm hd (sq_nonneg _)
      rw [dist_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h2), ih]
  have hu := key Finset.univ
  rw [← hu]
  refine stabilizer_proj_eq_of_mutual_dep (fun ω ω' e => ?_) (fun ω ω' e => ?_) _
  · funext β
    exact congrFun e ⟨β, Finset.mem_univ β⟩
  · funext β
    exact congrFun e β

end ZetaTheory.TransferCertificate.CoordinatewiseProjection
