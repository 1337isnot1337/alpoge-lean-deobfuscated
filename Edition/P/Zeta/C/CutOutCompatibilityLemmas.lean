/- Reading edition
Shows the weighted cut-out and stabilizer projections commute with sums of graded families
on nondegenerate independent inputs, vanish on zero, and commute with stacking and pushing
of product families.
-/

module

public import P.Zeta.G.GradedFamilyChartAveraging
import P.PrimeCoordinates.A.ApproximateShiftInvarianceOrder
import P.PrimeCoordinates.C.CutOutWeightProjections
import P.PrimeCoordinates.F.FixedPolarOrthogonalityAndBoxSums
import P.PrimeCoordinates.S.SignedDigitExpansionPartitions
import P.PrimeCoordinates.C.ClosedSubconeAndFixedProjectionEstimates
import P.PrimeCoordinates.G.GeneralPositionDigitPartitions
import P.PrimeCoordinates.B.BoxSumAndControlledApproxCalculus
import P.PrimeCoordinates.D.DigitPartitionGeometryLemmas
import P.PrimeCoordinates.F.FixedPointProjectionStabilizer
import P.PrimeCoordinates.B.BoxSumAndIndependenceToolkit
import P.PrimeCoordinates.N.NondegenerateVariablesAndDigitRecombination
import P.PrimeCoordinates.C.CoordinateBlocksAndIndependentCopies
import P.Zeta.C.CoordinatewiseStabilizerProjection

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {w : ZeroEstimates.Setup2}

namespace TransferCertificate

section Split

variable {Γ Δ : Type} [Fintype Γ] [Fintype Δ]

theorem cutOut_add_of_nondegenerate_pair (θ : ℝ≥0) (ξ : StructuralData w Γ) (y : StructuralData w Δ) (A : SampleDomain → Γ) (X : SampleDomain → Δ)
    (h : Uniform2 (pair2 A X)) :
    cut2 w.A.toEquivariantModel θ (ξ.Y A ⊞₂ y.Y X) =
      cut2 w.A.toEquivariantModel θ (ξ.Y A) ⊞₂ cut2 w.A.toEquivariantModel θ (y.Y X) := by
  have hA : Uniform2 A := h.toPaired
  have hXNondeg : Uniform2 X := h.snd
  have hb := weight_cut_box_defect_le hA h.linear_independent_of_cover (ξ.fix A hA) (y.fix X hXNondeg) θ (polar_of_mean_zero_of_dimensionProduct w.A.prod (ξ.mean A hA))
    (polar_of_mean_zero_of_dimensionProduct w.A.prod (cut_mean θ ξ A hA))
  have hpr : fixedProj (cut2 w.A.toEquivariantModel θ (y.Y X)) = 0 :=
    (fixed_polar_iff_fixed_proj_eq_zero _).1 (polar_of_mean_zero_of_dimensionProduct w.A.prod (cut_mean θ y X hXNondeg))
  rw [hpr, show norm2 (0 : w.A.M.F) = 0 from dist_self 0, mul_zero] at hb
  have h2 := le_antisymm hb (sq_nonneg _)
  exact dist_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h2)

theorem stabilizerProj_add_pair {Γ₂ Δ₂ : Type} [Fintype Γ₂] [Fintype Δ₂] (ξ : StructuralData w (Γ × Γ₂)) (y : StructuralData w (Δ × Δ₂))
    (A₁ : SampleDomain → Γ) (A₂ : SampleDomain → Γ₂) (X₁ : SampleDomain → Δ) (X₂ : SampleDomain → Δ₂)
    (h : Uniform2 (pair2 (pair2 A₁ A₂) (pair2 X₁ X₂))) :
    stabilizerProj (pair2 A₁ X₁) (ξ.Y (pair2 A₁ A₂) ⊞₂ y.Y (pair2 X₁ X₂)) =
      stabilizerProj A₁ (ξ.Y (pair2 A₁ A₂)) ⊞₂ stabilizerProj X₁ (y.Y (pair2 X₁ X₂)) := by
  have hN := polar_of_mean_zero_of_dimensionProduct w.A.prod (ξ.mean _ h.toPaired)
  have hN₀ := polar_of_mean_zero_of_dimensionProduct w.A.prod (ForwardStep.firstMoment_stabilizerProj_eq_zero A₁ (ξ.mean _ h.toPaired))
  have hd := dist_pair_proj_sq_le_of_indep h.linear_independent_of_cover (Z := A₁) (Z' := X₁) (fun ω ω' e => congrArg Prod.fst e)
    (fun ω ω' e => congrArg Prod.fst e) (ξ.fix _ h.toPaired) (y.fix _ h.snd) hN hN₀
  have hpr : fixedProj (stabilizerProj X₁ (y.Y (pair2 X₁ X₂))) = 0 :=
    (fixed_polar_iff_fixed_proj_eq_zero _).1 (polar_of_mean_zero_of_dimensionProduct w.A.prod (ForwardStep.firstMoment_stabilizerProj_eq_zero X₁ (y.mean _ h.snd)))
  rw [hpr, show norm2 (0 : w.A.M.F) = 0 from dist_self 0, mul_zero] at hd
  have h2 := le_antisymm hd (sq_nonneg _)
  exact dist_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h2)

theorem cutOut_add_partition_eq2 (y : StructuralData w Γ) (X : SampleDomain → Γ) (hX : Uniform2 X) :
    cut2 w.A.toEquivariantModel 1 (y.Y X ⊞₂ partitionValue w.A.toEquivariantModel X) = y.Y X := by
  obtain ⟨B, hB⟩ := DigitPartitionGeometry.exists_signed_digit_expansion2 hX
  have hfy := y.fix X hX
  have hPartitionFixed : Invariant2 X (partitionValue w.A.toEquivariantModel X) := partitionElement_fixedByStabilizer hX.1
  have hu : Invariant2 X (y.Y X ⊞₂ partitionValue w.A.toEquivariantModel X) := (stabilizer_fixed_closed_subcone X).1.box _ hfy _ hPartitionFixed
  rw [signedStep_eq hB hu 1, ← SignedDigitExpansion.Is.top (W := w.A.toEquivariantModel) hB]
  have hTopAddEqZero : B.top w.A.toEquivariantModel ⊞₂ B.neg2 w.A.toEquivariantModel = 0 := SignedDigitExpansion.of_equiv2 B
  have hp : Orthogonal2 (B.top w.A.toEquivariantModel) (B.neg2 w.A.toEquivariantModel) (y.Y X) :=
    DigitPartitions.orthogonal_top_neg (DigitPartitions.on_of_fixed hB hfy)
  have h1 := (Orthogonal2.box_smul_add_and_cancel hTopAddEqZero hp 0 1).2
  rw [zero_add, one_smul, one_smul, MetricCone.zero_smul2, MetricCone.box_zero] at h1
  rw [one_smul, h1]
  exact EquivariantIndependence.proj_eq_of_gram_bounds (stabilizer_fixed_closed_subcone X).1 (stabilizer_fixed_closed_subcone X).2 hfy (fun v _ => le_rfl) (inner_self _).ge

theorem dist_add_independent_cancel {X : SampleDomain → Γ} {W : SampleDomain → Δ} (hX : Loc X) (hW : Loc W) (hIndepXW2 : Indep X W)
    {u u' p : w.A.M.F} (hu : Invariant2 X u) (hu' : Invariant2 X u') (hp : Invariant2 W p) (hu0 : u.mean2 = 0)
    (hUPrimeMomentZero : u'.mean2 = 0) (hp0 : p.mean2 = 0) :
    dist (u ⊞₂ p) (u' ⊞₂ p) = dist u u' := by
  have hN := polar_of_mean_zero_of_dimensionProduct w.A.prod hu0
  have hN' := polar_of_mean_zero_of_dimensionProduct w.A.prod hUPrimeMomentZero
  have hSumPolar : InFixedPolar (u ⊞₂ u') := polar_of_mean_zero_of_dimensionProduct w.A.prod (by rw [Filtration2.degree_box, hu0, hUPrimeMomentZero, add_zero])
  obtain ⟨hd, -, -⟩ := indep_product_formulas hIndepXW2 hN hN' hSumPolar hu hu' hp hp
  rw [dist_self] at hd
  have h2 : dist (u ⊞₂ p) (u' ⊞₂ p) ^ 2 = dist u u' ^ 2 := by rw [hd]; ring
  exact (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 h2

end Split

private theorem cutOut_zero2 {Θ : Type} [Fintype Θ] (θ : ℝ≥0) (X : SampleDomain → Θ) (hX : Uniform2 X) :
    cut2 w.A.toEquivariantModel θ (0 : w.A.M.F) = 0 := by
  have hm : (cut2 w.A.toEquivariantModel θ (0 : w.A.M.F)).mean2 = 0 := cut_mean θ (ZetaTheory.TransferCertificate.topPath : StructuralData w Θ) X hX
  have hc : Loc (fun _ : SampleDomain => ()) := ⟨∅, fun _ _ _ => rfl⟩
  have hf : Invariant2 (fun _ : SampleDomain => ()) (cut2 w.A.toEquivariantModel θ (0 : w.A.M.F)) :=
    weight_cut_preserves_fixed hc ((stabilizer_fixed_closed_subcone _).1.zero) θ
  have h1 : stabilizerProj (fun _ : SampleDomain => ()) (cut2 w.A.toEquivariantModel θ (0 : w.A.M.F)) = cut2 w.A.toEquivariantModel θ 0 :=
    EquivariantIndependence.proj_eq_of_gram_bounds (stabilizer_fixed_closed_subcone _).1 (stabilizer_fixed_closed_subcone _).2 hf (fun v _ => le_rfl) (inner_self _).ge
  rw [stabilizer_proj_const] at h1
  rw [← h1]
  exact (fixed_polar_iff_fixed_proj_eq_zero _).1 (polar_of_mean_zero_of_dimensionProduct w.A.prod hm)

private theorem indep_coord_of_nondegenerate {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type} [∀ α, Fintype (Γ α)]
    {X : SampleDomain → ∀ α, Γ α} (hX : Uniform2 X) {b : σ} {s : Finset σ} (hb : b ∉ s) :
    Indep (fun ω => X ω b) (fun ω (β : s) => X ω β) := by
  obtain ⟨g, I, hd, hGSpec⟩ := mutuallyIndep.exists_injective_variable_code ((nondegenerate_family_iff (E := fun α ω => X ω α)).1 hX).2
  have h1 : DependsOn (rename2 g (fun ω => X ω b)) (I b : Set CoordSlot) := hGSpec b
  have h2 : DependsOn (rename2 g (fun ω (β : s) => X ω β)) ((s.biUnion I : Finset CoordSlot) : Set CoordSlot) := by
    intro ω ω' h
    funext β
    exact hGSpec β fun n hn => h n (by simp only [Finset.coe_biUnion, Set.mem_iUnion]; exact ⟨β, β.2, hn⟩)
  have hdisj : Disjoint (I b) (s.biUnion I) := by
    rw [Finset.disjoint_biUnion_right]
    intro β hβ
    exact hd fun e => hb (e ▸ hβ)
  have hi := (indep_of_disjoint_supports h1 h2 hdisj).rename2 g⁻¹
  rwa [← Locality.rename_mul, ← Locality.rename_mul, inv_mul_cancel] at hi

section Pi

variable {σ : Type} [Fintype σ] [DecidableEq σ] {Γ Φ : σ → Type} [∀ α, Fintype (Γ α)]
  [∀ α, Fintype (Φ α)]

theorem zeroSet_stack_comm (θ : ℝ≥0) (F : ∀ α, StructuralData w (Γ α)) (X : SampleDomain → ∀ α, Γ α) (hX : Uniform2 X) :
    (cutOutInWeight θ (StructuralData.stack F)).Y X = (StructuralData.stack fun α => cutOutInWeight θ (F α)).Y X := by
  classical
  show cut2 w.A.toEquivariantModel θ (StructuralData.lowerProfile F X) = StructuralData.lowerProfile (fun α => cutOutInWeight θ (F α)) X
  unfold StructuralData.lowerProfile
  set E : ∀ α, SampleDomain → Γ α := fun α o => X o α with hE
  have hFamilyNondeg := (nondegenerate_family_iff (E := E)).1 hX
  set x : σ → w.A.M.F := fun α => (F α).Y (E α) with hx
  set x' : σ → w.A.M.F := fun α => cut2 w.A.toEquivariantModel θ (x α) with hx'
  show cut2 w.A.toEquivariantModel θ (coneSum Finset.univ x) = coneSum Finset.univ x'
  have hN : ∀ α, InFixedPolar (x α) ∧ Invariant2 (E α) (x α) := fun α =>
    ⟨polar_of_mean_zero_of_dimensionProduct w.A.prod ((F α).mean _ (hFamilyNondeg.1 α)), (F α).fix _ (hFamilyNondeg.1 α)⟩
  have hN' : ∀ α, InFixedPolar (x' α) ∧ Invariant2 (E α) (x' α) := fun α =>
    ⟨polar_of_mean_zero_of_dimensionProduct w.A.prod (cut_mean θ (F α) _ (hFamilyNondeg.1 α)), cut_fix θ (F α) _ (hFamilyNondeg.1 α)⟩
  obtain ⟨K, hK, hMemK, -⟩ := exists_flatSubcone_of_indep hFamilyNondeg.2 hN
  obtain ⟨K', hK', hMemKPrime, hKPrimeAux⟩ := exists_flatSubcone_of_indep hFamilyNondeg.2 hN'
  have key : ∀ s : Finset σ, cut2 w.A.toEquivariantModel θ (coneSum s x) = coneSum s x' := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa [coneSum] using cutOut_zero2 θ X hX
    | @insert b s hb ih =>
      rw [finset_box_sum_insert_of_flat hK hb (fun i _ => hMemK i), finset_box_sum_insert_of_flat hK' hb (fun i _ => hMemKPrime i)]
      have hind : Indep (fun ω => X ω b) (fun ω (β : s) => X ω β) := indep_coord_of_nondegenerate hX hb
      have hfix : Invariant2 (fun ω (β : s) => X ω β) (coneSum s x) := by
        intro g hg
        rw [smul_finset_box_sum]
        exact DigitPartitions.finsetBoxSum_congr fun β hβ =>
          ((hN β).2.mono (fun ω ω' e => congrFun e ⟨β, hβ⟩)) g hg
      have hb' := weight_cut_box_defect_le (hFamilyNondeg.1 b) hind (hN b).2 hfix θ (hN b).1 (hN' b).1
      have hpr : fixedProj (cut2 w.A.toEquivariantModel θ (coneSum s x)) = 0 := by
        rw [ih]
        exact (fixed_polar_iff_fixed_proj_eq_zero _).1 (hKPrimeAux _ ((WeightedDigitApproximation.subcone_of_flatSubcone hK').coneSum fun i _ => hMemKPrime i))
      rw [hpr, show norm2 (0 : w.A.M.F) = 0 from dist_self 0, mul_zero] at hb'
      have h2 := le_antisymm hb' (sq_nonneg _)
      rw [dist_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h2), ih]
  exact key Finset.univ

def piProdEquiv : (∀ α, Γ α) × (∀ α, Φ α) ≃ ∀ α, Γ α × Φ α := (Equiv.arrowProdEquivProdArrow _ _ _).symm

theorem push_comap_stack_comm [∀ α, Nonempty (Φ α)] (F : ∀ α, StructuralData w (Γ α × Φ α)) (X : SampleDomain → ∀ α, Γ α) (hX : Uniform2 X) :
    (push (comap2 piProdEquiv (uniform_fibers_equiv piProdEquiv) (StructuralData.stack F))).Y X = (StructuralData.stack fun α => push (F α)).Y X := by
  classical
  obtain ⟨U, hU, hUX⟩ := exists_nondegenerate_indep (∀ α, Φ α) hX.1
  have hPairXUNondeg : Uniform2 (pair2 X U) := nondegenerate_pair_iff.2 ⟨hX, hU, hUX.symm⟩
  have hV : Uniform2 fun ω α => (X ω α, U ω α) := nondegenerate_comp_balanced (uniform_fibers_equiv piProdEquiv) (pair2 X U) hPairXUNondeg
  have hPairFamilyNondeg := (nondegenerate_family_iff (E := fun α ω => (X ω α, U ω α))).1 hV
  rw [push_apply_of_nondegenerate_pair _ X U hPairXUNondeg]
  have hR : (StructuralData.stack fun α => push (F α)).Y X =
      coneSum Finset.univ fun α => stabilizerProj (fun o => X o α) ((F α).Y fun o => (X o α, U o α)) := by
    show coneSum _ _ = _
    exact DigitPartitions.finsetBoxSum_congr fun α _ => push_apply_of_nondegenerate_pair (F α) _ _ (hPairFamilyNondeg.1 α)
  rw [hR]
  exact CoordinatewiseProjection.stabilizer_proj_box_sum _ X U hV fun α => ⟨(F α).mean _ (hPairFamilyNondeg.1 α), (F α).fix _ (hPairFamilyNondeg.1 α)⟩

end Pi

end TransferCertificate

end ZetaTheory
