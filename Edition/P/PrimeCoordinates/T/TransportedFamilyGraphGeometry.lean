/- Reading edition
For admissible weights (d ≠ 0), dist (B.F γ d) (B.F γ' d)^2 = ∫ (γ - γ')^2, with shear
invariance for γ ≤ γ'. Under IsDense, WindowParams, and Good, O.inducedMap preserves
cone geometry on growthMatchingClosure and isOrthoToGenerators is a box cone.
-/

module

public import P.PrimeCoordinates.G.GrowthActionCompatibilityExistence
public import P.PrimeCoordinates.U.UniformPairsAndEquivariantBoxSums

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace SignedCoordinate DegreeFiltration
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {j : ℕ} {D : WeightedSupportSystem W} {η l : ℝ} {G : LevelFunction W j}

section NumericalBounds2
variable {γ γ' : ℝ → ℝ≥0} {m : Measure ℝ} [IsFiniteMeasure m] (hm : m (Set.Ico 1 (p : ℝ))ᶜ = 0)
include hm
omit [Fact p.Prime] in
theorem isAdmissibleWeight.integrable2 (hγ : isAdmissibleWeight p γ) : Integrable (fun μ => (γ μ : ℝ)) m := by
  obtain ⟨C, hC⟩ := hγ.2
  refine Integrable.of_bound hγ.1.coe_nnreal_real.aestronglyMeasurable C ?_
  filter_upwards [mem_ae_iff.2 hm] with μ hμ
  simpa using hC ⟨μ, hμ, rfl⟩
theorem isAdmissibleWeight.integral_sub_sq_eq (hγ : isAdmissibleWeight p γ) (hγ' : isAdmissibleWeight p γ') : ∫ μ, ((γ μ : ℝ) - γ' μ) ^ 2 ∂m =
    ∫ μ, (γ μ * γ μ : ℝ) ∂m + ∫ μ, (γ' μ * γ' μ : ℝ) ∂m - 2 * ∫ μ, (γ μ * γ' μ : ℝ) ∂m := by
  have int : ∀ {a b : ℝ → ℝ≥0}, isAdmissibleWeight p a → isAdmissibleWeight p b → Integrable (fun μ => (a μ * b μ : ℝ)) m :=
    fun ha hb => (ha.mul hb).integrable2 hm
  rw [← integral_const_mul, ← integral_add (int hγ hγ) (int hγ' hγ')]
  refine .trans (integral_congr_ae (.of_forall fun μ => ?_))
    (integral_sub ((int hγ hγ).add (int hγ' hγ')) ((int hγ hγ').const_mul 2))
  simp only
  ring
end NumericalBounds2

namespace TransportedFamily
variable {M : FiniteRankModel.{0} (PrimeFieldClosure p)} (B : TransportedFamily p M) {γ γ' : ℝ → ℝ≥0} (hγ : isAdmissibleWeight p γ) (hγ' : isAdmissibleWeight p γ')
theorem F_zero_weight {d} (hd : d ≠ 0) : B.F 0 d = 0 := by
  simpa using B.F_smul_weight (isAdmissibleWeight.const 0) 0 hd
include hγ hγ'
theorem dist_sq_F_eq_integral {d} (hd : d ≠ 0) : dist (B.F γ d) (B.F γ' d) ^ 2 = ∫ μ, ((γ μ : ℝ) - γ' μ) ^ 2 ∂B.m := by
  rw [hγ.integral_sub_sq_eq B.measure_compl_support_eq_zero hγ', dist_sq_eq_norm_sq_sub_inner, ← inner_self, ← inner_self, B.gram_F_F_same hγ hγ hd, B.gram_F_F_same hγ' hγ' hd,
    B.gram_F_F_same hγ hγ' hd]
private theorem F_box_add_weight_split {d d' : CoordSpace p} (hd : LinearIndependent (ZMod p) ![d, d']) {φ} (hφ : IsAdmissibleForm p φ)
    (h₀ : φ d = 0) (h₁ : φ d' ≠ 0) : B.F γ d ⊞₂ B.F (γ + γ') d' = (B.F γ d ⊞₂ B.F γ d') ⊞₂ B.F γ' d' := by
  have ne : d ≠ 0 := hd.ne_zero 0
  have ne' : d' ≠ 0 := hd.ne_zero 1
  rw [B.F_add_weight hγ hγ' ne']
  refine (MetricCone.PairingSumZero.box_assoc2 (B.opposite_of_admissible_form hγ' hφ h₁) ?_ ?_).symm
  · rw [MetricCone.PairingSumZero, B.gram_F_F_indep hγ hγ' hd, B.gram_F_H_of_eq_zero hγ hγ' hφ ne h₀, add_zero]
  · rw [MetricCone.PairingSumZero, B.gram_F_F_same hγ hγ' ne', B.gram_F_H_of_ne_zero hγ hγ' hφ h₁, add_neg_cancel]
end TransportedFamily

theorem DegreeFiltration.linearIndependent_shear_pair (c : ZMod p) : LinearIndependent (ZMod p)
    ![(Finsupp.single 0 1 + c • Finsupp.single 1 1 : CoordSpace p), Finsupp.single 1 1] := by
  refine LinearIndependent.pair_iff.2 fun s t e => ?_
  have h₀ := DFunLike.congr_fun e 0
  have h₁ := DFunLike.congr_fun e 1
  simp at h₀ h₁
  simpa [h₀] using h₁

theorem TransportedFamily.F_box_eq_of_le {M : FiniteRankModel.{0} (PrimeFieldClosure p)} (B : TransportedFamily p M) {γ γ' : ℝ → ℝ≥0} (hγ : isAdmissibleWeight p γ) (hγ' : isAdmissibleWeight p γ')
    (le : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ ≤ γ' μ) :
    B.F γ (Finsupp.single 0 1 + Finsupp.single 1 1) ⊞₂ B.F γ' (Finsupp.single 1 1) =
      B.F γ (Finsupp.single 0 1) ⊞₂ B.F γ' (Finsupp.single 1 1) := by
  have hδ := hγ'.sub2 hγ.1
  have i₀ : LinearIndependent (ZMod p) ![(Finsupp.single 0 1 : CoordSpace p), Finsupp.single 1 1] := linear_independent_basis_pair zero_ne_one
  have i₁ : LinearIndependent (ZMod p) ![(Finsupp.single 0 1 + Finsupp.single 1 1 : CoordSpace p), Finsupp.single 1 1] := by
    simpa using linearIndependent_shear_pair (1 : ZMod p)
  have split : γ' =ᵐ[B.m] γ + (γ' - γ) := by
    filter_upwards [mem_ae_iff.2 B.measure_compl_support_eq_zero] with μ hμ using (add_tsub_cancel_of_le (le μ hμ)).symm
  have fin : ∀ c : ZMod p, IsAdmissibleForm p (Finsupp.lapply 1 - c • Finsupp.lapply 0) := fun c =>
    ⟨fun e => by simpa using LinearMap.congr_fun e (Finsupp.single 1 1),
      (eventually_ge_atTop 2).mono fun n hn => by
        simp [e, Finsupp.single_eq_of_ne (show 1 ≠ n by omega), Finsupp.single_eq_of_ne (show 0 ≠ n by omega)]⟩
  rw [B.F_congr_ae hγ' (hγ.add hδ) split (by simp), B.F_box_add_weight_split hγ hδ i₁ (fin 1) (by simp) (by simp),
    B.F_box_add_weight_split hγ hδ i₀ (fin 0) (by simp) (by simp), B.F_add_box_eq hγ i₀]

namespace GrowthActionCompatibility
variable [W.IsDense] (O : GrowthActionCompatibility D η l G) (h : WindowParams p η l) (hG : Good D η l j G) {g : LinearGroup p j}
def isOrthoToGenerators (g : LinearGroup p j) (y : O.T.N.F) : Prop :=
  ∀ i, MetricCone.PairingSumZero (O.G' (basisImage g i)) (O.lowerSumExcept g i) y ∧ pairing2 (O.G' (basisImage g i)) y = 0
omit [W.IsDense] in
theorem transfer_smul2 (c : ℝ≥0) (u : W.M.F) : O.inducedMap (c • u) = c • O.inducedMap u := O.T.transfer_smul2 c u
include h hG
section growthMatchingClosure
variable {u u' : W.M.F} (hu : u ∈ growthMatchingClosure G g) (hu' : u' ∈ growthMatchingClosure G g)
include hu hu'
theorem inducedMap_box : O.inducedMap (u ⊞₂ u') = O.inducedMap u ⊞₂ O.inducedMap u' := (map_preserves_cone_geometry h hG O.T hu hu').2.1
theorem inducedMap_gram : pairing2 (O.inducedMap u) (O.inducedMap u') = pairing2 u u' := (map_preserves_cone_geometry h hG O.T hu hu').2.2
theorem inducedMap_dist : dist (O.inducedMap u) (O.inducedMap u') = dist u u' := (map_preserves_cone_geometry h hG O.T hu hu').1
theorem inducedMap_injective (e : O.inducedMap u = O.inducedMap u') : u = u' := by
  rw [← dist_eq_zero, ← O.inducedMap_dist h hG hu hu', e, dist_self]
end growthMatchingClosure

omit O in
theorem gram_up_self {L : SampleDomain → ZMod (p ^ (j + 1))} (hL : Uniform2 L) :
    pairing2 (G.up (j + 1) L) (G.up (j + 1) L) = j * windowLogWidth η := by
  rw [inner_self, hG.norm_sq_eq_level_mul_windowLogWidth h (hL.comp (balanced_reduce j.le_succ))]
omit O in
theorem up_matchesGrowth_single (g : LinearGroup p j) (i : ℕ) : EventuallyMatchesGrowth G g (Finsupp.single i (1 : ℝ≥0)) (G.up (j + 1) (evenLinearForm (basisImage g i))) :=
  have up := hG.up_properties h j.le_succ
  eventualEquality_single_weight h hG g i up.1.eqv (by simpa using up.2.2.1) fun L hL => by simpa using gram_up_self h hG hL
omit O in
theorem partition_matchesGrowth_single (g : LinearGroup p j) (i : ℕ) : EventuallyMatchesGrowth G g (Finsupp.single i (1 : ℝ≥0)) (partitionValue W (evenLinearForm (basisImage g i))) :=
  eventualEquality_single_weight h hG g i partitionElement_equivariant (by simpa using partition_element_le_self) fun L hL => by
    simpa using (hG.up_properties h j.le_succ).2.2.2.2.1 L hL
theorem gram_generator_self (g : LinearGroup p j) (i : ℕ) : pairing2 (O.G' (basisImage g i)) (O.G' (basisImage g i)) = j * windowLogWidth η := by
  rw [O.inducedMap_gram h hG (up_matchesGrowth_single h hG g i).mem_growthMatchingClosure (up_matchesGrowth_single h hG g i).mem_growthMatchingClosure, gram_up_self h hG (nondegenerate_transformed_basis g i)]

theorem transported_isOrtho (g : LinearGroup p j) {γ} (hγ : isAdmissibleWeight p γ) {d} (hd : d ≠ 0) : O.isOrthoToGenerators g (O.Z.F γ d) := fun i =>
  ⟨((O.adapted_growth_cancellation_and_gram h hG g i).1.compatible_iff_inner_add_eq_zero _).1 (O.lowElement_cancels_and_orthogonal h hG hγ g i hd).1,
    ((O.cancelled_growth_of_reduce_ne_zero h hG (reduce_basis_image_ne_zero g i)).pairings_eq_zero_and_cancels hγ).1 d hd⟩
theorem ortho_set_closed (g : LinearGroup p j) : IsBoxCone {y | O.isOrthoToGenerators g y} where
  zero i := ⟨compatible_zero _ _, inner_zero_right2 _⟩
  smul c y hy i := ⟨(hy i).1.smul c, by rw [inner_smul_right2, (hy i).2, mul_zero]⟩
  box x hx y hy i := ⟨MetricCone.PairingSumZero.box (O.adapted_growth_cancellation_and_gram h hG g i).1 (hx i).1 (hy i).1, by
    rw [MetricCone.PairingSumZero.inner_box_of_compatible (O.adapted_growth_cancellation_and_gram h hG g i).1 (hx i).1 (hy i).1, (hx i).2, (hy i).2, add_zero]⟩
theorem gram_two_generator_combo {y y' : O.T.N.F} (hy : O.isOrthoToGenerators g y) (hy' : O.isOrthoToGenerators g y') (a b a' b' : ℝ≥0) :
    let x := a • O.G' (basisImage g 0) ⊞₂ b • O.G' (basisImage g 1)
    let x' := a' • O.G' (basisImage g 0) ⊞₂ b' • O.G' (basisImage g 1)
    pairing2 (x ⊞₂ y) (x' ⊞₂ y') = pairing2 x x' + pairing2 y y' ∧ (x ⊞₂ y) ⊞₂ (x' ⊞₂ y') = (x ⊞₂ x') ⊞₂ (y ⊞₂ y') := by
  refine (orthogonal_subcones_box_identities (flat_subcone_two_generators _ _).toIsBoxCone (O.ortho_set_closed h hG g) ?_ ⟨a, b, rfl⟩ ⟨a', b', rfl⟩ hy hy').2
  rintro _ ⟨a, b, rfl⟩ y hy
  obtain ⟨hOpposite, off⟩ := O.adapted_growth_cancellation_and_gram h hG g 1
  have hOffAux := (hOpposite.compatible_iff_inner_add_eq_zero _).1 (off _ ((hG.up_properties h j.le_succ).1.eqv.adapted_of_ne_basis_index g one_ne_zero)).1
  rw [inner_comm, MetricCone.PairingSumZero.inner_box_right_of_pairingSumZero (smul_box_eq_zero hOpposite b) ((MetricCone.PairingSumZero.smul hOffAux a).smul_left2 b) ((hy 1).1.smul_left2 b),
    inner_smul_right2, inner_smul_right2, inner_comm y, inner_comm y, (hy 0).2, (hy 1).2]
  simp
theorem gram_and_box_one_generator {y y' : O.T.N.F} (hy : O.isOrthoToGenerators g y) (hy' : O.isOrthoToGenerators g y') (a a' : ℝ≥0) :
    pairing2 (a • O.G' (basisImage g 0) ⊞₂ y) (a' • O.G' (basisImage g 0) ⊞₂ y') = a * a' * (j * windowLogWidth η) + pairing2 y y' ∧
    (a • O.G' (basisImage g 0) ⊞₂ y) ⊞₂ (a' • O.G' (basisImage g 0) ⊞₂ y') = (a + a') • O.G' (basisImage g 0) ⊞₂ (y ⊞₂ y') := by
  simpa [inner_smul_smul, O.gram_generator_self h hG, smul_box_smul_same] using O.gram_two_generator_combo h hG hy hy' a 0 a' 0
theorem box_rearrange_generators {y y' : O.T.N.F} (hy : O.isOrthoToGenerators g y) (hy' : O.isOrthoToGenerators g y') (a b : ℝ≥0) :
    (a • O.G' (basisImage g 0) ⊞₂ y) ⊞₂ (b • O.G' (basisImage g 1) ⊞₂ y') =
      (a • O.G' (basisImage g 0) ⊞₂ b • O.G' (basisImage g 1)) ⊞₂ (y ⊞₂ y') := by
  simpa using (O.gram_two_generator_combo h hG hy hy' a 0 0 b).2
end GrowthActionCompatibility

end AuxiliaryTheory.PrimeCoordinates
