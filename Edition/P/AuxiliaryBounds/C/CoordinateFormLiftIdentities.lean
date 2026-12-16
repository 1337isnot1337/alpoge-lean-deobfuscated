/- Reading edition
Gathers identities for reduced coordinate basis vectors, linear independence from dual
forms, span invariance, and growth matching of shifted pairs, ending with a Gram lower
bound for an explicit lift.
-/

module

public import P.AuxiliaryBounds.N.NondegenerateSequenceLimits
public import P.AuxiliaryBounds.P.PencilFibreInterpolationLifts

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.EvalBounds
open _root_.AuxiliaryTheory _root_.AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace
variable {p : ℕ} [Fact p.Prime]

section TransportedFamily
theorem linear_independent_pair_of_dual {d d' : CoordSpace p} {φ : CoordDual p} (hd : d ≠ 0) (h : φ d = 0) (h' : φ d' ≠ 0) :
    LinearIndependent (ZMod p) ![d, d'] := by
  refine LinearIndependent.pair_iff.2 fun s t e => ?_
  have e' := congrArg φ e
  simp [h, h'] at e'
  subst e'
  simp_all
theorem isAdmissibleForm_lapply (a : ℕ) : IsAdmissibleForm p (Finsupp.lapply a) := DenseLattice.isAdmissibleForm_lapply a
variable {M : FiniteRankModel.{0} (PrimeFieldClosure p)} (B : TransportedFamily p M) {γ γ' δ : ℝ → ℝ≥0} (hγ : isAdmissibleWeight p γ)
  (hγ' : isAdmissibleWeight p γ') {d d' : CoordSpace p} {φ φ' : CoordDual p} (hφ : IsAdmissibleForm p φ) (hφ' : IsAdmissibleForm p φ')
include hγ hγ' hφ hφ'
theorem splitPowerCoordinates (h₁ : φ d ≠ 0) (h₂ : φ' d' ≠ 0) (h₃ : φ' d = 0) {k k' : M.F} (hk : B.isCancelledAll k)
    (hk' : B.isCancelledAll k') :
    (k ⊞₂ B.F γ d) ⊞₂ (k' ⊞₂ B.F γ' d') = (k ⊞₂ k') ⊞₂ (B.F γ d ⊞₂ B.F γ' d') := by
  have hd : d ≠ 0 := fun e => h₁ (by rw [e, map_zero])
  have o := B.of_equiv2 hγ' hφ' h₂
  have K := (is_fibre_closed_cone_cancels_on_steps B.lattice_unitDim_eq o).cone
  have hFiltrationCompatible : Filtration2.CancelsOnSteps (B.F γ' d') (B.H γ' φ') (B.F γ d) := (o.compatible_iff_inner_add_eq_zero _).2 (by
    rw [B.gram_F_F_indep hγ hγ' (linear_independent_pair_of_dual hd h₃ h₂), B.gram_F_H_of_eq_zero hγ hγ' hφ' hd h₃, add_zero])
  have hKWeight := (hk.weight3 hγ').2.2 d' φ' hφ' h₂
  have hKPrimeWeight := (hk'.weight3 hγ').2.2 d' φ' hφ' h₂
  rw [← o.box_add_assoc (K.box _ hKWeight _ hFiltrationCompatible) hKPrimeWeight, box_comm (k ⊞₂ _) k', ← (B.of_equiv2 hγ hφ h₁).box_add_assoc
    ((hk'.weight3 hγ).2.2 d φ hφ h₁) ((hk.weight3 hγ).2.2 d φ hφ h₁), box_comm k' k,
    o.box_add_assoc (K.box _ hKWeight _ hKPrimeWeight) hFiltrationCompatible]
theorem integral_sq_le_gram_F_add (hδ : isAdmissibleWeight p δ) (le : δ ≤ γ) (le' : δ ≤ γ') (h₁ : φ d = 1) (h₂ : φ d' = 0)
    (h₃ : φ' d = 0) (h₄ : φ' d' = 1) :
    ∫ μ, (δ μ * δ μ : ℝ) ∂B.m ≤ pairing2 (B.F δ d) (B.F γ d' ⊞₂ B.F γ' (d + d')) := by
  have ha := hγ.sub2 hδ.1
  have hb := hγ'.sub2 hδ.1
  have hd : d ≠ 0 := fun e => by simp [e] at h₁
  have li := linear_independent_pair_of_dual hd h₃ (show φ' d' ≠ 0 by simp [h₄])
  have hD := linear_independent_pair_of_dual (d' := d + d') hd h₃ (by simp [h₃, h₄])
  have hψ : ∀ α, IsAdmissibleForm p (![φ, φ' - φ] α) := fun α => by
    fin_cases α
    · exact hφ
    · refine ⟨fun e => by simpa [h₂, h₄] using LinearMap.congr_fun e d', ?_⟩
      filter_upwards [hφ.2, hφ'.2] with n e e'
      simp [e, e']
  obtain ⟨𝒦, flat, mem, -⟩ := B.exists_common_cancellation_set ![d + d', d'] ![φ, φ' - φ] hψ fun α β => by
    fin_cases α <;> fin_cases β <;> simp [h₁, h₂, h₃, h₄]
  have m₀ : ∀ ε, isAdmissibleWeight p ε → B.F ε (d + d') ∈ 𝒦 := fun ε hε => (mem ε 0 hε).1
  have m₁ : ∀ ε, isAdmissibleWeight p ε → B.F ε d' ∈ 𝒦 := fun ε hε => (mem ε 1 hε).1
  have s : ∀ ε, δ ≤ ε → ε = δ + (ε - δ) := fun ε le => (add_tsub_cancel_of_le le).symm
  rw [s γ le, s γ' le']
  rw [B.F_add_weight hδ ha (show d' ≠ 0 from li.ne_zero 1),
    B.F_add_weight hδ hb (show d + d' ≠ 0 from hD.ne_zero 1),
    EvalBounds.box_box_comm2 flat (m₁ δ hδ) (m₁ _ ha) (m₀ δ hδ) (m₀ _ hb), box_comm (B.F δ d'),
    B.F_add_box_eq hδ li]
  refine le_trans ?_ ((add_le_add (inner_box_left_of_compatible _ _ _) (inner_box_left_of_compatible _ _ _)).trans (inner_box_left_of_compatible _ _ _))
  rw [B.gram_F_F_same hδ hδ hd, B.gram_F_F_indep hδ hδ li, B.gram_F_F_indep hδ ha li, B.gram_F_F_indep hδ hb hD]
  simp
end TransportedFamily

variable {W : ResidueClosureModel p} {j : ℕ}
theorem reduce_coeffs_basis (m : ℕ) : reduceCoeffs (basisVector m : PrimePowerCoordSpace p j) = Finsupp.single m 1 := DenseLattice.reduce_coeffs_basis m
theorem reduce_coeffs_add (a b : PrimePowerCoordSpace p j) : reduceCoeffs (a + b) = reduceCoeffs a + reduceCoeffs b := DenseLattice.reduce_coeffs_add a b
theorem reduceCoeffs_basis_ne_zero (m : ℕ) : reduceCoeffs (basisVector m : PrimePowerCoordSpace p j) ≠ 0 := LinearCombinations.reduceCoeffs_basis_ne_zero m
theorem nondegenerate_seq_even_linear_form_basis : NondegenerateSeq fun m => evenForm (basisVector m : PrimePowerCoordSpace p j) := fun _ _ _ i => nondegenerate_even_linear_form_family 1 i
theorem exists_shear_survives {m : ℕ} (hm : m ≠ 0) :
    ∃ g : LinearGroup p j, basisImage g 0 = basisVector 0 + basisVector m ∧ basisImage g m = basisVector m := by
  have e : (fun i => reduceCoeffs (![basisVector 0 + basisVector m, basisVector m] i : PrimePowerCoordSpace p j)) =
      ![Finsupp.single 0 1 + Finsupp.single m 1, Finsupp.single m 1] := by
    funext i
    fin_cases i <;> simp [reduce_coeffs_add, reduce_coeffs_basis]
  obtain ⟨g, hg⟩ := exists_uniform_realization ![basisVector 0 + basisVector m, basisVector m]
    (e ▸ linear_independent_pair_of_dual (φ := Finsupp.lapply m - Finsupp.lapply 0)
      (fun h => by simpa [hm, hm.symm] using DFunLike.congr_fun h 0) (by simp [hm, hm.symm])
      (by simp [hm, hm.symm]))
    ⟨![0, m], fun a b e => by fin_cases a <;> fin_cases b <;> simp_all [eq_comm]⟩
  exact ⟨g, hg 0, hg 1⟩
private theorem span_survives_pair_eq_of_shear (g : LinearGroup p j) {m : ℕ} (g₀ : basisImage g 0 = basisVector 0 + basisVector m) (hEvalM : basisImage g m = basisVector m) :
    Submodule.span (ZMod (p ^ (j + 1))) (basisImage g '' ({0, m} : Finset ℕ)) =
      Submodule.span (ZMod (p ^ (j + 1))) (basisImage 1 '' ({0, m} : Finset ℕ)) := by
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq, Set.image_singleton, g₀,
    hEvalM, DenseLattice.identity_generator_eq_standard_coordinate]
  refine Submodule.span_eq_span ?_ ?_ <;> rintro v (rfl | rfl) <;>
    rw [SetLike.mem_coe, Submodule.mem_span_pair]
  exacts [⟨1, 1, by simp⟩, ⟨0, 1, by simp⟩, ⟨1, -1, by simp⟩, ⟨0, 1, by simp⟩]
theorem signed_coordinate_sum_two_nonneg_singles (g : LinearGroup p j) {a b : ℕ} (hab : a ≠ b) {s t : ℝ≥0} (hs : s ≠ 0) (ht : t ≠ 0) :
    weightedBoxSum W evenEmbedding g (Finsupp.single a (s : ℝ) + Finsupp.single b (t : ℝ)) =
      s • partitionValue W (evenForm (basisImage g a)) ⊞₂ t • partitionValue W (evenForm (basisImage g b)) := by
  rw [weightedBoxSum, LinearCombinations.finset_box_sum_of_subset_pair hab, (coordinate_expansion_is_even_linear_form g a).top, (coordinate_expansion_is_even_linear_form g b).top]
  · simp [LinearCombinations.signed_smul_of_nonneg, Finsupp.single_apply, hab, hab.symm]
  · exact Finsupp.support_add.trans
      (Finset.union_subset_union Finsupp.support_single_subset Finsupp.support_single_subset)
  · intro i hi
    rw [Finsupp.notMem_support_iff.1 hi]
    exact (LinearCombinations.signed_smul_of_nonneg _ _ 0).trans (MetricCone.zero_smul2 _)
private theorem add_eq_of_smul_le {K : Type} [Field K] {M : FiniteRankModel.{0} K} {w a b : M.F} {c ϱ : ℝ≥0}
    (le : c ≤ ϱ) (e : c • w ⊞₂ c • a = c • w ⊞₂ c • b) : ϱ • w ⊞₂ c • a = ϱ • w ⊞₂ c • b := by
  obtain ⟨δ, rfl⟩ := exists_add_of_le le
  have k : ∀ v, (c + δ) • w ⊞₂ c • v = (c • w ⊞₂ c • v) ⊞₂ δ • w := fun v => by
    rw [box_comm ((c + δ) • w), ← PrimeCoordinates.box_smul_assoc, box_comm (c • v)]
  rw [k, k, e]
variable [W.IsDense] {D : WeightedSupportData W} {η l : ℝ} {G : DigitFamily W j} {O : GrowthLiftData D η l G} (h : WindowBounds p η l)
  (hG : Good D η l j G) {c ϱ : ℝ≥0} {β : ℝ → ℝ≥0} {x : DigitFamily W (j + 1)} (hx : O.Lift ϱ β x)
  {m : ℕ} (hm : m ≠ 0)
omit [W.IsDense] in
theorem eqv_smul_partition_element (c : ℝ≥0) : Eqv fun E : SampleDomain → ZMod (p ^ (j + 1)) => c • partitionValue W E :=
  partitionElement_equivariant.smul c
include h hG
theorem eventually_matches_growth_partition_element (g : LinearGroup p j) (i : ℕ) (c : ℝ≥0) :
    IsEventualGramLift G g (Finsupp.single i c) (c • partitionValue W (evenForm (basisImage g i))) :=
  ((GrowthLiftData.eventually_matches_growth_partition_element h hG g i).smul h hG c).congr h hG (congrArg _ (by simp))
include hx hm
theorem shifted_partition_two_coord_weights (hc : c ≠ 0) (le : c ≤ ϱ) :
    IsEventualGramLift G 1 (Finsupp.single m (ϱ : ℝ) + Finsupp.single 0 (c : ℝ))
      (shiftedPartition c x (evenForm (basisVector 0)) (evenForm (basisVector m))) := by
  obtain ⟨g, g₀, hEvalM⟩ := exists_shear_survives (p := p) (j := j) hm
  have hu := (hx.eventually_matches_growth_apply h hG g m).box h hG (eventually_matches_growth_partition_element h hG g 0 c)
  rw [hEvalM, g₀, show evenForm (basisVector 0 + basisVector m : PrimePowerCoordSpace p j) = _ from linear_form_add evenEmbedding _ _] at hu
  refine hu.congr h hG ?_
  have hb : ∀ i, (Finsupp.single 0 (c : ℝ) + Finsupp.single m (c : ℝ) : ℕ →₀ ℝ) i =
      if i ∈ ({0, m} : Finset ℕ) then (c : ℝ) else 0 := fun i => by
    by_cases h₀ : i = 0 <;> by_cases h₁ : i = m <;> simp_all [Finsupp.single_apply, eq_comm]
  have hRhoNeZero : ϱ ≠ 0 := (lt_of_lt_of_le (pos_iff_ne_zero.2 hc) le).ne'
  have key := signed_coordinate_sum_eq_of_span_eq h hG g 1 _ _ (span_survives_pair_eq_of_shear g g₀ hEvalM) c _ _ hb hb
  rw [signed_coordinate_sum_two_nonneg_singles g (Ne.symm hm) hc hc, signed_coordinate_sum_two_nonneg_singles 1 (Ne.symm hm) hc hc, g₀, hEvalM, DenseLattice.identity_generator_eq_standard_coordinate,
    DenseLattice.identity_generator_eq_standard_coordinate] at key
  rw [signed_coordinate_sum_two_nonneg_singles g hm hRhoNeZero hc, signed_coordinate_sum_two_nonneg_singles 1 hm hRhoNeZero hc, g₀, hEvalM, DenseLattice.identity_generator_eq_standard_coordinate, DenseLattice.identity_generator_eq_standard_coordinate]
  exact add_eq_of_smul_le le ((box_comm _ _).trans (key.trans (box_comm _ _)))
theorem graph_subgroup_shifted_partition_eq (le : c ≤ ϱ) : O.inducedMap (shiftedPartition c x (evenForm (basisVector 0)) (evenForm (basisVector m))) =
    ((ϱ • O.G' (basisVector m) ⊞₂ c • O.G' (basisVector 0)) ⊞₂ (O.Z.F β (Finsupp.single m 1) ⊞₂
      O.Z.F (fun _ => c) (Finsupp.single 0 1 + Finsupp.single m 1))) ⊞₂
        O.inducedMap (c • shiftedComplementSum D η l j (evenForm (basisVector 0 + basisVector m))) := by
  obtain ⟨g, g₀, hEvalM⟩ := exists_shear_survives (p := p) (j := j) hm
  have b₀ : reduceCoeffs (basisImage g 0) = Finsupp.single 0 1 + Finsupp.single m 1 := by
    rw [g₀, reduce_coeffs_add, reduce_coeffs_basis, reduce_coeffs_basis]
  rw [← g₀, show shiftedPartition c x (evenForm (basisVector 0)) (evenForm (basisVector m)) = x (evenForm (basisVector m)) ⊞₂ c • partitionValue W (evenForm (basisImage g 0)) by
    rw [shiftedPartition, g₀, show evenForm (basisVector 0 + basisVector m : PrimePowerCoordSpace p j) = _ from linear_form_add evenEmbedding _ _]]
  have hp := (show NondegenerateSeq fun l => evenForm (basisImage g l) from fun _ _ _ i => nondegenerate_even_linear_form_family g i).pair2
    (a := 0) (b := m) hm.symm
  simp only [hEvalM] at hp
  have hSurvivesZeroNondeg : Uniform2 (evenForm (basisImage g 0)) := nondegenerate_fst_of_pair hp
  have n₀ := DenseLattice.reduce_coeffs_survives_ne_zero g 0
  have fix := (stabilizer_fixed_closed_subcone (X := W.M.F) (evenForm (basisImage g 0))).1
  have hXAtM := hx.eventually_matches_growth_apply h hG g m
  have i₁ := GrowthLiftData.eventually_matches_growth_up h hG g m
  rw [hEvalM] at hXAtM i₁
  have hSingleZeroScaled : IsEventualGramLift G g (Finsupp.single 0 (c : ℝ)) (c • prependDigit G (evenForm (basisImage g 0))) :=
    (((O.lift_prepend_digit h hG).eventually_matches_growth_apply h hG g 0).smul h hG c).congr h hG (congrArg _ (by simp))
  have A := (indep_product_formulas (indep_of_nondegenerate_pair hp) (((hG.equivariant_polar_family_prepend_digit h).outputNode _ hSurvivesZeroNondeg).smul c)
    (((hG.equivariant_polar_family_tail_complement h).outputNode _ hSurvivesZeroNondeg).smul c)
    (by rw [← smul_box, hG.prepend_digit_box_tail_eq_partition_element h hSurvivesZeroNondeg]; exact (polar_partitionElement hSurvivesZeroNondeg.1).smul c)
    (fix.smul c _ ((hG.equivariant_polar_family_prepend_digit h).eqv.perm_apply_eq_of_fixes_torsion hSurvivesZeroNondeg)) (fix.smul c _ ((hG.equivariant_polar_family_tail_complement h).eqv.perm_apply_eq_of_fixes_torsion hSurvivesZeroNondeg))
    (hx.symmetric2.eqv.perm_apply_eq_of_fixes_torsion (nondegenerate_snd_of_pair hp)) (stabilizer_fixed_closed_subcone (X := W.M.F) _).1.zero).2.2
  rw [box_zero, box_zero, ← smul_box, hG.prepend_digit_box_tail_eq_partition_element h hSurvivesZeroNondeg, box_comm (c • prependDigit G (evenForm (basisImage g 0))),
    box_comm (c • partitionValue W (evenForm (basisImage g 0)))] at A
  have hV := transformed_growth_sum_eq_of_span_eq h hG g 1 {0, m} {0, m} (span_survives_pair_eq_of_shear g g₀ hEvalM)
  simp only [basisLiftSum, EvalBounds.finsetBoxSum_pair (Ne.symm hm), hEvalM, DenseLattice.identity_generator_eq_standard_coordinate] at hV
  have hIntertwiningEq := (O.map_box2 h hG hXAtM.mem_hom_iff_intertwines hSingleZeroScaled.mem_hom_iff_intertwines).trans (by
    rw [hx.map_apply_even_linear_form h hG (reduceCoeffs_basis_ne_zero m), reduce_coeffs_basis,
      ((O.lift_prepend_digit h hG).smul h hG c).map_apply_even_linear_form h hG n₀, mul_one,
      show c • (1 : ℝ → ℝ≥0) = fun _ => c from funext fun _ => by simp, b₀])
  have cone := O.Z.isFibreClosedCone_cancelled.cone
  refine (congrArg O.inducedMap A.symm).trans ((O.T.transfer_dist_box_of_additivity ?_).2.trans ?_)
  · filter_upwards [hXAtM.box h hG (eventually_matches_growth_partition_element h hG g 0 c), hXAtM.box h hG hSingleZeroScaled, DenseLattice.eventually_gram_tail_complement_sum_eq_zero h hG g 0]
      with n e₁ e₂ e₃
    rw [A, e₁.2, ← e₂.2, inner_smul_right2, e₃, mul_zero, add_zero]
  show O.inducedMap _ ⊞₂ O.inducedMap _ = _
  exact congrArg (· ⊞₂ _) (hIntertwiningEq.trans ((splitPowerCoordinates O.Z hx.weight3 (isAdmissibleWeight.const c) (isAdmissibleForm_lapply m)
    (isAdmissibleForm_lapply 0) (d := Finsupp.single m 1) (d' := Finsupp.single 0 1 + Finsupp.single m 1)
    (by simp) (by simp [hm]) (by simp [hm]) (cone.smul ϱ _ (O.is_cancelled_all_growth_of_reduction_ne_zero h hG (reduceCoeffs_basis_ne_zero m)))
    (cone.smul c _ (O.is_cancelled_all_growth_of_reduction_ne_zero h hG n₀))).trans (congrArg (· ⊞₂ _)
    (add_eq_of_smul_le (w := O.G' (basisVector m)) (a := O.G' (basisImage g 0)) (b := O.G' (basisVector 0))
      le ((smul_box c _ _).symm.trans ((congrArg (c • ·)
      ((O.map_box2 h hG i₁.mem_hom_iff_intertwines (GrowthLiftData.eventually_matches_growth_up h hG g 0).mem_hom_iff_intertwines).symm.trans ((congrArg O.inducedMap
        ((box_comm _ _).trans (hV.trans (box_comm _ _)))).trans
        (O.map_box2 h hG (GrowthLiftData.eventually_matches_growth_up h hG 1 m).mem_hom_iff_intertwines (GrowthLiftData.eventually_matches_growth_up h hG 1 0).mem_hom_iff_intertwines)))).trans
      (smul_box c _ _)))))))
omit hx hm in
theorem norm_G_basis_vector_sq (m : ℕ) : norm2 (O.G' (basisVector m)) ^ 2 = j * logWindowWidth η := by
  rw [← inner_self]
  exact O.gram_growth_survives_self h hG 1 m
theorem model_integral_pos (le : c ≤ ϱ) :
    c * c * (j * logWindowWidth η) + ∫ μ, (((fun _ => c) ⊓ β) μ * ((fun _ => c) ⊓ β) μ : ℝ) ∂O.Z.m ≤
      pairing2 (O.inducedMap (shiftedPartition c x (evenForm (basisVector 0)) (evenForm (basisVector m))))
        (c • O.G' (basisVector 0) ⊞₂ O.Z.F ((fun _ => c) ⊓ β) (Finsupp.single 0 1)) := by
  have hδ := (isAdmissibleWeight.const (p := p) c).min hx.weight3.1
  have hBasisPair := (nondegenerate_seq_even_linear_form_basis (p := p) (j := j)).pair2 hm.symm
  have hBasisSumPairNondeg : Uniform2 (PrimeCoordinates.pair2 (evenForm (basisVector 0 : PrimePowerCoordSpace p j)) (evenForm (basisVector 0 + basisVector m : PrimePowerCoordSpace p j))) := by
    rw [show evenForm (basisVector 0 + basisVector m : PrimePowerCoordSpace p j) = _ from linear_form_add evenEmbedding _ _]
    exact nondegenerate_pair_add_left hBasisPair
  have hOrbitProperty := (O.lift_up h hG).symmetric2
  have hScaledSumFixed := (stabilizer_fixed_closed_subcone (X := W.M.F) _).1.smul c _ ((hG.equivariant_polar_family_tail_complement h).eqv.perm_apply_eq_of_fixes_torsion (nondegenerate_snd_of_pair hBasisSumPairNondeg))
  have k₀ := O.is_cancelled_all_growth_of_reduction_ne_zero h hG (reduceCoeffs_basis_ne_zero 0)
  have cone := O.Z.isFibreClosedCone_cancelled.cone
  have hInnerBoxScaledBasis := inner_box_left_of_compatible (O.G' (basisVector 0)) (ϱ • O.G' (basisVector m)) (c • O.G' (basisVector 0))
  rw [inner_smul_right2, inner_smul_right2, inner_self, norm_G_basis_vector_sq h hG] at hInnerBoxScaledBasis
  have hInnerBoxSingle := inner_box_left_of_compatible (O.G' (basisVector 0)) (O.Z.F β (Finsupp.single m 1))
    (O.Z.F (fun _ => c) (Finsupp.single 0 1 + Finsupp.single m 1))
  rw [(k₀.weight3 hx.weight3).1 _ (by simp), (k₀.weight3 (isAdmissibleWeight.const c)).1 _ fun e => by
    simpa [hm.symm] using DFunLike.congr_fun e 0] at hInnerBoxSingle
  have hRhoGramNonneg := mul_nonneg ϱ.coe_nonneg ((gram_eq_zero_of_indep (indep_of_nondegenerate_pair hBasisPair) (hOrbitProperty.outputNode _ (nondegenerate_fst_of_pair hBasisPair))
    (hOrbitProperty.eqv.perm_apply_eq_of_fixes_torsion (nondegenerate_fst_of_pair hBasisPair)) (hOrbitProperty.eqv.perm_apply_eq_of_fixes_torsion (nondegenerate_snd_of_pair hBasisPair))).ge.trans (O.gram_le_gram_map_map _ _))
  have hBasisSumGramZero := (gram_eq_zero_of_indep (indep_of_nondegenerate_pair hBasisSumPairNondeg) (hOrbitProperty.outputNode _ (nondegenerate_fst_of_pair hBasisSumPairNondeg)) (hOrbitProperty.eqv.perm_apply_eq_of_fixes_torsion (nondegenerate_fst_of_pair hBasisSumPairNondeg))
    hScaledSumFixed).ge.trans (O.gram_le_gram_map_map _ _)
  have hScaledBoxMem := ((cone.box _ (cone.smul ϱ _ (O.is_cancelled_all_growth_of_reduction_ne_zero h hG (reduceCoeffs_basis_ne_zero m))) _
    (cone.smul c _ k₀)).weight3 hδ).1 (Finsupp.single 0 1) (by simp)
  rw [inner_comm] at hScaledBoxMem
  have hCoordFormEstimate := integral_sq_le_gram_F_add O.Z hx.weight3 (isAdmissibleWeight.const c) (isAdmissibleForm_lapply 0) (isAdmissibleForm_lapply m) hδ
    inf_le_right inf_le_left (d := Finsupp.single 0 1) (d' := Finsupp.single m 1) (by simp)
    (by simp [hm.symm]) (by simp [hm]) (by simp)
  have hFixedEstimate := O.scaled_adjoint_product_nonneg h hG hδ (hScaledSumFixed.mono (Z' := restrictTo (initialCoordSet _ evenEmbedding _)) fun _ _ e =>
    linear_form_dependsOn_initial evenEmbedding (Finset.subset_range_sup_succ _) fun n hn => congrFun e ⟨n, hn⟩)
    (by simp : (Finsupp.single 0 1 : CoordSpace p) ≠ 0)
  rw [graph_subgroup_shifted_partition_eq h hG hx hm le]
  refine le_trans ?_ (inner_box_left_of_compatible _ _ _)
  rw [inner_smul_right2, inner_comm _ (O.G' _), inner_comm _ (O.Z.F _ _), mul_assoc]
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ c.2) ?_ <;>
    refine le_trans ?_ ((add_le_add (inner_box_left_of_compatible _ _ _) le_rfl).trans (inner_box_left_of_compatible _ _ _)) <;> linarith
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.EvalBounds
