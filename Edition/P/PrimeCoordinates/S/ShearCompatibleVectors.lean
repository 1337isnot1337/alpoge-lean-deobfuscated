/- Reading edition
Characterizes shear-compatible vectors via odd-coordinate avoidance, partition
orthogonality and shear invariance, then shows this class is closed under group action,
boxes, scaling, Frobenius lifts and fibre interpolation.
-/

module

public import P.PrimeCoordinates.C.ColumnBoxSumsOfLevelFunctions
import P.PrimeCoordinates.P.ProjectiveFibreInterpolationOverPrimeField

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.ShearSymmetry
open MetricCone CompleteCATZeroSpace
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {j : ℕ} {g g' : LinearGroup p j} {d : ℕ} {β β' : ℕ →₀ ℝ} {u u' : W.M.F}

theorem isShearCompatible_iff : IsShearCompatible d g β u ↔ AvoidsOddCoordinates p j u ∧
    MetricCone.Orthogonal2 (partitionValue W (restrictTo (initialCoordSet (p ^ (j + 1)) evenEmbedding d))) (indexElement W (initialCoordSet (p ^ (j + 1)) evenEmbedding d)) u ∧
    ∀ σ, IsPairShear (p ^ (j + 1)) (Finset.range d) σ → σ • (u ⊞₂ signedCoordinateSum W oddEmbedding g β) = u ⊞₂ signedCoordinateSum W oddEmbedding g β := by
  simp only [IsShearCompatible, isEvenOddShear_iff_isPairShear]
  exact and_congr_right fun _ => and_congr_left' ((partition_index_opposite _).compatible_iff_inner_add_eq_zero u)

theorem exists_common_support_avoiding_odd {τ : Type} {s : Finset τ} {z : τ → W.M.F} (h : ∀ i ∈ s, AvoidsOddCoordinates p j (z i)) :
    ∃ I, (∀ i ∈ s, SupportedOn I (z i)) ∧ ∀ l, digitIndex (p ^ (j + 1)) (oddEmbedding l) ∉ I := by
  choose! I on off using h
  exact ⟨s.biUnion I, fun i hi => (on i hi).mono (Finset.subset_biUnion_of_mem I hi),
    fun l hl => let ⟨i, hi, mem⟩ := Finset.mem_biUnion.1 hl; off i hi l mem⟩

omit [Fact p.Prime] in
theorem eventually_supported_range (g : LinearGroup p j) (β : ℕ →₀ ℝ) :
    ∀ᶠ d in atTop, finitaryLinearGroup.Support2 g d ∧ β.support ⊆ Finset.range d :=
  (finitaryLinearGroup.eventually_supportedOn g).and ((eventually_gt_atTop (β.support.sup id)).mono fun _ h _ hl =>
    Finset.mem_range.2 ((Finset.le_sup (f := id) hl).trans_lt h))

theorem isShearCompatible_rho_smul (hg : finitaryLinearGroup.Support2 g d) (hβ : β.support ⊆ Finset.range d) (hg' : finitaryLinearGroup.Support2 g' d) (hu : IsShearCompatible d g β u) :
    IsShearCompatible d (g' * g) β (rho2 _ evenEmbedding g' • u) := by
  obtain ⟨⟨I, on, off⟩, par, fix⟩ := isShearCompatible_iff.1 hu
  have reindex2 := rho_renaming_of_supportedOn evenEmbedding (twice_last_radius_le_twice_total p j) hg'
  refine isShearCompatible_iff.2 ⟨⟨I ∪ initialCoordSet _ evenEmbedding d, (on.mono Finset.subset_union_left).renaming
    (reindex2.mono Finset.subset_union_right), fun l hl => (Finset.mem_union.1 hl).elim (off l) (odd_digit_not_mem_even_initial d l)⟩, ?_,
    fun σ hσ => ?_⟩
  · rwa [MetricCone.Orthogonal2, ← inner_smul_smul2 (rho2 _ evenEmbedding g'), ← inner_smul_smul2 (rho2 _ evenEmbedding g') u, (smul_partition_index_of_renaming reindex2).1, (smul_partition_index_of_renaming reindex2).2] at par
  · have both : rho2 _ evenEmbedding g' • u ⊞₂ signedCoordinateSum W oddEmbedding (g' * g) β =
        (rho2 _ evenEmbedding g' * rho2 _ oddEmbedding g') • (u ⊞₂ signedCoordinateSum W oddEmbedding g β) := by
      have supp : SupportedOn (initialCoordSet (p ^ (j + 1)) oddEmbedding d) (signedCoordinateSum W oddEmbedding (g' * g) β) := rho_smul_signedCoordinateSum (W := W) g' ▸
        (supportedOn_signedCoordinateSum hg hβ).renaming (rho_renaming_of_supportedOn oddEmbedding (twice_last_radius_le_twice_total p j) hg')
      rw [smul_box2, mul_smul, mul_smul, rho_smul_eq_of_supported_avoiding on off, rho_smul_signedCoordinateSum, supp _ _ reindex2 (disjoint_even_odd_initialCoordSet d d).symm]
    rw [both, ← mul_smul, hσ.mul_eq_smul_one_of_reverse (twice_last_radius_le_twice_total p j) hg', mul_smul, fix σ hσ]

variable [W.IsDense]
theorem mem_odd_polar_of_avoidsOdd (h : AvoidsOddCoordinates p j u) (g : LinearGroup p j) : u ∈ IsFiberStable W oddEmbedding g :=
  let ⟨_, on, off⟩ := h
  mem_polar_of_supported_avoiding on off g
theorem orthogonal_partition_of_disjoint {I J : Finset CoordSlot} (h : SupportedOn I u) (hd : Disjoint J I) :
    MetricCone.Orthogonal2 (partitionValue W (restrictTo J)) (indexElement W J) u :=
  ((partition_index_opposite J).compatible_iff_inner_add_eq_zero u).1 fun t => cellSplit_of_disjointGenerated (h.agreeOff hd t)
theorem isShearCompatible_of_invariant (h : SupportedOn (initialCoordSet (p ^ (j + 1)) evenEmbedding d) u)
    (fix : ∀ σ, IsPairShear (p ^ (j + 1)) (Finset.range d) σ → σ • (u ⊞₂ signedCoordinateSum W oddEmbedding g β) = u ⊞₂ signedCoordinateSum W oddEmbedding g β) :
    IsShearCompatible d g β u :=
  isShearCompatible_iff.2 ⟨⟨_, h, odd_digit_not_mem_even_initial d⟩, ((partition_index_opposite _).compatible_iff_inner_add_eq_zero u).1 h.eval_pairing_cancels, fix⟩

theorem gram_columnBox_le_of_shearCompatible {x : LevelFunction W (j + 1)} {m : ℝ} (hx : MassNormalizedLevel x m) (hg : finitaryLinearGroup.Support2 g d) (hβ : β.support ⊆ Finset.range d)
    (hu : IsShearCompatible d g β u) : pairing2 (V evenEmbedding x 1 (Finset.range d)) u ≤ (β.sum fun _ b => b) * m := by
  obtain ⟨⟨I, on, off⟩, par, fix⟩ := isShearCompatible_iff.1 hu
  obtain ⟨σ, hσ⟩ := exists_pairShear (twice_last_radius_le_twice_total p j) (Finset.range d)
  have level := represents_signedCoordinateSum (W := W) oddEmbedding g β
  have admissibleMultiplicityFamilies := mem_polar_of_supported_avoiding on off g
  have hDependsSingleton : SupportedOn (initialCoordSet _ evenEmbedding d) (V evenEmbedding x 1 (Finset.range d)) := columnBox_one_eq hx hg ▸ supportedOn_columnBox hx.symmetric2.eqv hg
  have hRangeEqv : SupportedOn (initialCoordSet _ oddEmbedding d) (V oddEmbedding x g (Finset.range d)) := supportedOn_columnBox hx.symmetric2.eqv hg
  have hBetaStep := supportedOn_signedCoordinateSum (W := W) (ι := oddEmbedding) hg hβ
  have h₁ : pairing2 (V evenEmbedding x 1 (Finset.range d)) u = pairing2 (σ • V evenEmbedding x 1 (Finset.range d)) (u ⊞₂ signedCoordinateSum W oddEmbedding g β) := by
    rw [← fix σ hσ, inner_smul_smul2, level.inner_box_left_of_compatible admissibleMultiplicityFamilies (mem_polar_of_supported_avoiding hDependsSingleton (odd_digit_not_mem_even_initial d) g),
      gram_eq_zero_of_disjoint_support (disjoint_even_odd_initialCoordSet d d) (columnBox_inFixedPolar hx.symmetric2) hDependsSingleton hBetaStep, add_zero]
  have h₂ := inner_box_left_of_compatible (u ⊞₂ signedCoordinateSum W oddEmbedding g β) (σ • V evenEmbedding x 1 (Finset.range d)) (partitionValue W (restrictTo (initialCoordSet (p ^ (j + 1)) evenEmbedding d)))
  rw [shear_smul_columnBox_box hx hσ, columnBox_one_eq (ι := oddEmbedding) hx hg, MetricCone.Orthogonal2.inner_box_left_of_compatible (partition_index_opposite _) (orthogonal_partition_of_disjoint hRangeEqv (disjoint_even_odd_initialCoordSet d d))
    (par.box (partition_index_opposite _) (orthogonal_partition_of_disjoint hBetaStep (disjoint_even_odd_initialCoordSet d d)))] at h₂
  have h₃ : pairing2 (V oddEmbedding x g (Finset.range d)) (u ⊞₂ signedCoordinateSum W oddEmbedding g β) = (β.sum fun _ b => b) * m := by
    rw [level.inner_box_left_of_compatible admissibleMultiplicityFamilies (columnBox_mem_polar hx.symmetric2.eqv), gram_eq_zero_of_disjoint_support (disjoint_initialCoordSet_of_avoids off d).symm (columnBox_inFixedPolar hx.symmetric2) hRangeEqv on, zero_add,
      gram_columnBox_signedSum hx hβ]
  rw [h₁, ← h₃, inner_comm, inner_comm (V oddEmbedding x g _)]
  linarith

theorem box_preserves_gram_equality (hu : IsShearCompatible d g β u) (hu' : IsShearCompatible d g β' u') : IsShearCompatible d g (β + β') (u ⊞₂ u') := by
  obtain ⟨off, par, fix⟩ := isShearCompatible_iff.1 hu
  obtain ⟨hSupport2, par', fix'⟩ := isShearCompatible_iff.1 hu'
  refine isShearCompatible_iff.2 ⟨?_, par.box (partition_index_opposite _) par', fun σ hσ => ?_⟩
  · obtain ⟨I, on, hI⟩ := off
    obtain ⟨I', hGenerated, hI'⟩ := hSupport2
    exact ⟨I ∪ I', (supported_on_closed_subcone _).1.box _ (on.mono Finset.subset_union_left) _ (hGenerated.mono Finset.subset_union_right),
      fun l hl => (Finset.mem_union.1 hl).elim (hI l) (hI' l)⟩
  · rw [signedCoordinateSum_add, ← (represents_signedCoordinateSum oddEmbedding g β).box_translation_interchange fixedPolar_isCone (represents_signedCoordinateSum oddEmbedding g β') (mem_odd_polar_of_avoidsOdd off g)
      (mem_odd_polar_of_avoidsOdd hSupport2 g), smul_box2, fix σ hσ, fix' σ hσ]

theorem isShearCompatible_smul (hu : IsShearCompatible d g β u) (c : ℝ≥0) : IsShearCompatible d g ((c : ℝ) • β) (c • u) := by
  obtain ⟨⟨I, on, off⟩, par, fix⟩ := isShearCompatible_iff.1 hu
  refine isShearCompatible_iff.2 ⟨⟨I, (supported_on_closed_subcone I).1.smul c u on, off⟩, par.smul c, fun σ hσ => ?_⟩
  rw [signedCoordinateSum_smul, ← smul_box, smul_comm, fix σ hσ]

theorem isShearCompatible_frobeniusLift {z : ℕ → W.M.F} {N : ℕ} (off : ∀ i, AvoidsOddCoordinates p j (z i)) (hz : ∀ i ≤ N, IsShearCompatible d g β (z i)) :
    IsShearCompatible d g β (transferMap z N) := by
  have mem := fun (z : ℕ → W.M.F) {𝒦} (h : TangentRealization 𝒦 ∧ IsClosed 𝒦) => (uniform_barycenter_properties z N).2.2.2 𝒦 (h.1.closed_convex_nonempty h.2)
  obtain ⟨I, on, hI⟩ := exists_common_support_avoiding_odd (s := Finset.Iic N) fun i _ => off i
  refine isShearCompatible_iff.2 ⟨⟨I, mem z (supported_on_closed_subcone I) fun i hi => on i (Finset.mem_Iic.2 hi), hI⟩,
    (uniform_barycenter_properties z N).2.2.2 _ (isClosedCone_compatible (partition_index_opposite _)) fun i hi => (isShearCompatible_iff.1 (hz i hi)).2.1, fun σ hσ => ?_⟩
  rw [(represents_signedCoordinateSum oddEmbedding g β).barycenter_box_right fun i => mem_odd_polar_of_avoidsOdd (off i) g]
  exact mem _ (fixed_set_closed_subcone {σ}) (fun i hi _ e => e ▸ (isShearCompatible_iff.1 (hz i hi)).2.2 σ hσ) σ rfl

theorem represents_signedCoordinateSum_finset_sum {τ : Type} (ι : ℕ ↪ ℕ) (g : LinearGroup p j) (C : Finset τ) (β : τ → ℕ →₀ ℝ) :
    RepresentsWithOpposite (IsFiberStable W ι g) (signedCoordinateSum W ι g (∑ v ∈ C, β v))
      fun z => ∑ v ∈ C, (β v).sum fun l b => b * pairing2 z ((coordinateExpansion ι g l).top W) :=
  (represents_signedCoordinateSum ι g _).congr fun _ _ =>
    (Finsupp.sum_finsetSum_index (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _).symm

theorem isShearCompatible_fibreInterp {C : Finset (OnePoint (ZMod p))} {β : OnePoint (ZMod p) → ℕ →₀ ℝ} {z : OnePoint (ZMod p) → W.M.F}
    (hz : ∀ v ∈ C, IsShearCompatible d g (β v) (z v)) (s) : IsShearCompatible d g (∑ v ∈ C, β v) (fibreInterp p C z s) := by
  obtain ⟨I, on, hI⟩ := exists_common_support_avoiding_odd fun v hWitness => (hz v hWitness).1
  refine isShearCompatible_iff.2 ⟨⟨I, fun a I' ha hd => ?_, hI⟩,
    (fibre_interp_add_const_smul (partition_index_opposite _) fun v hWitness => (isShearCompatible_iff.1 (hz v hWitness)).2.1).1, fun σ hσ => ?_⟩
  · rw [smul_projective_op]
    exact projective_op_congr fun v hWitness => on v hWitness a I' ha hd
  · rw [← projective_op_box_smul2 fixedPolar_isCone (fun v hWitness => mem_polar_of_supported_avoiding (on v hWitness) hI g) (fun v => represents_signedCoordinateSum oddEmbedding g (β v))
      (represents_signedCoordinateSum_finset_sum oddEmbedding g C β), smul_projective_op]
    exact projective_op_congr fun v hWitness => (isShearCompatible_iff.1 (hz v hWitness)).2.2 σ hσ

theorem isShearCompatible_zero_of_avoidsLevel (h : AvoidsLevelCoordinates p j u) : IsShearCompatible d g 0 u := by
  obtain ⟨I, on, off⟩ := h
  refine isShearCompatible_iff.2 ⟨⟨I, on, fun l => off _⟩, orthogonal_partition_of_disjoint on (disjoint_initialCoordSet_of_avoids (fun l => off _) d).symm, fun σ hσ => ?_⟩
  rw [signedCoordinateSum_zero, box_zero]
  refine on σ _ hσ.1 (Finset.disjoint_right.2 fun n hn => ?_)
  obtain ⟨l, -, rfl | rfl⟩ := mem_both_iff.1 hn <;> exact off _

theorem shearCompatible_single_gram (hg : finitaryLinearGroup.Support2 g d) {i : ℕ} (hi : i < d) {x : LevelFunction W (j + 1)} (hx : Eqv x) {ϱ : ℝ≥0}
    (hle : Le x fun E => ϱ • partitionValue W E) : IsShearCompatible d g (Finsupp.single i ϱ) (x (left_supplement_of_base evenEmbedding g i)) := by
  have hStepAt := linear_form_dependsOn_initial evenEmbedding (hg.2 i hi)
  have exists_uniform_multiplier_of_lifts : Uniform2 (pair2 (left_supplement_of_base evenEmbedding g i) (left_supplement_of_base oddEmbedding g i)) := nondegenerate_pair_iff.2 ⟨nondegenerate_coord_form evenEmbedding g i, nondegenerate_coord_form oddEmbedding g i,
    indep_of_disjoint_supports hStepAt (linear_form_dependsOn_initial oddEmbedding (hg.2 i hi)) (disjoint_even_odd_initialCoordSet d d)⟩
  refine isShearCompatible_of_invariant ((hx.perm_apply_eq_of_fixes_torsion (nondegenerate_coord_form evenEmbedding g i)).supported_on_of_depends_on hStepAt) fun σ hσ => ?_
  rw [signedCoordinateSum_single_nonneg, smul_box2, hx _ _ (nondegenerate_coord_form evenEmbedding g i), smul_comm, smul_partitionElement _ (nondegenerate_coord_form oddEmbedding g i).1,
    hσ.pairShear_rename_even_form (hg.2 i hi), hσ.pairShear_rename_odd_form (hg.2 i hi)]
  exact hle _ _ exists_uniform_multiplier_of_lifts

theorem isShearCompatible_signedCoordinateSum (hg : finitaryLinearGroup.Support2 g d) (hβ : β.support ⊆ Finset.range d) : IsShearCompatible d g β (signedCoordinateSum W evenEmbedding g β) := by
  have add : ∀ a b, IsShearCompatible d g a (signedCoordinateSum W evenEmbedding g a) → IsShearCompatible d g b (signedCoordinateSum W evenEmbedding g b) →
      IsShearCompatible d g (a + b) (signedCoordinateSum W evenEmbedding g (a + b)) := fun a b ha hb => signedCoordinateSum_add (W := W) ▸ box_preserves_gram_equality ha hb
  have zero : IsShearCompatible d g 0 (signedCoordinateSum W evenEmbedding g 0) :=
    isShearCompatible_zero_of_avoidsLevel ⟨∅, fun a _ _ _ => by rw [signedCoordinateSum_zero, action_zero], fun _ => Finset.notMem_empty _⟩
  have pos : ∀ l < d, ∀ c : ℝ≥0, IsShearCompatible d g (Finsupp.single l c) (signedCoordinateSum W evenEmbedding g (Finsupp.single l c)) := fun l hl c => by
    rw [signedCoordinateSum_single_nonneg]
    exact shearCompatible_single_gram hg hl (x := fun E => c • partitionValue W E) (fun a E hE => by rw [smul_comm, smul_partitionElement a hE.1]) (partition_element_le_self.smul c)
  have neg : IsShearCompatible d g (∑ l ∈ Finset.range d, Finsupp.single l (-1))
      (signedCoordinateSum W evenEmbedding g (∑ l ∈ Finset.range d, Finsupp.single l (-1))) := by
    rw [(signedCoordinateSum_range_of_supported hg).2]
    refine isShearCompatible_of_invariant (by simpa [SignedDigitExpansion.On2, SignedDigitExpansion.neg2, SignedDigitExpansion.copySupport] using (SignedDigitExpansion.copySupport _).on_top.2) fun σ hσ => ?_
    rw [(signedCoordinateSum_range_of_supported hg).2, ← indexElement_disjoint_union (disjoint_even_odd_initialCoordSet d d)]
    exact (smul_partition_index_of_renaming hσ.1).2
  obtain ⟨c, hc⟩ : ∃ c : ℝ≥0, ∀ l, 0 ≤ β l + c := by
    obtain ⟨c, hc⟩ := β.finite_range.bddBelow
    exact ⟨(-c).toNNReal, fun l => by linarith [hc ⟨l, rfl⟩, Real.le_coe_toNNReal (-c)]⟩
  have split : β = ∑ l ∈ Finset.range d, Finsupp.single l (β l + c) +
      (c : ℝ) • ∑ l ∈ Finset.range d, Finsupp.single l (-1) := by
    ext l
    simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.finsetSum_apply, Finsupp.single_apply,
      Finset.sum_ite_eq']
    split_ifs with hl
    · simp
    · simpa using Finsupp.notMem_support_iff.1 fun h => hl (hβ h)
  rw [split]
  exact add _ _ (Finset.sum_induction _ (fun a => IsShearCompatible d g a (signedCoordinateSum W evenEmbedding g a)) add zero
    fun l hl => pos l (Finset.mem_range.1 hl) ⟨_, hc l⟩) (signedCoordinateSum_smul (W := W) c ▸ isShearCompatible_smul neg c)

end AuxiliaryTheory.PrimeCoordinates.ShearSymmetry
