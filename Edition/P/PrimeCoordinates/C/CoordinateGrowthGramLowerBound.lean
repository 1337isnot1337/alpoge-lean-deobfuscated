/- Reading edition
Under WindowParams, Good, O.Lift ϱ β x, m ≠ 0 and c ≤ ϱ, decompose O.inducedMap on
shiftedPair and bound its Gram pairing below by c² j windowLogWidth η + ∫ (c ⊓ β)² ∂O.Z.m.
-/

module

public import P.PrimeCoordinates.I.IndependentDigitApproximationLimits
public import P.PrimeCoordinates.G.GrowthLiftFibreInterpolation

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.WeightedDigitApproximation
open MetricCone CompleteCATZeroSpace
variable {p : ℕ} [Fact p.Prime]

section TransportedFamily
theorem linearIndependent_of_form_separates {d d' : CoordSpace p} {φ : CoordDual p} (hd : d ≠ 0) (h : φ d = 0) (h' : φ d' ≠ 0) :
    LinearIndependent (ZMod p) ![d, d'] := LinearIndependent.pair_iff.2 fun s t e => by
  have ht : t = 0 := by simpa [h, h'] using congrArg φ e
  exact ⟨by simpa [ht, hd] using e, ht⟩
theorem coordinate_form_admissible (a : ℕ) : IsAdmissibleForm p (Finsupp.lapply a) :=
  ⟨fun e => by simpa using LinearMap.congr_fun e (Finsupp.single a 1),
    (eventually_ne_atTop a).mono fun n hn => by simp [e, hn.symm]⟩

variable {M : FiniteRankModel.{0} (PrimeFieldClosure p)} (B : TransportedFamily p M) {γ γ' δ : ℝ → ℝ≥0} (hγ : isAdmissibleWeight p γ) (hγ' : isAdmissibleWeight p γ')
  {d d' : CoordSpace p} {φ φ' : CoordDual p} (hφ : IsAdmissibleForm p φ) (hφ' : IsAdmissibleForm p φ')
include hγ hγ' hφ hφ'
theorem regroup_cancelled_and_F_box (h₁ : φ d ≠ 0) (h₂ : φ' d' ≠ 0) (h₃ : φ' d = 0) {k k' : M.F} (hk : B.isCancelledAll k)
    (hk' : B.isCancelledAll k') :
    (k ⊞₂ B.F γ d) ⊞₂ (k' ⊞₂ B.F γ' d') = (k ⊞₂ k') ⊞₂ (B.F γ d ⊞₂ B.F γ' d') := by
  have hd : d ≠ 0 := fun e => h₁ (by simp [e])
  have o₁ := B.opposite_of_admissible_form hγ hφ h₁
  have o₂ := B.opposite_of_admissible_form hγ' hφ' h₂
  have p₁ : ∀ k, B.isCancelledAll k → MetricCone.PairingSumZero (B.F γ d) (B.H γ φ) k := fun k hk =>
    (o₁.compatible_iff_inner_add_eq_zero k).1 ((hk.pairings_eq_zero_and_cancels hγ).2.2 d φ hφ h₁)
  have p₂ : ∀ k, B.isCancelledAll k → MetricCone.PairingSumZero (B.F γ' d') (B.H γ' φ') k := fun k hk =>
    (o₂.compatible_iff_inner_add_eq_zero k).1 ((hk.pairings_eq_zero_and_cancels hγ').2.2 d' φ' hφ' h₂)
  have p₃ : MetricCone.PairingSumZero (B.F γ' d') (B.H γ' φ') (B.F γ d) := by
    rw [MetricCone.PairingSumZero, B.gram_F_F_indep hγ hγ' (linearIndependent_of_form_separates hd h₃ h₂), B.gram_F_H_of_eq_zero hγ hγ' hφ' hd h₃, add_zero]
  rw [← MetricCone.PairingSumZero.box_assoc2 o₂ (MetricCone.PairingSumZero.box o₂ (p₂ k hk) p₃) (p₂ k' hk'), box_comm _ k',
    ← MetricCone.PairingSumZero.box_assoc2 o₁ (p₁ k' hk') (p₁ k hk), box_comm k' k,
    MetricCone.PairingSumZero.box_assoc2 o₂ (p₂ _ (B.isFibreClosedCone_cancelled.cone.box _ hk _ hk')) p₃]
theorem integral_sq_le_gram_coordinate_box (hδ : isAdmissibleWeight p δ) (le : δ ≤ γ) (le' : δ ≤ γ') (h₁ : φ d = 1) (h₂ : φ d' = 0) (h₃ : φ' d = 0)
    (h₄ : φ' d' = 1) : ∫ μ, (δ μ * δ μ : ℝ) ∂B.m ≤ pairing2 (B.F δ d) (B.F γ d' ⊞₂ B.F γ' (d + d')) := by
  have hd : d ≠ 0 := fun e => by simp [e] at h₁
  have hd' : d' ≠ 0 := fun e => by simp [e] at h₄
  have hs : d + d' ≠ 0 := fun e => by simpa [h₁, h₂] using congrArg φ e
  have li := linearIndependent_of_form_separates hd h₃ (h₄.trans_ne one_ne_zero)
  have hD := linearIndependent_of_form_separates (d' := d + d') hd h₃ (by simp [h₃, h₄])
  have hψ : IsAdmissibleForm p (φ' - φ) := ⟨fun e => by simpa [h₂, h₄] using LinearMap.congr_fun e d',
    (hφ.2.and hφ'.2).mono fun n hn => by simp [hn.1, hn.2]⟩
  obtain ⟨𝒦, flat, mem, -⟩ := B.exists_common_cancellation_set ![d', d + d'] ![φ' - φ, φ] (Fin.forall_fin_two.2 ⟨hψ, hφ⟩)
    (by simp [Fin.forall_fin_two, h₁, h₂, h₃, h₄])
  have hSub := hγ.sub2 hδ.1
  have hSubRight := hγ'.sub2 hδ.1
  have split : B.F γ d' ⊞₂ B.F γ' (d + d') =
      (B.F δ d ⊞₂ B.F δ d') ⊞₂ (B.F (γ - δ) d' ⊞₂ B.F (γ' - δ) (d + d')) := by
    rw [← B.F_add_box_eq hδ li, box_comm _ (B.F δ d')]
    conv_lhs => rw [← add_tsub_cancel_of_le le, ← add_tsub_cancel_of_le le', B.F_add_weight hδ hSub hd', B.F_add_weight hδ hSubRight hs]
    exact box_box_comm2 flat (mem _ 0 hδ).1 (mem _ 0 hSub).1 (mem _ 1 hδ).1 (mem _ 1 hSubRight).1
  have i₁ := inner_add_le_inner_box (B.F δ d) (B.F δ d ⊞₂ B.F δ d') (B.F (γ - δ) d' ⊞₂ B.F (γ' - δ) (d + d'))
  have i₂ := inner_add_le_inner_box (B.F δ d) (B.F δ d) (B.F δ d')
  have i₃ := inner_add_le_inner_box (B.F δ d) (B.F (γ - δ) d') (B.F (γ' - δ) (d + d'))
  rw [B.gram_F_F_same hδ hδ hd, B.gram_F_F_indep hδ hδ li] at i₂
  rw [B.gram_F_F_indep hδ hSub li, B.gram_F_F_indep hδ hSubRight hD] at i₃
  rw [split]
  linarith
end TransportedFamily

variable {W : ResidueClosureModel p} {j : ℕ}
theorem reduce_coeffs_basis (m : ℕ) : reduceCoeffs (basisVector m : LevelVector p j) = Finsupp.single m 1 := by
  rw [reduceCoeffs, Finsupp.mapRange_single, digit_zero_one]
theorem reduce_coeffs_add (a b : LevelVector p j) : reduceCoeffs (a + b) = reduceCoeffs a + reduceCoeffs b := Finsupp.mapRange_add digit_zero_add a b
theorem reduceCoeffs_basis_ne_zero (m : ℕ) : reduceCoeffs (basisVector m : LevelVector p j) ≠ 0 := by simp [reduce_coeffs_basis]
theorem nondegenerate_basis_form_sequence : NondegenerateSequence fun m => evenLinearForm (basisVector m : LevelVector p j) := fun _ _ _ i => nondegenerate_generator_family 1 i
theorem exists_basis_shear {m : ℕ} (hm : m ≠ 0) : ∃ g : LinearGroup p j, basisImage g 0 = basisVector 0 + basisVector m ∧ basisImage g m = basisVector m := by
  obtain ⟨g, hg⟩ := exists_basis_extension (p := p) (n := j) ![basisVector m, basisVector 0 + basisVector m] (by
    convert linearIndependent_of_form_separates (p := p) (d := Finsupp.single m (1 : ZMod p))
      (d' := Finsupp.single 0 (1 : ZMod p) + Finsupp.single m (1 : ZMod p)) (φ := Finsupp.lapply 0)
      (by simp) (by simp [hm.symm]) (by simp [hm.symm]) using 1
    funext i
    fin_cases i <;> simp [reduce_coeffs_add, reduce_coeffs_basis]) ⟨![m, 0], by
      intro a b
      fin_cases a <;> fin_cases b <;> simp [hm, hm.symm]⟩
  exact ⟨g, hg 1, hg 0⟩
theorem weighted_boxSum_two_nonneg (g : LinearGroup p j) {a b : ℕ} (hab : a ≠ b) {s t : ℝ≥0} (hs : s ≠ 0) (ht : t ≠ 0) :
    signedCoordinateSum W evenEmbedding g (Finsupp.single a (s : ℝ) + Finsupp.single b (t : ℝ)) =
      s • partitionValue W (evenLinearForm (basisImage g a)) ⊞₂ t • partitionValue W (evenLinearForm (basisImage g b)) := by
  have level : ∀ (n n' : W.M.F) (c : ℝ≥0), level2 n n' c = c • n := fun n n' c => by
    simp [level2, Real.toNNReal_of_nonpos (neg_nonpos.2 c.coe_nonneg)]
  have supp : (Finsupp.single a (s : ℝ) + Finsupp.single b (t : ℝ)).support = {a, b} := by
    ext i
    by_cases h : i = a <;> by_cases h' : i = b <;> simp_all [Finsupp.single_apply, eq_comm]
  rw [signedCoordinateSum, supp, finsetBoxSum_pair hab, (expansion_is_generator g a).top, (expansion_is_generator g b).top]
  simp [hab, hab.symm, level]

variable [W.IsDense] {D : WeightedSupportSystem W} {η l : ℝ} {G : LevelFunction W j} {O : GrowthActionCompatibility D η l G} (h : WindowParams p η l)
  (hG : Good D η l j G) {c ϱ : ℝ≥0} {β : ℝ → ℝ≥0} {x : LevelFunction W (j + 1)} (hx : O.Lift ϱ β x) {m : ℕ} (hm : m ≠ 0)
omit [W.IsDense] in
theorem equivariant_smul_partitionElement (c : ℝ≥0) : Eqv fun E : SampleDomain → ZMod (p ^ (j + 1)) => c • partitionValue W E := fun g E hE => by
  rw [smul_comm, smul_partitionElement g hE.1]
include h hG
theorem partition_matchesGrowth_single (g : LinearGroup p j) (i : ℕ) (c : ℝ≥0) : EventuallyMatchesGrowth G g (Finsupp.single i c) (c • partitionValue W (evenLinearForm (basisImage g i))) :=
  eventualEquality_single_weight h hG g i (equivariant_smul_partitionElement c) (partition_element_le_self.smul c) fun L hL => by
    rw [inner_smul_left2, (hG.up_properties h j.le_succ).2.2.2.2.1 L hL]
include hx hm
theorem eventuallyMatchesGrowth_shiftedPair (hc : c ≠ 0) (le : c ≤ ϱ) :
    EventuallyMatchesGrowth G 1 (Finsupp.single m (ϱ : ℝ) + Finsupp.single 0 (c : ℝ)) (shiftedPair c x (evenLinearForm (basisVector 0)) (evenLinearForm (basisVector m))) := by
  obtain ⟨g, g₀, g₁⟩ := exists_basis_shear (p := p) (j := j) hm
  have hRhoNe : ϱ ≠ 0 := (pos_iff_ne_zero.2 hc |>.trans_le le).ne'
  have := EventuallyMatchesGrowth.box h hG (hx.single_coordinate_condition h hG g m) (partition_matchesGrowth_single h hG g 0 c)
  rw [g₀, g₁, evenLinearForm, evenLinearForm, linear_form_add] at this
  refine EventuallyMatchesGrowth.congr h hG this ?_
  rw [weighted_boxSum_two_nonneg g hm hRhoNe hc, weighted_boxSum_two_nonneg 1 hm hRhoNe hc, g₀, g₁, evenLinearForm, evenLinearForm, linear_form_add, box_comm, box_comm (ϱ • _)]
  exact Le.mono_partition_scale (equivariant_smul_partitionElement c) (partition_element_le_self.smul c) le _ _ (nondegenerate_basis_form_sequence.pair2 hm.symm)

theorem map_shiftedPair_eq_box_decomposition (le : c ≤ ϱ) : O.inducedMap (shiftedPair c x (evenLinearForm (basisVector 0)) (evenLinearForm (basisVector m))) =
    ((ϱ • O.G' (basisVector m) ⊞₂ c • O.G' (basisVector 0)) ⊞₂ (O.Z.F β (Finsupp.single m 1) ⊞₂
      O.Z.F (fun _ => c) (Finsupp.single 0 1 + Finsupp.single m 1))) ⊞₂
        O.inducedMap (c • tailComplementSum D η l j (evenLinearForm (basisVector 0 + basisVector m))) := by
  obtain ⟨g, g₀, g₁⟩ := exists_basis_shear (p := p) (j := j) hm
  have pair := nondegenerate_basis_form_sequence (p := p) (j := j).pair2 hm.symm
  have hPairNondegenerate2 : Uniform2 (PrimeCoordinates.pair2 (evenLinearForm (basisVector m : LevelVector p j)) (evenLinearForm (basisVector 0 + basisVector m : LevelVector p j))) := by
    rw [evenLinearForm, evenLinearForm, linear_form_add]
    exact nondegenerate_pair_snd_add pair
  have hS := nondegenerate_snd_of_pair hPairNondegenerate2
  have hReduceEq : reduceCoeffs (basisVector 0 + basisVector m : LevelVector p j) = Finsupp.single 0 1 + Finsupp.single m 1 := by
    rw [reduce_coeffs_add, reduce_coeffs_basis, reduce_coeffs_basis]
  have hReduceNeZero : reduceCoeffs (basisVector 0 + basisVector m : LevelVector p j) ≠ 0 := fun e => by simpa [hReduceEq, hm.symm] using DFunLike.congr_fun e 0
  have hSmul := (O.lift_successor_one h hG).smul h hG c
  have hLiftSmul := fun c => (O.lift_up_zero h hG).smul h hG c
  simp only [mul_one] at hSmul hLiftSmul
  have split : shiftedPair c x (evenLinearForm (basisVector 0)) (evenLinearForm (basisVector m)) = (x (evenLinearForm (basisVector m)) ⊞₂ c • prependDigit G (evenLinearForm (basisVector 0 + basisVector m))) ⊞₂
      c • tailComplementSum D η l j (evenLinearForm (basisVector 0 + basisVector m)) := by
    rw [← (dist_box_and_assoc_of_indep (indep_of_nondegenerate_pair hPairNondegenerate2) (hx.symmetric2.inFixedPolar _ (nondegenerate_fst_of_pair hPairNondegenerate2)) (hx.symmetric2.eqv.invariant_of_uniform (nondegenerate_fst_of_pair hPairNondegenerate2))
      (hSmul.symmetric2.eqv.invariant_of_uniform hS) ((stabilizer_fixed_closed_subcone _).1.smul c _ ((hG.tail_complement_symmetric h).eqv.invariant_of_uniform hS))).2, ← smul_box, hG.prepend_box_tail_complement h hS,
      evenLinearForm, evenLinearForm, evenLinearForm, linear_form_add]
    rfl
  have u₁ := hx.single_coordinate_condition h hG g m
  have hPrependGrowth := hSmul.single_coordinate_condition h hG g 0
  have u₃ := partition_matchesGrowth_single h hG g 0 c
  have v₁ := (hLiftSmul ϱ).single_coordinate_condition h hG g m
  have v₂ := (hLiftSmul c).single_coordinate_condition h hG g 0
  have w₁ := (hLiftSmul ϱ).single_coordinate_condition h hG 1 m
  have w₂ := (hLiftSmul c).single_coordinate_condition h hG 1 0
  have C0 := (tail_opposite_eventually_orthogonal h hG g 0).2
  rw [g₀] at hPrependGrowth u₃ v₂ C0
  rw [g₁] at u₁ v₁
  have add : ∀ᶠ d in atTop, pairing2 (truncatedSum G d) ((x (evenLinearForm (basisVector m)) ⊞₂ c • prependDigit G (evenLinearForm (basisVector 0 + basisVector m))) ⊞₂
      c • tailComplementSum D η l j (evenLinearForm (basisVector 0 + basisVector m))) = pairing2 (truncatedSum G d) (x (evenLinearForm (basisVector m)) ⊞₂ c • prependDigit G (evenLinearForm (basisVector 0 + basisVector m))) +
        pairing2 (truncatedSum G d) (c • tailComplementSum D η l j (evenLinearForm (basisVector 0 + basisVector m))) := by
    filter_upwards [EventuallyMatchesGrowth.box h hG u₁ hPrependGrowth, EventuallyMatchesGrowth.box h hG u₁ u₃, C0] with d e₁ e₂ e₃
    have e₃ := (e₃ ⊥ bot_le).1
    rw [submoduleValue_bot h hG] at e₃
    rw [← split, e₁.2, inner_smul_right2, e₃, mul_zero, add_zero, ← e₂.2, evenLinearForm, evenLinearForm, evenLinearForm, linear_form_add]
    rfl
  have hBoxEq2 : ϱ • O.G' (basisVector m) ⊞₂ c • O.G' (basisVector 0 + basisVector m) = ϱ • O.G' (basisVector m) ⊞₂ c • O.G' (basisVector 0) := by
    have e := (hLiftSmul c).mono h hG (hLiftSmul ϱ) le (fun _ _ => by simp) _ _ pair
    rw [← linear_form_add, box_comm, box_comm (c • _)] at e
    simp only [← O.T.transfer_smul2]
    rw [← (map_preserves_cone_geometry h hG O.T (subset_closure ⟨_, v₁⟩) (subset_closure ⟨_, v₂⟩)).2.1, e]
    exact (map_preserves_cone_geometry h hG O.T (subset_closure ⟨_, w₁⟩) (subset_closure ⟨_, w₂⟩)).2.1
  have hCancelled : ∀ (c : ℝ≥0) (a : LevelVector p j), reduceCoeffs a ≠ 0 → O.Z.isCancelledAll (c • O.G' a) := fun c a ha =>
    O.Z.isFibreClosedCone_cancelled.cone.smul c _ (O.cancelled_growth_of_reduce_ne_zero h hG ha)
  have const : c • (1 : ℝ → ℝ≥0) = fun _ => c := funext fun _ => mul_one c
  rw [split, GrowthActionCompatibility.inducedMap, (O.T.transfer_dist_box_of_additivity add).2, (map_preserves_cone_geometry h hG O.T (subset_closure ⟨_, u₁⟩) (subset_closure ⟨_, hPrependGrowth⟩)).2.1,
    ← GrowthActionCompatibility.inducedMap, ← GrowthActionCompatibility.inducedMap, hx.map_eval_of_reduction_ne_zero h hG (reduceCoeffs_basis_ne_zero m), hSmul.map_eval_of_reduction_ne_zero h hG hReduceNeZero, hReduceEq, reduce_coeffs_basis, const,
    regroup_cancelled_and_F_box O.Z hx.admissible_weight (isAdmissibleWeight.const c) (coordinate_form_admissible m) (coordinate_form_admissible 0) (by simp) (by simp [hm.symm])
      (by simp [hm.symm]) (hCancelled _ _ (reduceCoeffs_basis_ne_zero m)) (hCancelled _ _ hReduceNeZero), hBoxEq2]

omit hx hm in
theorem norm_sq_basis_growth_eq_variance (m : ℕ) : norm2 (O.G' (basisVector m)) ^ 2 = j * windowLogWidth η := by
  rw [GrowthActionCompatibility.G', GrowthActionCompatibility.inducedMap, FiniteRankModel.DimensionPreservingMap.toFiltration3, (Filtration2.inner_le_map_and_norm_map _ _ _ _ 0).2]
  exact hG.norm_sq_eq_level_mul_windowLogWidth h ((nondegenerate_of_nonzero_reduction (reduceCoeffs_basis_ne_zero m)).comp (balanced_reduce j.le_succ))

theorem shiftedPair_pairing_lower_bound (le : c ≤ ϱ) : c * c * (j * windowLogWidth η) + ∫ μ, (((fun _ => c) ⊓ β) μ * ((fun _ => c) ⊓ β) μ : ℝ) ∂O.Z.m ≤
    pairing2 (O.inducedMap (shiftedPair c x (evenLinearForm (basisVector 0)) (evenLinearForm (basisVector m))))
      (c • O.G' (basisVector 0) ⊞₂ O.Z.F ((fun _ => c) ⊓ β) (Finsupp.single 0 1)) := by
  have hδ : isAdmissibleWeight p ((fun _ => c) ⊓ β) := (isAdmissibleWeight.const c).min hx.admissible_weight.1
  have pair := nondegenerate_basis_form_sequence (p := p) (j := j).pair2 hm.symm
  have hPairNondegenerate2 : Uniform2 (PrimeCoordinates.pair2 (evenLinearForm (basisVector 0 : LevelVector p j)) (evenLinearForm (basisVector 0 + basisVector m : LevelVector p j))) := by
    rw [evenLinearForm, evenLinearForm, linear_form_add]
    exact nondegenerate_pair_add_left pair
  have hLift := (O.lift_up_zero h hG).symmetric2
  have hFixed : Invariant2 (evenLinearForm (basisVector 0 + basisVector m : LevelVector p j)) (c • tailComplementSum D η l j (evenLinearForm (basisVector 0 + basisVector m))) :=
    (stabilizer_fixed_closed_subcone _).1.smul c _ ((hG.tail_complement_symmetric h).eqv.invariant_of_uniform (nondegenerate_snd_of_pair hPairNondegenerate2))
  have k₀ := O.cancelled_growth_of_reduce_ne_zero h hG (reduceCoeffs_basis_ne_zero 0)
  have k₁ := O.cancelled_growth_of_reduce_ne_zero h hG (reduceCoeffs_basis_ne_zero m)
  have cone := O.Z.isFibreClosedCone_cancelled.cone
  have ne : ∀ m, (Finsupp.single m 1 : CoordSpace p) ≠ 0 := fun m => by simp
  have ne' : (Finsupp.single 0 1 + Finsupp.single m 1 : CoordSpace p) ≠ 0 := fun e => by
    simpa [hm.symm] using DFunLike.congr_fun e 0
  have a₁ : 0 ≤ pairing2 (O.G' (basisVector 0)) (O.G' (basisVector m)) :=
    (gram_eq_zero_of_indep (indep_of_nondegenerate_pair pair) (hLift.inFixedPolar _ (nondegenerate_fst_of_pair pair)) (hLift.eqv.invariant_of_uniform (nondegenerate_fst_of_pair pair))
      (hLift.eqv.invariant_of_uniform (nondegenerate_snd_of_pair pair))).ge.trans (Filtration2.inner_le_map_and_norm_map _ _ _ _ _).1
  have a₂ : 0 ≤ pairing2 (O.G' (basisVector 0)) (O.inducedMap (c • tailComplementSum D η l j (evenLinearForm (basisVector 0 + basisVector m)))) :=
    (gram_eq_zero_of_indep (indep_of_nondegenerate_pair hPairNondegenerate2) (hLift.inFixedPolar _ (nondegenerate_fst_of_pair hPairNondegenerate2)) (hLift.eqv.invariant_of_uniform (nondegenerate_fst_of_pair hPairNondegenerate2)) hFixed).ge.trans
      (Filtration2.inner_le_map_and_norm_map _ _ _ _ _).1
  have a₃ := inner_add_le_inner_box (O.G' (basisVector 0)) (ϱ • O.G' (basisVector m)) (c • O.G' (basisVector 0))
  have a₄ := inner_add_le_inner_box (O.G' (basisVector 0)) (O.Z.F β (Finsupp.single m 1))
    (O.Z.F (fun _ => c) (Finsupp.single 0 1 + Finsupp.single m 1))
  rw [inner_smul_right2, inner_smul_right2, inner_self, norm_sq_basis_growth_eq_variance h hG] at a₃
  rw [(k₀.pairings_eq_zero_and_cancels hx.admissible_weight).1 _ (ne m), (k₀.pairings_eq_zero_and_cancels (isAdmissibleWeight.const c)).1 _ ne'] at a₄
  have b₁ := (TransportedFamily.isCancelledAll.pairings_eq_zero_and_cancels (cone.box _ (cone.smul ϱ _ k₁) _ (cone.smul c _ k₀)) hδ).1 _ (ne 0)
  have b₂ := integral_sq_le_gram_coordinate_box O.Z hx.admissible_weight (isAdmissibleWeight.const c) (coordinate_form_admissible 0) (coordinate_form_admissible m) hδ inf_le_right inf_le_left
    (d := Finsupp.single 0 1) (d' := Finsupp.single m 1) (by simp) (by simp [hm.symm]) (by simp [hm]) (by simp)
  have b₃ := O.gram_F_graph_nonneg_of_invariant h hG hδ (hFixed.mono (Z' := restrictTo (initialCoordSet _ evenEmbedding _)) fun _ _ e =>
    linear_form_dependsOn_initial evenEmbedding (Finset.subset_range_sup_succ _) fun n hn => congrFun e ⟨n, hn⟩) (ne 0)
  have three : ∀ z k b w : O.T.N.F, pairing2 z k + pairing2 z b + pairing2 z w ≤ pairing2 z ((k ⊞₂ b) ⊞₂ w) := fun z k b w =>
    (add_le_add (inner_add_le_inner_box z k b) le_rfl).trans (inner_add_le_inner_box z _ w)
  rw [map_shiftedPair_eq_box_decomposition h hG hx hm le]
  refine le_trans ?_ (inner_add_le_inner_box _ _ _)
  rw [inner_smul_right2, inner_comm _ (O.G' _), inner_comm _ (O.Z.F _ _)]
  refine add_le_add ?_ (le_trans ?_ (three _ _ _ _))
  · rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (three _ _ _ _)) c.2
    linarith [mul_nonneg ϱ.coe_nonneg a₁]
  · rw [inner_comm] at b₁
    linarith

end AuxiliaryTheory.PrimeCoordinates.WeightedDigitApproximation
