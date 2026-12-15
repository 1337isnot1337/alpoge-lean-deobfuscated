/- Reading edition
Computes eventual Gram pairings for weighted generators, proves closure properties of the
equality condition, and shows that the induced map preserves distances, sums and Gram
pairings on the resulting cone.
-/

module

public import P.PrimeCoordinates.E.EvenOddCoordinateActionsAndShears
import P.PrimeCoordinates.S.ShearCompatibleVectors
import P.PrimeCoordinates.P.ProjectiveFibreInterpolationOverPrimeField

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
set_option linter.unusedSectionVars false
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace ShearSymmetry
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {j : ℕ}

theorem nondegenerate_generator_family (g : LinearGroup p j) {σ : Type} [Fintype σ] [DecidableEq σ] (i : σ ↪ ℕ) :
    Uniform2 fun ω α => evenLinearForm (survives g (i α)) ω := nondegenerate_coord_forms_of_embedding evenEmbedding g i
theorem expansion_is_generator (g : LinearGroup p j) (l : ℕ) : (coordinateExpansion evenEmbedding g l).Is (evenLinearForm (survives g l)) := coord_expansion_is_form evenEmbedding g l
theorem nondegenerate_of_nonzero_reduction {a : LevelVector p j} (h : reduceCoeffs a ≠ 0) : Uniform2 (evenLinearForm a) :=
  (nondegenerate_family_iff.1 (nondegenerate_of_independent_mod_p evenEmbedding (fun _ : Unit => a) (linearIndependent_unique_iff.2 h))).1 ()

variable [W.IsDense] {D : WeightedSupportSystem W} {η l : ℝ} (h : Orthogonal2 p η l) {G : LevelFunction W j} (hG : Good D η l j G)
include h hG
theorem generatorSum_eq_of_span_eq (g g' : LinearGroup p j) (s s' : Finset ℕ)
    (e : Submodule.span (ZMod (p ^ (j + 1))) (survives g '' s) = Submodule.span (ZMod (p ^ (j + 1))) (survives g' '' s')) :
    transformedGrowthSum G g s = transformedGrowthSum G g' s' := columnBox_eq_of_span_eq (growth_up_massNormalized h hG) e
theorem eventually_fixed_and_eq_generatorSum (g : LinearGroup p j) : ∀ᶠ d in atTop, (evenCoordinateAction W j).toFiltration3 g (hasOppositePairs G d) = hasOppositePairs G d ∧ hasOppositePairs G d = transformedGrowthSum G g (Finset.range d) :=
  (finitaryLinearGroup.eventually_supportedOn g).mono fun d hd => have range := columnBox_one_eq (ι := evenEmbedding) (growth_up_massNormalized h hG) hd
    ⟨(even_coordinate_action_apply g _).trans ((rho_smul_columnBox (growth_up_massNormalized h hG).symmetric2.eqv g).trans (by rw [mul_one]; exact range.symm)), range⟩
private theorem gram_weightedSum_of_supported {d : ℕ} {g : LinearGroup p j} (hg : finitaryLinearGroup.Support2 g d) {β : ℕ →₀ ℝ} (hβ : β.support ⊆ Finset.range d) :
    pairing2 (hasOppositePairs G d) (signedCoordinateSum W evenEmbedding g β) = (β.sum fun _ b => b) * (j * dyadicScale η) :=
  (congrArg (pairing2 · _) (columnBox_one_eq (growth_up_massNormalized h hG) hg)).trans (gram_columnBox_signedSum (growth_up_massNormalized h hG) hβ)
theorem eventually_gram_weightedSum (g : LinearGroup p j) (β : ℕ →₀ ℝ) :
    ∀ᶠ d in atTop, pairing2 (hasOppositePairs G d) (signedCoordinateSum W evenEmbedding g β) = (β.sum fun _ b => b) * (j * dyadicScale η) :=
  (eventually_supported_range g β).mono fun _ hd => gram_weightedSum_of_supported h hG hd.1 hd.2
theorem gram_le_gram_weightedSum {d : ℕ} {g : LinearGroup p j} (hg : finitaryLinearGroup.Support2 g d) {β : ℕ →₀ ℝ} (hβ : β.support ⊆ Finset.range d) {u : W.M.F}
    (hu : IsShearCompatible d g β u) : pairing2 (hasOppositePairs G d) u ≤ pairing2 (hasOppositePairs G d) (signedCoordinateSum W evenEmbedding g β) :=
  (gram_columnBox_le_of_shearCompatible (growth_up_massNormalized h hG) hg hβ hu).trans_eq (gram_weightedSum_of_supported h hG hg hβ).symm
private theorem gram_weightedSum_sum {d : ℕ} {g : LinearGroup p j} (hg : finitaryLinearGroup.Support2 g d) {τ : Type} (C : Finset τ) (β : τ → ℕ →₀ ℝ) :
    pairing2 (hasOppositePairs G d) (signedCoordinateSum W evenEmbedding g (∑ v ∈ C, β v)) = ∑ v ∈ C, pairing2 (hasOppositePairs G d) (signedCoordinateSum W evenEmbedding g (β v)) := by
  have admissibleMultiplicityFamilies : hasOppositePairs G d ∈ IsFiberStable W evenEmbedding g :=
    Set.mem_of_eq_of_mem (columnBox_one_eq (growth_up_massNormalized h hG) hg) (columnBox_mem_polar (growth_up_massNormalized h hG).symmetric2.eqv)
  rw [(represents_signedCoordinateSum_finset_sum evenEmbedding g C β).inner_eq_integral_mul _ admissibleMultiplicityFamilies]
  exact Finset.sum_congr rfl fun v _ => ((represents_signedCoordinateSum evenEmbedding g (β v)).inner_eq_integral_mul _ admissibleMultiplicityFamilies).symm
theorem box_preserves_gram_equality {d : ℕ} {g : LinearGroup p j} (hg : finitaryLinearGroup.Support2 g d) {β β' : ℕ →₀ ℝ} (hβ : β.support ⊆ Finset.range d)
    (hβ' : β'.support ⊆ Finset.range d) {u u' : W.M.F} (hu : IsShearCompatible d g β u) (hu' : IsShearCompatible d g β' u')
    (e : pairing2 (hasOppositePairs G d) u = pairing2 (hasOppositePairs G d) (signedCoordinateSum W evenEmbedding g β)) (e' : pairing2 (hasOppositePairs G d) u' = pairing2 (hasOppositePairs G d) (signedCoordinateSum W evenEmbedding g β')) :
    IsShearCompatible d g (β + β') (u ⊞₂ u') ∧ pairing2 (hasOppositePairs G d) (u ⊞₂ u') = pairing2 (hasOppositePairs G d) (signedCoordinateSum W evenEmbedding g (β + β')) ∧
      pairing2 (hasOppositePairs G d) (u ⊞₂ u') = pairing2 (hasOppositePairs G d) u + pairing2 (hasOppositePairs G d) u' := by
  have supp : (β + β').support ⊆ Finset.range d := Finsupp.support_add.trans (Finset.union_subset hβ hβ')
  have upper := gram_le_gram_weightedSum h hG hg supp (ShearSymmetry.box_preserves_gram_equality hu hu')
  have lower := inner_box_left_of_compatible (hasOppositePairs G d) u u'
  have add : pairing2 (hasOppositePairs G d) (signedCoordinateSum W evenEmbedding g (β + β')) = pairing2 (hasOppositePairs G d) u + pairing2 (hasOppositePairs G d) u' := by
    rw [e, e', gram_weightedSum_of_supported h hG hg supp, gram_weightedSum_of_supported h hG hg hβ, gram_weightedSum_of_supported h hG hg hβ',
      Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl, add_mul]
  exact ⟨ShearSymmetry.box_preserves_gram_equality hu hu', by linarith, by linarith⟩
theorem eventualEquality_weightedSum (g : LinearGroup p j) (β : ℕ →₀ ℝ) : EventuallyMatchesGrowth G g β (signedCoordinateSum W evenEmbedding g β) :=
  (eventually_supported_range g β).mono fun _ hd => ⟨isShearCompatible_signedCoordinateSum hd.1 hd.2, rfl⟩
theorem eventualEquality_zero_weights (g : LinearGroup p j) {y : W.M.F} (hy : AvoidsLevelCoordinates p j y) : EventuallyMatchesGrowth G g 0 y :=
  (finitaryLinearGroup.eventually_supportedOn g).mono fun d hd => ⟨isShearCompatible_zero_of_avoidsLevel hy, by
    obtain ⟨I, on, off⟩ := hy
    have nice := growth_up_massNormalized h hG
    rw [signedCoordinateSum_zero, inner_zero_right2]
    exact gram_eq_zero_of_disjoint_support (disjoint_initialCoordSet_of_avoids (fun l => off _) d).symm (columnBox_inFixedPolar nice.symmetric2)
      ((columnBox_one_eq nice hd).symm ▸ supportedOn_columnBox nice.symmetric2.eqv hd) on⟩
theorem eventualEquality_single_weight (g : LinearGroup p j) (i : ℕ) {x : LevelFunction W (j + 1)} (hx : Eqv x) {ϱ : ℝ≥0} (hle : Le x fun E => ϱ • partitionValue W E)
    (hip : ∀ L, Uniform2 L → pairing2 (x L) (G.up (j + 1) L) = ϱ * (j * dyadicScale η)) :
    EventuallyMatchesGrowth G g (Finsupp.single i ϱ) (x (evenLinearForm (survives g i))) := by
  filter_upwards [eventually_supported_range g (Finsupp.single i ϱ), eventually_gt_atTop i] with d hd hi
  refine ⟨shearCompatible_single_gram hd.1 hi hx hle, ?_⟩
  have nice := growth_up_massNormalized h hG
  rw [gram_weightedSum_of_supported h hG hd.1 hd.2, Finsupp.sum_single_index rfl, ← hip _ (nondegenerate_coord_form evenEmbedding g i), inner_comm (x _),
    ← gram_columnBox_of_fixed nice.symmetric2 (Finset.mem_range.2 hi) (hx.perm_apply_eq_of_fixes_torsion (nondegenerate_coord_form evenEmbedding g i)), ← columnBox_one_eq nice hd.1]
  rfl
theorem EventuallyMatchesGrowth.box {g : LinearGroup p j} {β β'} {u u' : W.M.F} (hu : EventuallyMatchesGrowth G g β u) (hu' : EventuallyMatchesGrowth G g β' u') :
    EventuallyMatchesGrowth G g (β + β') (u ⊞₂ u') := by
  filter_upwards [hu, hu', eventually_supported_range g β, eventually_supported_range g β'] with d a a' b b'
  exact (box_preserves_gram_equality h hG b.1 b.2 b'.2 a.1 a'.1 a.2 a'.2).imp_right And.left
theorem EventuallyMatchesGrowth.smul {g : LinearGroup p j} {β} {u : W.M.F} (hu : EventuallyMatchesGrowth G g β u) (c : ℝ≥0) : EventuallyMatchesGrowth G g ((c : ℝ) • β) (c • u) :=
  hu.mono fun _ hd => ⟨isShearCompatible_smul hd.1 c, by rw [signedCoordinateSum_smul, inner_smul_right2, inner_smul_right2, hd.2]⟩
theorem EventuallyMatchesGrowth.lift_mem_C {g : LinearGroup p j} {β} {u : ℕ → W.M.F} (hu : ∀ i, EventuallyMatchesGrowth G g β (u i)) (N : ℕ) : EventuallyMatchesGrowth G g β (transferMap u N) := by
  filter_upwards [(eventually_all_finset (Finset.range (N + 1))).2 fun i _ => hu i, eventually_supported_range g β] with d a b
  have prec := isShearCompatible_frobeniusLift (fun i => (hu i).exists.choose_spec.1.1)
    fun i hi => (a i (Finset.mem_range_succ_iff.2 hi)).1
  refine ⟨prec, le_antisymm (gram_le_gram_weightedSum h hG b.1 b.2 prec) ?_⟩
  have lower := (uniform_barycenter_properties u N).1 (hasOppositePairs G d)
  rw [Finset.sum_congr rfl fun i hi => (inner_comm _ _).trans (a i hi).2, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, Nat.cast_succ, mul_div_cancel_left₀ _ (by positivity)] at lower
  exact lower.trans_eq (inner_comm _ _)
theorem EventuallyMatchesGrowth.eval2 {g : LinearGroup p j} (C : Finset (OnePoint (ZMod p))) {β : OnePoint (ZMod p) → ℕ →₀ ℝ}
    {z : OnePoint (ZMod p) → W.M.F} (hz : ∀ v ∈ C, EventuallyMatchesGrowth G g (β v) (z v)) (s) :
    EventuallyMatchesGrowth G g (∑ v ∈ C, β v) (fibreInterp p C z s) := by
  filter_upwards [(eventually_all_finset C).2 hz, eventually_supported_range g (∑ v ∈ C, β v)] with d a b
  have prec := isShearCompatible_fibreInterp (fun v hWitness => (a v hWitness).1) s
  refine ⟨prec, le_antisymm (gram_le_gram_weightedSum h hG b.1 b.2 prec) ?_⟩
  rw [gram_weightedSum_sum h hG b.1, ← Finset.sum_congr rfl fun v hWitness => (a v hWitness).2]
  exact sum_gram_le_projective_op_gram _
theorem EventuallyMatchesGrowth.move {g : LinearGroup p j} {β} {u : W.M.F} (hu : EventuallyMatchesGrowth G g β u) (g' : LinearGroup p j) :
    EventuallyMatchesGrowth G (g' * g) β (rho2 _ evenEmbedding g' • u) := by
  filter_upwards [hu, eventually_supported_range g β, finitaryLinearGroup.eventually_supportedOn g', eventually_fixed_and_eq_generatorSum h hG g'] with d a b hg' fix
  refine ⟨isShearCompatible_rho_smul b.1 b.2 hg' a.1, ?_⟩
  rw [← rho_smul_signedCoordinateSum, ← fix.1, even_coordinate_action_apply, inner_smul_smul2, inner_smul_smul2, a.2]
theorem EventuallyMatchesGrowth.congr {g g' : LinearGroup p j} {β β'} {u : W.M.F} (hu : EventuallyMatchesGrowth G g β u) (e : signedCoordinateSum W evenEmbedding g β = signedCoordinateSum W evenEmbedding g' β') :
    EventuallyMatchesGrowth G g' β' u := by
  obtain ⟨d, b, b'⟩ := ((eventually_supported_range g β).and (eventually_supported_range g' β')).exists
  obtain ⟨τ, flip⟩ := exists_renaming_even_to_odd W j d
  have e' : signedCoordinateSum W oddEmbedding g β = signedCoordinateSum W oddEmbedding g' β' := by rw [← flip g β b.1 b.2, e, flip g' β' b'.1 b'.2]
  simpa only [EventuallyMatchesGrowth, IsShearCompatible, e, e'] using hu
theorem weightedSum_eq_of_span_eq (g g' : LinearGroup p j) (s s' : Finset ℕ)
    (e : Submodule.span (ZMod (p ^ (j + 1))) (survives g '' s) = Submodule.span (ZMod (p ^ (j + 1))) (survives g' '' s'))
    (ϱ : ℝ≥0) (β : ℕ →₀ ℝ) (β' : ℕ →₀ ℝ) (hβ : ∀ i, β i = if i ∈ s then (ϱ : ℝ) else 0)
    (hβ' : ∀ i, β' i = if i ∈ s' then (ϱ : ℝ) else 0) : signedCoordinateSum W evenEmbedding g β = signedCoordinateSum W evenEmbedding g' β' := by
  have ones : ∀ {s : Finset ℕ} {β : ℕ →₀ ℝ}, (∀ i, β i = if i ∈ s then (ϱ : ℝ) else 0) →
      β = (ϱ : ℝ) • ∑ l ∈ s, Finsupp.single l 1 := fun hβ => Finsupp.ext fun i => by
    simp [hβ, Finsupp.single_apply]
  rw [ones hβ, ones hβ', signedCoordinateSum_smul, signedCoordinateSum_smul, signedCoordinateSum_indicator_eq_partition, signedCoordinateSum_indicator_eq_partition]
  refine congrArg _ (partitionElement_eq_of_refines (fun _ _ target_matches => funext fun i => determinedBy_coord_forms_of_mem_span ?_ _ _ target_matches)
    fun _ _ target_matches => funext fun i => determinedBy_coord_forms_of_mem_span ?_ _ _ target_matches)
  exacts [e ▸ Submodule.subset_span ⟨i, i.2, rfl⟩, e ▸ Submodule.subset_span ⟨i, i.2, rfl⟩]
theorem isSubcone_and_isClosed (g : LinearGroup p j) : TangentRealization (growthMatchingClosure G g) ∧ IsClosed (growthMatchingClosure G g) :=
  ⟨TangentRealization.closure2 ⟨⟨0, signedCoordinateSum_zero (W := W) ▸ eventualEquality_weightedSum h hG g 0⟩, fun c _ ⟨_, hu⟩ => ⟨_, hu.smul h hG c⟩,
    fun _ ⟨_, hu⟩ _ ⟨_, hu'⟩ => ⟨_, hu.box h hG hu'⟩⟩, isClosed_closure⟩
variable (T : EquivariantAsymptoticLimit (evenCoordinateAction W j) (hasOppositePairs G))
theorem map_preserves_cone_geometry {g : LinearGroup p j} {u u' : W.M.F} (hu : u ∈ growthMatchingClosure G g) (hu' : u' ∈ growthMatchingClosure G g) :
    dist (T.inducedMap.toFiltration3 u) (T.inducedMap.toFiltration3 u') = dist u u' ∧ T.inducedMap.toFiltration3 (u ⊞₂ u') = T.inducedMap.toFiltration3 u ⊞₂ T.inducedMap.toFiltration3 u' ∧
      pairing2 (T.inducedMap.toFiltration3 u) (T.inducedMap.toFiltration3 u') = pairing2 u u' := by
  have norm : ∀ x, norm2 (T.inducedMap.toFiltration3 x) = norm2 x := fun x => (Filtration2.inner_le_map_and_norm_map _ _ _ x x).2
  have profile_le_add_abs : LipschitzWith 1 T.inducedMap.toFiltration3 := LipschitzWith.mk_one fun x y =>
    (sq_le_sq₀ dist_nonneg dist_nonneg).1 (by
      have : pairing2 x y ≤ pairing2 (T.inducedMap.toFiltration3 x) (T.inducedMap.toFiltration3 y) := (Filtration2.inner_le_map_and_norm_map _ _ _ x y).1
      rw [dist_sq_eq_norm_sq_sub_inner, dist_sq_eq_norm_sq_sub_inner, norm, norm]
      linarith)
  have cont := profile_le_add_abs.continuous
  have iso : dist (T.inducedMap.toFiltration3 u) (T.inducedMap.toFiltration3 u') = dist u u' := by
    have closed : IsClosed {q : W.M.F × W.M.F | dist (T.inducedMap.toFiltration3 q.1) (T.inducedMap.toFiltration3 q.2) = dist q.1 q.2} :=
      isClosed_eq (by fun_prop) (by fun_prop)
    refine closed.closure_subset_iff.2 ?_ (closure_prod_eq.ge (Set.mk_mem_prod hu hu'))
    rintro ⟨x, x'⟩ ⟨⟨β, hx⟩, β', hx'⟩
    refine (T.transfer_dist_box_of_additivity ?_).1
    filter_upwards [hx, hx', eventually_supported_range g β, eventually_supported_range g β'] with d a a' b b'
    exact (box_preserves_gram_equality h hG b.1 b.2 b'.2 a.1 a'.1 a.2 a'.2).2.2
  exact ⟨iso, map_box_of_dist_eq profile_le_add_abs T.transfer_smul2 iso, by rw [pairing2, pairing2, norm, norm, iso]⟩
theorem map_finite_average {g : LinearGroup p j} {u : ℕ → W.M.F} (hu : ∀ i, u i ∈ growthMatchingClosure G g) (N : ℕ) :
    T.inducedMap.toFiltration3 (transferMap u N) = transferMap (fun i => T.inducedMap.toFiltration3 (u i)) N :=
  map_barycenter_of_isometry_on ((isSubcone_and_isClosed h hG g).1.closed_convex_nonempty isClosed_closure) (fun _ hx _ hy => (map_preserves_cone_geometry h hG T hx hy).1) hu N
theorem map_projective_evaluation {g : LinearGroup p j} (C : Finset (OnePoint (ZMod p))) {β : OnePoint (ZMod p) → ℕ →₀ ℝ}
    {z : OnePoint (ZMod p) → W.M.F} (hz : ∀ v ∈ C, EventuallyMatchesGrowth G g (β v) (z v)) (s) :
    T.inducedMap.toFiltration3 (fibreInterp p C z s) = fibreInterp p C (fun v => T.inducedMap.toFiltration3 (z v)) s := by
  refine T.bot C z s ?_
  filter_upwards [EventuallyMatchesGrowth.eval2 h hG C hz s, (eventually_all_finset C).2 hz, finitaryLinearGroup.eventually_supportedOn g] with d a b hg
  rw [a.2, gram_weightedSum_sum h hG hg, Finset.sum_congr rfl fun v hWitness => (b v hWitness).2]

end AuxiliaryTheory.PrimeCoordinates
