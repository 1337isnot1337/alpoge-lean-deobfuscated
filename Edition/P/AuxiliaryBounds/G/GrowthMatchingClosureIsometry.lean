/- Reading edition
Shows elements eventually matching growth along a finitary group element are closed under
box sums, scaling and interpolation, form a closed cone, and are transported isometrically
by the graph action.
-/

module

public import P.AuxiliaryBounds.E.EvenOddShearGrowthClosure

import P.AuxiliaryBounds.S.ShearCompatibleClosureProperties

import P.PrimeCoordinates.F.FibreInterpolationOrthogonality

namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
export _root_.AuxiliaryTheory.PrimeCoordinates (EquivariantAsymptoticLimit uniform_barycenter_properties reduceCoeffs exists_uniform_realization)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.EquivariantAsymptoticLimit
export _root_.AuxiliaryTheory.PrimeCoordinates.EquivariantAsymptoticLimit (transfer_dist_box_of_additivity)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.EquivariantAsymptoticLimit
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.IsBoxCone
export _root_.AuxiliaryTheory.PrimeCoordinates.IsBoxCone (closure2)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.IsBoxCone
namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

set_option linter.unusedSectionVars false

noncomputable section

namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
open _root_.AuxiliaryTheory _root_.AuxiliaryTheory.PrimeCoordinates

open MetricCone CompleteCATZeroSpace ShearSymmetry

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {j : ℕ}

theorem nondegenerate_even_linear_form_family (g : LinearGroup p j) {σ : Type} [Fintype σ] [DecidableEq σ] (i : σ ↪ ℕ) :
    Uniform2 fun ω α => evenForm (basisImage g (i α)) ω :=
  nondegenerate_survivorForm_family evenEmbedding g i

theorem coordinate_expansion_is_even_linear_form (g : LinearGroup p j) (l : ℕ) : (coordinateExpansion evenEmbedding g l).Is (evenForm (basisImage g l)) :=
  coordinateExpansion_is_survivorForm evenEmbedding g l

theorem nondegenerate_even_linear_form {a : PrimePowerCoordSpace p j} (h : reduceCoeffs a ≠ 0) : Uniform2 (evenForm a) := by
  obtain ⟨g, hg⟩ := exists_uniform_realization (m := 1) (fun _ => a) (linearIndependent_unique_iff.2 h)
    ⟨fun _ => 0, fun x y _ => Subsingleton.elim x y⟩
  rw [← (hg 0 : basisImage g 0 = a)]
  exact nondegenerate_survivorForm evenEmbedding g 0

variable [W.IsDense] {D : WeightedSupportData W} {η l : ℝ} (h : WindowBounds p η l) {G : DigitFamily W j} (hG : Good D η l j G)

include h hG

private theorem gram_signed_coordinate_sum_of_support {g : LinearGroup p j} {d : ℕ} {β : ℕ →₀ ℝ} (hg : finitaryLinearGroup.Support2 g d) (hβ : β.support ⊆ Finset.range d) :
    pairing2 (initialLiftSum G d) (weightedBoxSum W evenEmbedding g β) = (β.sum fun _ b => b) * (j * logWindowWidth η) := by
  have hN := up_is_shear_invariant_family h hG
  show pairing2 (V evenEmbedding (DigitFamily.up (j + 1) G) 1 (Finset.range d)) _ = _
  rw [v_one_eq_v_of_supported_on hN hg]
  exact gram_v_signed_coordinate_sum hN hβ

private theorem gram_signed_coordinate_sum_of_supported_on {d : ℕ} {g : LinearGroup p j} (hg : finitaryLinearGroup.Support2 g d) {β : ℕ →₀ ℝ} (hβ : β.support ⊆ Finset.range d) :
    pairing2 (initialLiftSum G d) (weightedBoxSum W evenEmbedding g β) = (β.sum fun _ b => b) * (j * logWindowWidth η) :=
  gram_signed_coordinate_sum_of_support h hG hg hβ

private theorem gram_signed_coordinate_sum_sum {d : ℕ} {g : LinearGroup p j} (hg : finitaryLinearGroup.Support2 g d) {τ : Type} (C : Finset τ) (β : τ → ℕ →₀ ℝ) :
    pairing2 (initialLiftSum G d) (weightedBoxSum W evenEmbedding g (∑ v ∈ C, β v)) = ∑ v ∈ C, pairing2 (initialLiftSum G d) (weightedBoxSum W evenEmbedding g (β v)) := by
  have hn := up_is_shear_invariant_family h hG
  have hk : initialLiftSum G d ∈ IsFiberStable W evenEmbedding g := Set.mem_of_eq_of_mem (v_one_eq_v_of_supported_on hn hg) (v_mem_fiber_stable_set hn.symmetric2.eqv)
  refine ((representsWithOpposite_signedCoordinateSum_sum evenEmbedding g C β).inner_eq_integral_mul _ hk).trans (Finset.sum_congr rfl ?_)
  intro v _
  exact ((representsWithOpposite_signedCoordinateSum evenEmbedding g (β v)).inner_eq_integral_mul _ hk).symm

theorem transformed_growth_sum_eq_of_span_eq (g g' : LinearGroup p j) (s s' : Finset ℕ)
    (e : Submodule.span (ZMod (p ^ (j + 1))) (basisImage g '' s) = Submodule.span (ZMod (p ^ (j + 1))) (basisImage g' '' s')) :
    basisLiftSum G g s = basisLiftSum G g' s' :=
  v_eq_of_span_eq (ι := evenEmbedding) (up_is_shear_invariant_family h hG) e

theorem eventually_fixed_and_eq_growth_sum (g : LinearGroup p j) : ∀ᶠ d in atTop, (evenAction W j).toFiltration3 g (initialLiftSum G d) = initialLiftSum G d ∧ initialLiftSum G d = basisLiftSum G g (Finset.range d) := by
  have hN := up_is_shear_invariant_family h hG
  filter_upwards [finitaryLinearGroup.eventually_supportedOn g] with d hd
  have hr := v_one_eq_v_of_supported_on (ι := evenEmbedding) hN hd
  refine ⟨?_, hr⟩
  rw [even_action_to_filtration]
  show rho2 _ evenEmbedding g • V evenEmbedding (DigitFamily.up (j + 1) G) 1 (Finset.range d) = V evenEmbedding (DigitFamily.up (j + 1) G) 1 (Finset.range d)
  rw [rho_smul_v hN.symmetric2.eqv, mul_one, hr]

theorem eventually_gram_signed_coordinate_sum (g : LinearGroup p j) (β : ℕ →₀ ℝ) :
    ∀ᶠ d in atTop, pairing2 (initialLiftSum G d) (weightedBoxSum W evenEmbedding g β) = (β.sum fun _ b => b) * (j * logWindowWidth η) := by
  filter_upwards [eventually_supportedOn_and_support_subset g β] with d hd
  exact gram_signed_coordinate_sum_of_support h hG hd.1 hd.2

theorem gram_le_of_shear_compatible {d : ℕ} {g : LinearGroup p j} (hg : finitaryLinearGroup.Support2 g d) {β : ℕ →₀ ℝ} (hβ : β.support ⊆ Finset.range d) {u : W.M.F}
    (hu : IsShearInvariantLift d g β u) : pairing2 (initialLiftSum G d) u ≤ pairing2 (initialLiftSum G d) (weightedBoxSum W evenEmbedding g β) := by
  rw [gram_signed_coordinate_sum_of_support h hG hg hβ]
  exact gram_levelVector_le_sum_mul_mass (up_is_shear_invariant_family h hG) hg hβ hu

theorem shear_compatible_box_add {d : ℕ} {g : LinearGroup p j} (hg : finitaryLinearGroup.Support2 g d) {β β' : ℕ →₀ ℝ} (hβ : β.support ⊆ Finset.range d)
    (hβ' : β'.support ⊆ Finset.range d) {u u' : W.M.F} (hu : IsShearInvariantLift d g β u) (hu' : IsShearInvariantLift d g β' u')
    (e : pairing2 (initialLiftSum G d) u = pairing2 (initialLiftSum G d) (weightedBoxSum W evenEmbedding g β)) (e' : pairing2 (initialLiftSum G d) u' = pairing2 (initialLiftSum G d) (weightedBoxSum W evenEmbedding g β')) :
    IsShearInvariantLift d g (β + β') (u ⊞₂ u') ∧ pairing2 (initialLiftSum G d) (u ⊞₂ u') = pairing2 (initialLiftSum G d) (weightedBoxSum W evenEmbedding g (β + β')) ∧
      pairing2 (initialLiftSum G d) (u ⊞₂ u') = pairing2 (initialLiftSum G d) u + pairing2 (initialLiftSum G d) u' := by
  have hs : (β + β').support ⊆ Finset.range d := Finsupp.support_add.trans (Finset.union_subset hβ hβ')
  have P := ShearSymmetry.shear_compatible_box_add hu hu'
  have up := gram_le_of_shear_compatible h hG hg hs P
  have low : pairing2 (initialLiftSum G d) u + pairing2 (initialLiftSum G d) u' ≤ pairing2 (initialLiftSum G d) (u ⊞₂ u') := by
    exact inner_box_left_of_compatible (initialLiftSum G d) u u'
  have t := gram_signed_coordinate_sum_of_support h hG hg hs
  rw [gram_signed_coordinate_sum_of_support h hG hg hβ] at e
  rw [gram_signed_coordinate_sum_of_support h hG hg hβ'] at e'
  rw [t, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)] at up ⊢
  exact ⟨P, by linarith, by linarith⟩

theorem eventually_matches_signed_coordinate_sum (g : LinearGroup p j) (β : ℕ →₀ ℝ) : IsEventualGramLift G g β (weightedBoxSum W evenEmbedding g β) :=
  (eventually_supportedOn_and_support_subset g β).mono fun _ hd => ⟨isShearCompatible_signedCoordinateSum hd.1 hd.2, rfl⟩

theorem eventually_matches_zero_of_avoids_levels (g : LinearGroup p j) {y : W.M.F} (hy : SupportedAwayFromDigits p j y) : IsEventualGramLift G g 0 y := by
  have hN := up_is_shear_invariant_family h hG
  obtain ⟨I, hI, hO⟩ := hy
  filter_upwards [finitaryLinearGroup.eventually_supportedOn g] with d hd
  refine ⟨isShearCompatible_zero_of_avoidsLevel ⟨I, hI, hO⟩, ?_⟩
  rw [signedCoordinateSum_zero, inner_zero_right2]
  show pairing2 (V evenEmbedding (DigitFamily.up (j + 1) G) 1 (Finset.range d)) y = 0
  rw [v_one_eq_v_of_supported_on hN hd]
  exact gram_eq_zero_of_disjoint_support (disjoint_initialCoordSet (fun l => hO _) d).symm (v_in_fixed_polar hN.symmetric2) (v_supported_on_initial_coords hN.symmetric2.eqv hd) hI

theorem eventually_matches_growth_single (g : LinearGroup p j) (i : ℕ) {x : DigitFamily W (j + 1)} (hx : Eqv x) {ϱ : ℝ≥0} (hle : Le x fun E => ϱ • partitionValue W E)
    (hip : ∀ L, Uniform2 L → pairing2 (x L) (G.up (j + 1) L) = ϱ * (j * logWindowWidth η)) :
    IsEventualGramLift G g (Finsupp.single i ϱ) (x (evenForm (basisImage g i))) := by
  have hN := up_is_shear_invariant_family h hG
  filter_upwards [(finitaryLinearGroup.eventually_supportedOn g).and (eventually_gt_atTop i)] with d ⟨hd, hi⟩
  refine ⟨shear_compatible_single hd hi hx hle, ?_⟩
  have hs : (Finsupp.single i (ϱ : ℝ)).support ⊆ Finset.range d :=
    Finsupp.support_single_subset.trans (Finset.singleton_subset_iff.2 (Finset.mem_range.2 hi))
  have hEmbeddingIndex := nondegenerate_survivorForm evenEmbedding g i
  rw [gram_signed_coordinate_sum_of_support h hG hd hs, Finsupp.sum_single_index rfl, ← hip _ hEmbeddingIndex, inner_comm (x (survivorForm evenEmbedding g i))]
  show pairing2 (V evenEmbedding (DigitFamily.up (j + 1) G) 1 (Finset.range d)) _ = _
  rw [v_one_eq_v_of_supported_on hN hd]
  exact gram_v_eq_gram_generator_of_fixed hN.symmetric2 (Finset.mem_range.2 hi) fun σ hσ => by rw [hx σ _ hEmbeddingIndex, hσ]

theorem IsEventualGramLift.box {g : LinearGroup p j} {β β'} {u u' : W.M.F} (hu : IsEventualGramLift G g β u) (hu' : IsEventualGramLift G g β' u') :
    IsEventualGramLift G g (β + β') (u ⊞₂ u') := by
  filter_upwards [hu, hu', eventually_supportedOn_and_support_subset g β, eventually_supportedOn_and_support_subset g β'] with d ⟨p₁, e₁⟩ ⟨p₂, e₂⟩ ⟨hd, hβ⟩ ⟨_, hβ'⟩
  exact (AuxiliaryTheory.PrimeCoordinates.shear_compatible_box_add h hG hd hβ hβ' p₁ p₂ e₁ e₂).imp_right And.left

theorem IsEventualGramLift.smul {g : LinearGroup p j} {β} {u : W.M.F} (hu : IsEventualGramLift G g β u) (c : ℝ≥0) : IsEventualGramLift G g ((c : ℝ) • β) (c • u) := by
  filter_upwards [hu] with d ⟨hp, e⟩
  exact ⟨isShearCompatible_nnreal_smul hp c, by rw [signedCoordinateSum_nnreal_smul, inner_smul_right2, inner_smul_right2, e]⟩

theorem IsEventualGramLift.frobenius_lift {g : LinearGroup p j} {β} {u : ℕ → W.M.F} (hu : ∀ i, IsEventualGramLift G g β (u i)) (N : ℕ) : IsEventualGramLift G g β (prefixBarycenter u N) := by
  have off : ∀ i, SupportedAwayFromOddDigits p j (u i) := fun i => (hu i).exists.choose_spec.1.1
  have ev : ∀ᶠ d in atTop, ∀ i ∈ Finset.range (N + 1), IsShearInvariantLift d g β (u i) ∧ pairing2 (initialLiftSum G d) (u i) = pairing2 (initialLiftSum G d) (weightedBoxSum W evenEmbedding g β) :=
    (eventually_all_finset _).2 fun i _ => hu i
  filter_upwards [ev, eventually_supportedOn_and_support_subset g β] with d hd ⟨hg, hβ⟩
  have P := isShearCompatible_frobeniusLift off fun i hi => (hd i (Finset.mem_range.2 (Nat.lt_succ_of_le hi))).1
  refine ⟨P, le_antisymm (gram_le_of_shear_compatible h hG hg hβ P) ?_⟩
  have low := (uniform_barycenter_properties u N).1 (initialLiftSum G d)
  rw [Finset.sum_congr rfl fun i hi => by rw [inner_comm, (hd i hi).2], Finset.sum_const, Finset.card_range, nsmul_eq_mul] at low
  push_cast at low
  rw [mul_div_cancel_left₀ _ (by positivity)] at low
  linarith [inner_comm (weightedBoxSum W evenEmbedding g β) (initialLiftSum G d), inner_comm (prefixBarycenter u N) (initialLiftSum G d)]

theorem IsEventualGramLift.eval2 {g : LinearGroup p j} (C : Finset (OnePoint (ZMod p))) {β : OnePoint (ZMod p) → ℕ →₀ ℝ}
    {z : OnePoint (ZMod p) → W.M.F} (hz : ∀ v ∈ C, IsEventualGramLift G g (β v) (z v)) (s) :
    IsEventualGramLift G g (∑ v ∈ C, β v) (fibreInterp p C z s) := by
  have ev := (eventually_supportedOn_and_support_subset g (∑ v ∈ C, β v)).and ((eventually_all_finset C).2 fun v hWitness =>
    (hz v hWitness).and (eventually_supportedOn_and_support_subset g (β v)))
  filter_upwards [ev] with d ⟨⟨hd, hs⟩, hWitness⟩
  have P := isShearCompatible_fibreInterp_sum (fun v hv' => (hWitness v hv').1.1) s
  refine ⟨P, le_antisymm (gram_le_of_shear_compatible h hG hd hs P) ?_⟩
  rw [gram_signed_coordinate_sum_of_support h hG hd hs, ← Finsupp.sum_finsetSum_index (fun _ => rfl) (fun _ _ _ => rfl), Finset.sum_mul]
  refine le_of_eq_of_le (Finset.sum_congr rfl fun v hv' => ?_) (sum_gram_le_projective_op_gram _)
  rw [(hWitness v hv').1.2, gram_signed_coordinate_sum_of_support h hG hd (hWitness v hv').2.2]

theorem IsEventualGramLift.move {g : LinearGroup p j} {β} {u : W.M.F} (hu : IsEventualGramLift G g β u) (g' : LinearGroup p j) :
    IsEventualGramLift G (g' * g) β (rho2 _ evenEmbedding g' • u) := by
  have hN := up_is_shear_invariant_family h hG
  filter_upwards [hu, eventually_supportedOn_and_support_subset g β, finitaryLinearGroup.eventually_supportedOn g', finitaryLinearGroup.eventually_supportedOn (g' * g)] with d ⟨hp, e⟩ ⟨hd, hβ⟩ hd' hdAux4
  refine ⟨isShearCompatible_rho_smul_mul hd hβ hd' hp, ?_⟩
  have fix : rho2 (p ^ (j + 1)) evenEmbedding g' • initialLiftSum G d = initialLiftSum G d := by
    show rho2 _ evenEmbedding g' • V evenEmbedding (DigitFamily.up (j + 1) G) 1 (Finset.range d) = V evenEmbedding (DigitFamily.up (j + 1) G) 1 (Finset.range d)
    rw [rho_smul_v hN.symmetric2.eqv, mul_one, ← v_one_eq_v_of_supported_on hN hd']
  rw [gram_signed_coordinate_sum_of_support h hG hdAux4 hβ, ← gram_signed_coordinate_sum_of_support h hG hd hβ, ← e, ← inner_smul_smul2 (rho2 (p ^ (j + 1)) evenEmbedding g') (initialLiftSum G d) u, fix]

theorem IsEventualGramLift.congr {g g' : LinearGroup p j} {β β'} {u : W.M.F} (hu : IsEventualGramLift G g β u) (e : weightedBoxSum W evenEmbedding g β = weightedBoxSum W evenEmbedding g' β') :
    IsEventualGramLift G g' β' u := by
  filter_upwards [hu, eventually_supportedOn_and_support_subset g β, eventually_supportedOn_and_support_subset g' β'] with d hd ⟨hg, hβ⟩ ⟨hg', hβ'⟩
  obtain ⟨τ, hτ⟩ := exists_renaming_evenSum_eq_oddSum W j d
  have hO : weightedBoxSum W oddEmbedding g β = weightedBoxSum W oddEmbedding g' β' := by rw [← hτ g β hg hβ, ← hτ g' β' hg' hβ', e]
  obtain ⟨⟨hoff, hOffCondition, hshift⟩, hip⟩ := hd
  exact ⟨⟨hoff, hOffCondition, fun σ hσ => hO ▸ hshift σ hσ⟩, e ▸ hip⟩

theorem signed_coordinate_sum_eq_of_span_eq (g g' : LinearGroup p j) (s s' : Finset ℕ)
    (e : Submodule.span (ZMod (p ^ (j + 1))) (basisImage g '' s) = Submodule.span (ZMod (p ^ (j + 1))) (basisImage g' '' s'))
    (ϱ : ℝ≥0) (β : ℕ →₀ ℝ) (β' : ℕ →₀ ℝ) (hβ : ∀ i, β i = if i ∈ s then (ϱ : ℝ) else 0)
    (hβ' : ∀ i, β' i = if i ∈ s' then (ϱ : ℝ) else 0) : weightedBoxSum W evenEmbedding g β = weightedBoxSum W evenEmbedding g' β' := by
  have hind : ∀ (t : Finset ℕ) (γ : ℕ →₀ ℝ), (∀ i, γ i = if i ∈ t then (ϱ : ℝ) else 0) →
      γ = (ϱ : ℝ) • ∑ l ∈ t, Finsupp.single l 1 := by
    intro t γ hγ
    ext i
    rw [hγ, Finsupp.smul_apply, Finsupp.finsetSum_apply]
    simp [Finsupp.single_apply]
  have hSpanEq : ∀ {g g' : LinearGroup p j} {s s' : Finset ℕ}, Submodule.span (ZMod (p ^ (j + 1))) (basisImage g '' s) =
      Submodule.span (ZMod (p ^ (j + 1))) (basisImage g' '' s') → determinedBy (fun ω (l : s) => survivorForm evenEmbedding g l ω) fun ω (l : s') => survivorForm evenEmbedding g' l ω :=
    fun e ω ω' hz => funext fun l => determined_by_generators_of_mem_span (by rw [← e]; exact Submodule.subset_span ⟨l, l.2, rfl⟩) ω ω' hz
  rw [hind s β hβ, hind s' β' hβ', signedCoordinateSum_nnreal_smul, signedCoordinateSum_nnreal_smul, signedCoordinateSum_sum_single_one, signedCoordinateSum_sum_single_one, partitionElement_eq_of_refines (hSpanEq e) (hSpanEq e.symm)]

theorem growth_matching_closure_flat_and_closed (g : LinearGroup p j) : IsBoxCone (eventualGramLiftClosure G g) ∧ IsClosed (eventualGramLiftClosure G g) := by
  refine ⟨IsBoxCone.closure2 ⟨⟨0, ?_⟩, fun c u ⟨β, hu⟩ => ⟨_, IsEventualGramLift.smul h hG hu c⟩,
    fun u ⟨β, hu⟩ u' ⟨β', hu'⟩ => ⟨_, IsEventualGramLift.box h hG hu hu'⟩⟩, isClosed_closure⟩
  simpa [signedCoordinateSum_zero] using eventually_matches_signed_coordinate_sum h hG g 0

private theorem eventually_gram_eq_of_matches_growth {g : LinearGroup p j} {β : ℕ →₀ ℝ} {u : W.M.F} (hu : IsEventualGramLift G g β u) :
    ∀ᶠ d in atTop, pairing2 (initialLiftSum G d) u = (β.sum fun _ b => b) * (j * logWindowWidth η) :=
  (hu.and (eventually_gram_signed_coordinate_sum h hG g β)).mono fun _ hd => hd.1.2.trans hd.2

variable (T : EquivariantAsymptoticLimit (evenAction W j) (initialLiftSum G))

theorem to_filtration_dist_add_gram {g : LinearGroup p j} {u u' : W.M.F} (hu : u ∈ eventualGramLiftClosure G g) (hu' : u' ∈ eventualGramLiftClosure G g) :
    dist (T.inducedMap.toFiltration3 u) (T.inducedMap.toFiltration3 u') = dist u u' ∧ T.inducedMap.toFiltration3 (u ⊞₂ u') = T.inducedMap.toFiltration3 u ⊞₂ T.inducedMap.toFiltration3 u' ∧
      pairing2 (T.inducedMap.toFiltration3 u) (T.inducedMap.toFiltration3 u') = pairing2 u u' := by
  set S : Set W.M.F := {u | ∃ β, IsEventualGramLift G g β u}
  have hS : ∀ x ∈ S ×ˢ S, dist (T.inducedMap.toFiltration3 x.1) (T.inducedMap.toFiltration3 x.2) = dist x.1 x.2 := by
    rintro ⟨x, y⟩ ⟨⟨β, hx⟩, ⟨β', hy⟩⟩
    refine (EquivariantAsymptoticLimit.transfer_dist_box_of_additivity T ?_).1
    filter_upwards [eventually_gram_eq_of_matches_growth h hG hx, eventually_gram_eq_of_matches_growth h hG hy, eventually_gram_eq_of_matches_growth h hG (IsEventualGramLift.box h hG hx hy)] with d e e' e''
    rw [e, e', e'', Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl, add_mul]
  have hmem : (u, u') ∈ closure (S ×ˢ S) := by rw [closure_prod_eq]; exact ⟨hu, hu'⟩
  have hdist : dist (T.inducedMap.toFiltration3 u) (T.inducedMap.toFiltration3 u') = dist u u' :=
    Set.EqOn.closure (f := fun x : W.M.F × W.M.F => dist (T.inducedMap.toFiltration3 x.1) (T.inducedMap.toFiltration3 x.2)) (g := fun x => dist x.1 x.2) hS
      (by have := T.inducedMap.lipschitz_one_transfer.continuous; fun_prop) continuous_dist hmem
  have hip : pairing2 (T.inducedMap.toFiltration3 u) (T.inducedMap.toFiltration3 u') = pairing2 u u' := by
    have e := dist_sq_eq_norm_sq_sub_inner (T.inducedMap.toFiltration3 u) (T.inducedMap.toFiltration3 u')
    have e' := dist_sq_eq_norm_sq_sub_inner u u'
    rw [hdist, T.inducedMap.normOf_transfer, T.inducedMap.normOf_transfer] at e
    linarith
  exact ⟨hdist, T.inducedMap.transfer_add_of_inner_eq hip, hip⟩

theorem to_filtration_frobenius_lift {g : LinearGroup p j} {u : ℕ → W.M.F} (hu : ∀ i, u i ∈ eventualGramLiftClosure G g) (N : ℕ) :
    T.inducedMap.toFiltration3 (prefixBarycenter u N) = prefixBarycenter (fun i => T.inducedMap.toFiltration3 (u i)) N :=
  map_barycenter_of_isometry_on ((growth_matching_closure_flat_and_closed h hG g).1.closed_convex_nonempty isClosed_closure) (fun _ hx _ hy => (to_filtration_dist_add_gram h hG T hx hy).1) hu N

theorem map_fibre_interp {g : LinearGroup p j} (C : Finset (OnePoint (ZMod p))) {β : OnePoint (ZMod p) → ℕ →₀ ℝ}
    {z : OnePoint (ZMod p) → W.M.F} (hz : ∀ v ∈ C, IsEventualGramLift G g (β v) (z v)) (s) :
    T.inducedMap.toFiltration3 (fibreInterp p C z s) = fibreInterp p C (fun v => T.inducedMap.toFiltration3 (z v)) s := by
  refine T.bot C z s ?_
  have hEventuallyGramEq : ∀ᶠ d in atTop, ∀ v ∈ C, pairing2 (initialLiftSum G d) (z v) = ((β v).sum fun _ b => b) * (j * logWindowWidth η) :=
    (eventually_all_finset C).2 fun v hWitness => eventually_gram_eq_of_matches_growth h hG (hz v hWitness)
  filter_upwards [hEventuallyGramEq, eventually_gram_eq_of_matches_growth h hG (IsEventualGramLift.eval2 h hG C hz s)] with d e e'
  rw [e', Finset.sum_congr rfl e, ← Finset.sum_mul, Finsupp.sum_finsetSum_index (fun _ => rfl) fun _ _ _ => rfl]

end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
