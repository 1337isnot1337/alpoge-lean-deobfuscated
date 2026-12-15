/- Reading edition
Defines sums of weighted coordinates at two projective points and identifies their squared
distance with half the integrated squared difference of the corresponding profile
differences.
-/

module

public import P.PrimeCoordinates.B.BoundedProfilesAndIntegralRealizations
public import P.PrimeCoordinates.P.ProjectiveMixedBoxRigidity

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace EquivariantFiltrationPair ProjectiveComparison
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
theorem BoundedProfile.profile_mem_lp_two (γ : BoundedProfile (p := p)) {m : Measure ℝ} [IsFiniteMeasure m] (h : m (Set.Ico 1 (p : ℝ))ᶜ = 0) :
    MemLp (fun μ => (γ.1 μ : ℝ)) 2 m := by
  obtain ⟨C, hC⟩ := γ.2.2
  refine MemLp.of_bound γ.2.1.coe_nnreal_real.aestronglyMeasurable C (mem_of_superset h fun μ hμ => ?_)
  simpa using hC ⟨μ, hμ, rfl⟩

variable {M : FiniteRankModel.{0} K} {a : GroupAction2 (finitaryGL p) M}
theorem EquivariantFiltrationPair.Compatible3.dist_coordinate_sq_eq_half {X Y : EquivariantFiltrationPair a} (h : Compatible3 X Y) (s) :
    dist (X.coordinateSetoid s) (Y.coordinateSetoid s) ^ 2 = dist (X.f 0) (Y.f 0) ^ 2 / 2 := by
  rw [dist_sq_eq_norm_sq_sub_inner, dist_sq_eq_norm_sq_sub_inner, coordinate_norm_sq_of_orthogonal, coordinate_norm_sq_of_orthogonal, h.gram_coordinate_same]
  ring

namespace ProfileRealization
variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] {X : EquivariantFiltrationPair a} (B : ProfileRealization X)
def profilePair (γ γ' : BoundedProfile (p := p)) (s t : OnePoint (ZMod p)) : M.F := (B.weight3 γ).coordinateSetoid s ⊞₂ (B.weight3 γ').coordinateSetoid t
variable {s t u : OnePoint (ZMod p)}
theorem coordinate_weight_add (γ δ : BoundedProfile) (s) : (B.weight3 (γ.add δ)).coordinateSetoid s = (B.weight3 γ).coordinateSetoid s ⊞₂ (B.weight3 δ).coordinateSetoid s :=
  (B.add γ δ _ fun _ => rfl).coordinateSetoid s
theorem smul_projective_coordinate (c : ℝ≥0) (γ : BoundedProfile) (s) : (B.weight3 (γ.smul c)).coordinateSetoid s = c • (B.weight3 γ).coordinateSetoid s := by
  rw [(B.smul c γ _ fun _ => rfl).coordinateSetoid, EquivariantFiltrationPair.smul_projective_coordinate]
theorem profile_pair_zero_right (γ : BoundedProfile) (s t) : B.profilePair γ (.const 0) s t = (B.weight3 γ).coordinateSetoid s := by
  rw [profilePair, (B.realize_const_eqv_smul 0).coordinateSetoid, EquivariantFiltrationPair.smul_projective_coordinate, MetricCone.zero_smul2, box_zero]
theorem profile_pair_swap (γ γ' : BoundedProfile) (s t) : B.profilePair γ' γ s t = B.profilePair γ γ' t s := box_comm _ _
theorem profile_pair_smul (c : ℝ≥0) (γ γ' : BoundedProfile) (s t) : B.profilePair (γ.smul c) (γ'.smul c) s t = c • B.profilePair γ γ' s t := by
  rw [profilePair, smul_projective_coordinate, smul_projective_coordinate, ← smul_box, profilePair]
theorem profile_pair_add (h : s ≠ t) (γ γ' δ δ' : BoundedProfile) :
    B.profilePair (γ.add δ) (γ'.add δ') s t = B.profilePair γ γ' s t ⊞₂ B.profilePair δ δ' s t := by
  rw [profilePair, coordinate_weight_add, coordinate_weight_add, Orthogonal2.box_box_comm2 ((B.weight3 δ).opposite_projective_midpoints h) ((B.weight3 δ').opposite_projective_midpoints h.symm)
    (orthogonal_of_distinct_coordinates (B.realizations_compatible _ _) h) (orthogonal_projective_pair_right (B.realizations_compatible _ _) h) (orthogonal_projective_pair_right (B.realizations_compatible _ _) h.symm)
    (orthogonal_of_distinct_coordinates (B.realizations_compatible _ _) h.symm) (orthogonal_projective_pair_right (B.realizations_compatible _ _) h.symm), profilePair, profilePair]
private theorem profile_pair_cancel_second (h : s ≠ t) (γ γ' δ' : BoundedProfile) :
    B.profilePair γ γ' s t ⊞₂ ((B.weight3 δ').coordinateSetoid s ⊞₂ (B.weight3 γ').coordinateSetoid s) = (B.weight3 (γ.add δ')).coordinateSetoid s := by
  rw [profilePair, coordinate_weight_add, Orthogonal2.box_box_cancel_opposite ((B.weight3 γ').opposite_projective_midpoints h.symm) (orthogonal_projective_pair_right (B.realizations_compatible _ _) h.symm)
    (orthogonal_projective_pair_right (B.realizations_compatible _ _) h.symm)]
theorem dist_profile_pair_sq (h : s ≠ t) (γ γ' δ δ' : BoundedProfile) : dist (B.profilePair γ γ' s t) (B.profilePair δ δ' s t) ^ 2 =
    (∫ μ, ((γ.1 μ - γ'.1 μ : ℝ) - (δ.1 μ - δ'.1 μ : ℝ)) ^ 2 ∂B.m) / 2 := by
  have of_equiv2 := (B.weight3 (δ'.add γ')).opposite_projective_midpoints h
  have par : ∀ η η', Orthogonal2 ((B.weight3 (δ'.add γ')).coordinateSetoid s) ((B.weight3 (δ'.add γ')).coordinateSetoid t) (B.profilePair η η' s t) :=
    fun η η' => Orthogonal2.box of_equiv2 (orthogonal_of_distinct_coordinates (B.realizations_compatible _ _) h) (orthogonal_projective_pair_right (B.realizations_compatible _ _) h)
  rw [← Orthogonal2.dist_box_eq_of_compatible of_equiv2 (par γ γ') (par δ δ'), coordinate_weight_add, B.profile_pair_cancel_second h, box_comm ((B.weight3 δ').coordinateSetoid s),
    B.profile_pair_cancel_second h, (B.realizations_compatible _ _).dist_coordinate_sq_eq_half, (B.dist_sq_eq_integral_shiftOverlap _ _).1]
  congr 2 with μ
  simp only [BoundedProfile.add, NNReal.coe_add]
  ring
theorem dist_profile_pair_lt_of_integral_lt (h : s ≠ t) {m : Measure ℝ} [IsFiniteMeasure m] (hm : m (Set.Ico 1 (p : ℝ))ᶜ = 0) (le : B.m ≤ m)
    {γ γ' δ δ' : BoundedProfile} {ε : ℝ} (hε : 0 < ε)
    (controlled_approx_of_same_point : ∫ μ, ((γ.1 μ - γ'.1 μ : ℝ) - (δ.1 μ - δ'.1 μ : ℝ)) ^ 2 ∂m < ε ^ 2) :
    dist (B.profilePair γ γ' s t) (B.profilePair δ δ' s t) < ε := by
  have mono := integral_mono_measure le (.of_forall fun _ => sq_nonneg _)
    (((γ.profile_mem_lp_two hm).sub (γ'.profile_mem_lp_two hm)).sub ((δ.profile_mem_lp_two hm).sub (δ'.profile_mem_lp_two hm))).integrable_sq
  refine lt_of_pow_lt_pow_left₀ 2 hε.le ?_
  rw [B.dist_profile_pair_sq h]
  exact (div_lt_iff₀ two_pos).2 ((mono.trans_lt controlled_approx_of_same_point).trans (by nlinarith [sq_pos_of_pos hε]))
theorem profile_pair_eq_of_cross_add_eq (h : s ≠ t) {γ γ' δ δ' : BoundedProfile} (e : ∀ μ, γ.1 μ + δ'.1 μ = δ.1 μ + γ'.1 μ) :
    B.profilePair γ γ' s t = B.profilePair δ δ' s t := by
  have zero : ∀ μ, ((γ.1 μ - γ'.1 μ : ℝ) - (δ.1 μ - δ'.1 μ : ℝ)) ^ 2 = 0 := fun μ => by
    have : (γ.1 μ + δ'.1 μ : ℝ) = δ.1 μ + γ'.1 μ := by exact_mod_cast e μ
    exact pow_eq_zero_iff two_ne_zero |>.2 (by linarith)
  have := B.dist_profile_pair_sq h γ γ' δ δ'
  simp only [zero, integral_zero, zero_div] at this
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
theorem profile_pair_add_distinct_seconds (hst : s ≠ t) (hsu : s ≠ u) (htu : t ≠ u) (γ γ' : BoundedProfile) :
    B.profilePair γ γ' s t ⊞₂ B.profilePair γ γ' s u = (2 : ℝ≥0) • (B.weight3 (γ.fourth_supplement_of_torsion_coords γ')).coordinateSetoid s := by
  have diff : ∀ μ, γ.1 μ + (γ'.fourth_supplement_of_torsion_coords γ).1 μ = (γ.fourth_supplement_of_torsion_coords γ').1 μ + γ'.1 μ := fun μ => by
    change γ.1 μ + (γ'.1 μ - γ.1 μ) = γ.1 μ - γ'.1 μ + γ'.1 μ
    rw [add_tsub_eq_max, tsub_add_eq_max]
  have trace_zero_on_real_span : pairing4 (B.weight3 (γ.fourth_supplement_of_torsion_coords γ')) (B.weight3 (γ'.fourth_supplement_of_torsion_coords γ)) = 0 := by
    rw [B.inner_eq_integral_mul]
    refine integral_eq_zero_of_ae (.of_forall fun μ => ?_)
    change ((γ.1 μ - γ'.1 μ : ℝ≥0) : ℝ) * (γ'.1 μ - γ.1 μ : ℝ≥0) = 0
    rcases le_total (γ.1 μ) (γ'.1 μ) with le | le <;> simp [tsub_eq_zero_of_le le]
  have par : Orthogonal2 ((B.weight3 (γ'.fourth_supplement_of_torsion_coords γ)).coordinateSetoid t) ((B.weight3 (γ'.fourth_supplement_of_torsion_coords γ)).coordinateSetoid u) ((B.weight3 (γ.fourth_supplement_of_torsion_coords γ')).coordinateSetoid s) := by
    rw [Orthogonal2, (B.realizations_compatible _ _).gram_coordinate_eq_zero trace_zero_on_real_span, (B.realizations_compatible _ _).gram_coordinate_eq_zero trace_zero_on_real_span, add_zero]
  rw [B.profile_pair_eq_of_cross_add_eq hst diff, B.profile_pair_eq_of_cross_add_eq hsu diff, profilePair, profilePair,
    Orthogonal2.box_box_cancel_opposite ((B.weight3 _).opposite_projective_midpoints htu) par par, ← one_add_one_eq_two, ← smul_box_smul_same, _root_.one_smul]
end ProfileRealization

end AuxiliaryTheory.PrimeCoordinates
