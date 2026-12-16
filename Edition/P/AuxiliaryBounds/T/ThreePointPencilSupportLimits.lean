/- Reading edition
Relates the points 0, 1, ∞ over ZMod p and its closure, defines cycle labelling steps and
pencil support limits, and shows three labelled points assemble into a supported limit
with total weight e.
-/

module
public import P.AuxiliaryBounds.G.GaussianTorusOrbitModels
public import P.AuxiliaryBounds.S.SupportFiberLimitAlgebra
public import P.AuxiliaryBounds.P.PencilShiftGrowthAndNormIdentities
public import P.AuxiliaryBounds.S.ShearSwapGeneratorsAndRouteSlots
import P.AuxiliaryBounds.D.DigitPartitionBaseConfiguration

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.CoordinateModels.WindowEstimates
open _root_.AuxiliaryTheory
open MetricCone CompleteCATZeroSpace PrimeCoordinates Pigeonhole2
variable {p : ℕ} [Fact p.Prime]

open Classical in
def primeFieldThreePoints (p : ℕ) [Fact p.Prime] : Finset (OnePoint (ZMod p)) :=
  {((0 : ZMod p) : OnePoint (ZMod p)), ((1 : ZMod p) : OnePoint (ZMod p)), OnePoint.infty}
open Classical in
def representativeOrZero {α : Type} (a b c : α) (v : OnePoint (PrimeFieldClosure p)) : α :=
  if v = ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) then a
  else if v = ((1 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) then b else c

theorem projective_embedding_zero :
    embed2 (K := PrimeFieldClosure p) p ((0 : ZMod p) : OnePoint (ZMod p)) = ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) :=
  congrArg Option.some (map_zero _)

theorem primeFieldProjectiveEmbedding_one :
    embed2 (K := PrimeFieldClosure p) p ((1 : ZMod p) : OnePoint (ZMod p)) = ((1 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) :=
  congrArg Option.some (map_one _)

private theorem prime_field_projective_embedding_infty : embed2 (K := PrimeFieldClosure p) p OnePoint.infty = OnePoint.infty := rfl

theorem three_points_eq_map_prime_field : threePoints p = (primeFieldThreePoints p).map (embed2 p) := by
  ext v; simp [threePoints, primeFieldThreePoints, projective_embedding_zero, primeFieldProjectiveEmbedding_one, prime_field_projective_embedding_infty, eq_comm]

theorem card_prime_field_three_points : (primeFieldThreePoints p).card = 3 := by simp [primeFieldThreePoints]

theorem sum_representative_or_zero_three_points {α : Type} [AddCommMonoid α] (a b c : α) :
    ∑ v ∈ threePoints p, representativeOrZero a b c v = a + b + c := by
  simp [threePoints, representativeOrZero, Finset.sum_insert, add_assoc]

abbrev unitGeneratorPencil (j : ℕ) (s : OnePoint (ZMod p)) : CoordSpace p := Pigeonhole2.generatorPencil (1 : LinearGroup p j) s

variable {W : ResidueClosureModel p} {j : ℕ} {D : WeightedSupportData W} {η l : ℝ} {G : DigitFamily W j} [W.IsDense]

def ThreePointData (O : GrowthLiftData D η l G) (g : LinearGroup p j) (γ : ℝ → ℝ≥0) (w : CoordSpace p × ℝ≥0 × ℝ≥0) (u : W.M.F) :
    Prop :=
  w.1 ≠ 0 ∧ IsEventualGramLift G g (Finsupp.single 0 (w.2.1 : ℝ) + Finsupp.single 1 (w.2.2 : ℝ)) u ∧
    O.inducedMap u = O.Z.F γ w.1 ⊞₂ w.2.2 • O.G' (basisImage g 1) ⊞₂ w.2.1 • O.G' (basisImage g 0)

def preservesFirstTwoSpan (g : LinearGroup p j) : Prop := DigitPartitions.SubFamily g {0, 1} = DigitPartitions.SubFamily 1 {0, 1}

variable {O : GrowthLiftData D η l G} (h : PrimeCoordinates.WindowBounds p η l) (hG : Good D η l j G) {c : ℝ≥0}
  {γ : ℝ → ℝ≥0} {q : DigitFamily W (j + 1)} {g : LinearGroup p j}
include h hG

theorem cycle_label_step_even_form_zero (hq : O.Lift c γ q) (g : LinearGroup p j) :
    ThreePointData O g γ (reduceCoeffs (basisImage g 0), c, 0) (q (evenForm (basisImage g 0))) := by
  refine ⟨DigitPartitions.reduce_coeffs_survives_ne_zero g 0, by simpa using hq.eventually_matches_growth_apply h hG g 0, ?_⟩
  rw [hq.map_apply_even_linear_form h hG (DigitPartitions.reduce_coeffs_survives_ne_zero g 0), MetricCone.zero_smul2, box_zero, box_comm]

theorem cycle_label_step_even_form_one (hq : O.Lift c γ q) (g : LinearGroup p j) :
    ThreePointData O g γ (reduceCoeffs (basisImage g 1), 0, c) (q (evenForm (basisImage g 1))) := by
  refine ⟨DigitPartitions.reduce_coeffs_survives_ne_zero g 1, by simpa using hq.eventually_matches_growth_apply h hG g 1, ?_⟩
  rw [hq.map_apply_even_linear_form h hG (DigitPartitions.reduce_coeffs_survives_ne_zero g 1), MetricCone.zero_smul2, box_zero, box_comm]

theorem V_eq_one_of_plane_curve_height_bound (hg : preservesFirstTwoSpan g) : V' O g = V' O 1 := by
  rw [V', V', DigitPartitions.box_sum_eq_graph_subgroup_pair O h hG g zero_ne_one, DigitPartitions.box_sum_eq_graph_subgroup_pair O h hG 1 zero_ne_one,
    transformed_growth_sum_eq_of_span_eq h hG g 1 _ _ hg]

theorem matches_two_coordinate_growth_iff_one (hg : preservesFirstTwoSpan g) {u : W.M.F} : IsEventualGramLift G g (twoCoordinateWeight c) u ↔ IsEventualGramLift G 1 (twoCoordinateWeight c) u := by
  rw [twoCoordinateWeight, ← DigitPartitions.constant_weight_pair zero_ne_one]
  exact ⟨DigitPartitions.eventually_matches_growth_of_subfamily_eq h hG hg, DigitPartitions.eventually_matches_growth_of_subfamily_eq h hG hg.symm⟩

theorem cycle_label_step_scaled_shift_family (hq : O.Lift c γ q) (hg : preservesFirstTwoSpan g) (s) :
    ThreePointData O g γ (unitGeneratorPencil j s, c, c) (generatorShiftedStep q (fun E => c • G.up (j + 1) E) 1 s) := by
  obtain ⟨mem, inducedMap⟩ := shifted_step_up_growth_and_graph h hG hq 1 s
  refine ⟨generator_pencil_ne_zero 1 s, (matches_two_coordinate_growth_iff_one h hG hg).2 mem, ?_⟩
  rw [inducedMap, ← V_eq_one_of_plane_curve_height_bound h hG hg]
  exact (eq_zero_of_zsmul_eq_zero O h hG g).shift (admissible_image_is_fiber_stable O h hG g hq.weight3 (generator_pencil_ne_zero 1 s)).1 c

def threePointFiberLimit (O : GrowthLiftData D η l G) (γ : ℝ → ℝ≥0) (s : OnePoint (PrimeFieldClosure p)) : O.T.N.F :=
  supportFiberLimit p (threePoints p)
    (fun v => O.Z.F γ (representativeOrZero (unitGeneratorPencil j (0 : ZMod p)) (unitGeneratorPencil j (1 : ZMod p)) (unitGeneratorPencil j OnePoint.infty) v)) s

omit h hG [W.IsDense] in
theorem three_point_fiber_limit_embedding (s : OnePoint (ZMod p)) : threePointFiberLimit O γ (embed2 p s) = ratIndicator O γ 1 (primeFieldThreePoints p) s := by
  rw [threePointFiberLimit, three_points_eq_map_prime_field, support_fiber_limit_map_eq_fibre_interp]
  refine projective_op_congr _ s fun v hWitness => ?_
  simp only [primeFieldThreePoints, Finset.mem_insert, Finset.mem_singleton] at hWitness
  rcases hWitness with rfl | rfl | rfl <;> simp [representativeOrZero, projective_embedding_zero, primeFieldProjectiveEmbedding_one, prime_field_projective_embedding_infty]

theorem saturated_of_lift_base (hγ : isAdmissibleWeight p γ) (hg : preservesFirstTwoSpan g) {a₀ a₁ a₂ b₀ b₁ b₂ e : ℝ≥0} {u₀ u₁ secondVolume : W.M.F}
    (h₀ : ThreePointData O g γ (unitGeneratorPencil j (0 : ZMod p), a₀, b₀) u₀) (h₁ : ThreePointData O g γ (unitGeneratorPencil j (1 : ZMod p), a₁, b₁) u₁)
    (h₂ : ThreePointData O g γ (unitGeneratorPencil j OnePoint.infty, a₂, b₂) secondVolume) (ha : a₀ + a₁ + a₂ = e)
    (hb : b₀ + b₁ + b₂ = e)
    {s : OnePoint (PrimeFieldClosure p)} (hs : s ∉ threePoints p ∨ ∃ t, embed2 p t = s) :
    supportFiberLimit p (threePoints p) (threePointCase u₀ u₁ secondVolume) s ∈ eventualGramLiftClosure G 1 ∧
      O.inducedMap (supportFiberLimit p (threePoints p) (threePointCase u₀ u₁ secondVolume) s) = threePointFiberLimit O γ s ⊞₂ e • V' O 1 := by
  have T := eq_zero_of_zsmul_eq_zero O h hG g
  have hThreePoints : ∀ v ∈ threePoints p, ThreePointData O g γ (representativeOrZero (unitGeneratorPencil j (0 : ZMod p)) (unitGeneratorPencil j (1 : ZMod p))
      (unitGeneratorPencil j OnePoint.infty) v, representativeOrZero a₀ a₁ a₂ v, representativeOrZero b₀ b₁ b₂ v) (threePointCase u₀ u₁ secondVolume v) := by
    simp only [threePoints, Finset.mem_insert, Finset.mem_singleton]
    rintro v (rfl | rfl | rfl) <;> simpa [representativeOrZero, threePointCase]
  have hPointwise := fun v hWitness => admissible_image_is_fiber_stable O h hG g hγ (hThreePoints v hWitness).1
  have hz : ∀ v ∈ threePoints p, IsEventualGramLift G g (Finsupp.single 0 ((representativeOrZero a₀ a₁ a₂ v : ℝ≥0) : ℝ) +
      Finsupp.single 1 ((representativeOrZero b₀ b₁ b₂ v : ℝ≥0) : ℝ)) (threePointCase u₀ u₁ secondVolume v) :=
    fun v hWitness => (hThreePoints v hWitness).2.1
  have sum := eventually_matches_growth_support_fiber_limit h hG hz s
  rw [Finset.sum_add_distrib, ← Finsupp.single_finsetSum, ← Finsupp.single_finsetSum,
    ← NNReal.coe_sum, ← NNReal.coe_sum, sum_representative_or_zero_three_points, sum_representative_or_zero_three_points, ha, hb] at sum
  refine ⟨IsEventualGramLift.mem_growth_matching_closure ((matches_two_coordinate_growth_iff_one h hG hg).1 sum), ?_⟩
  rw [three_points_eq_map_prime_field] at hz hs
  rw [three_points_eq_map_prime_field,
    hs.elim (graph_subgroup_support_fiber_limit_off_map h hG O card_prime_field_three_points.ge hz) fun ⟨t, e⟩ => e ▸ graph_subgroup_support_fiber_limit_embedding h hG O hz t,
    ← three_points_eq_map_prime_field, supportFiberLimit_congr p _ _ _ _ fun v hWitness => (hThreePoints v hWitness).2.2,
    support_fiber_limit_add T.firstOpposite (fun v hWitness => .box T.firstOpposite (hPointwise v hWitness).1 (T.keep.smul _)),
    support_fiber_limit_add T.second_opposite (fun v hWitness => (hPointwise v hWitness).2), sum_representative_or_zero_three_points, sum_representative_or_zero_three_points, ha, hb, ← V_eq_one_of_plane_curve_height_bound h hG hg]
  exact (T.shift (orthogonal_support_fiber_limit T.firstOpposite (fun v hWitness => (hPointwise v hWitness).1) s) e).symm

end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.CoordinateModels.WindowEstimates
