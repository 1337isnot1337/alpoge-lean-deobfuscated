/- Reading edition
Defines the three-point set {0,1,∞}, selectors on the projective line and standard
pencils, proving cardinality and embedding facts and combining compatible lifts into a
pencil support limit identity.
-/

module
public import P.CoordinateModels.Z.ZetaEmbeddingsOfLevelLatticesPart3
public import P.CoordinateModels.S.SupportFiberLimitInvariancePart2
public import P.PrimeCoordinates.G.GeneratorPencilShiftedFamiliesPart2
public import P.PrimeCoordinates.S.ShearSwapAndRouteSlotsPart2
import P.PrimeCoordinates.B.BaseChangeForPencilMatricesPart2

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels.WindowEstimates
open MetricCone CompleteCATZeroSpace PrimeCoordinates ProjectiveGram
variable {p : ℕ} [Fact p.Prime]

open Classical in
def zeroOneInfinity2 (p : ℕ) [Fact p.Prime] : Finset (OnePoint (ZMod p)) :=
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

private theorem prime_field_projective_embedding_infty2 : embed2 (K := PrimeFieldClosure p) p OnePoint.infty = OnePoint.infty := rfl

theorem threePoints_eq_map_zeroOneInfinity : threePoints p = (zeroOneInfinity2 p).map (embed2 p) := by
  ext v; simp [threePoints, zeroOneInfinity2, projective_embedding_zero, primeFieldProjectiveEmbedding_one, prime_field_projective_embedding_infty2, eq_comm]

theorem card_zeroOneInfinity : (zeroOneInfinity2 p).card = 3 := by simp [zeroOneInfinity2]

theorem sum_threePointValues {α : Type} [AddCommMonoid α] (a b c : α) :
    ∑ v ∈ threePoints p, representativeOrZero a b c v = a + b + c := by
  simp [threePoints, representativeOrZero, Finset.sum_insert, add_assoc]

abbrev standardPencil (j : ℕ) (s : OnePoint (ZMod p)) : CoordSpace p := ProjectiveGram.generatorPencil (1 : LinearGroup p j) s

variable {W : ResidueClosureModel p} {j : ℕ} {D : WeightedSupportSystem W} {η l : ℝ} {G : LevelFunction W j} [W.IsDense]

def ThreePointData (O : GrowthActionCompatibility D η l G) (g : LinearGroup p j) (γ : ℝ → ℝ≥0) (w : CoordSpace p × ℝ≥0 × ℝ≥0) (u : W.M.F) :
    Prop :=
  w.1 ≠ 0 ∧ EventuallyMatchesGrowth G g (Finsupp.single 0 (w.2.1 : ℝ) + Finsupp.single 1 (w.2.2 : ℝ)) u ∧
    O.inducedMap u = O.Z.F γ w.1 ⊞₂ w.2.2 • O.G' (survives g 1) ⊞₂ w.2.1 • O.G' (survives g 0)

def preservesFirstTwoSpan (g : LinearGroup p j) : Prop := DigitPartitions.SubFamily g {0, 1} = DigitPartitions.SubFamily 1 {0, 1}

variable {O : GrowthActionCompatibility D η l G} (h : PrimeCoordinates.WindowParameterBounds p η l) (hG : Good D η l j G) {c : ℝ≥0}
  {γ : ℝ → ℝ≥0} {q : LevelFunction W (j + 1)} {g : LinearGroup p j}
include h hG

theorem cycleLabelStep_first (hq : O.Lift c γ q) (g : LinearGroup p j) :
    ThreePointData O g γ (reduceCoeffs (survives g 0), c, 0) (q (evenLinearForm (survives g 0))) := by
  refine ⟨DigitPartitions.reduce_basis_image_ne_zero g 0, by simpa using hq.single_coordinate_condition h hG g 0, ?_⟩
  rw [hq.map_eval_of_reduction_ne_zero h hG (DigitPartitions.reduce_basis_image_ne_zero g 0), MetricCone.zero_smul2, box_zero, box_comm]

theorem cycleLabelStep_second (hq : O.Lift c γ q) (g : LinearGroup p j) :
    ThreePointData O g γ (reduceCoeffs (survives g 1), 0, c) (q (evenLinearForm (survives g 1))) := by
  refine ⟨DigitPartitions.reduce_basis_image_ne_zero g 1, by simpa using hq.single_coordinate_condition h hG g 1, ?_⟩
  rw [hq.map_eval_of_reduction_ne_zero h hG (DigitPartitions.reduce_basis_image_ne_zero g 1), MetricCone.zero_smul2, box_zero, box_comm]

theorem pair_term_eq_of_same_subfamily (hg : preservesFirstTwoSpan g) : V' O g = V' O 1 := by
  rw [V', V', DigitPartitions.generator_pair_eq_graph O h hG g zero_ne_one, DigitPartitions.generator_pair_eq_graph O h hG 1 zero_ne_one,
    generatorSum_eq_of_span_eq h hG g 1 _ _ hg]

theorem matches_two_weights_iff_standard (hg : preservesFirstTwoSpan g) {u : W.M.F} : EventuallyMatchesGrowth G g (twoCoordinateWeight c) u ↔ EventuallyMatchesGrowth G 1 (twoCoordinateWeight c) u := by
  rw [twoCoordinateWeight, ← DigitPartitions.indicatorWeight_pair zero_ne_one]
  exact ⟨DigitPartitions.matches_growth_of_subFamily_eq h hG hg, DigitPartitions.matches_growth_of_subFamily_eq h hG hg.symm⟩

theorem cycleLabelStep_shifted (hq : O.Lift c γ q) (hg : preservesFirstTwoSpan g) (s) :
    ThreePointData O g γ (standardPencil j s, c, c) (scaledShiftFamily q (fun E => c • G.up (j + 1) E) 1 s) := by
  obtain ⟨mem, inducedMap⟩ := matches_growth_and_graph_smul_up h hG hq 1 s
  refine ⟨generator_pencil_ne_zero 1 s, (matches_two_weights_iff_standard h hG hg).2 mem, ?_⟩
  rw [inducedMap, ← pair_term_eq_of_same_subfamily h hG hg]
  exact (eq_zero_of_zsmul_eq_zero O h hG g).shift (weighted_form_orthogonal_to_pair O h hG g hq.weight3 (generator_pencil_ne_zero 1 s)).1 c

def pencilSupportLimit (O : GrowthActionCompatibility D η l G) (γ : ℝ → ℝ≥0) (s : OnePoint (PrimeFieldClosure p)) : O.T.N.F :=
  supportFiberLimit p (threePoints p)
    (fun v => O.Z.F γ (representativeOrZero (standardPencil j (0 : ZMod p)) (standardPencil j (1 : ZMod p)) (standardPencil j OnePoint.infty) v)) s

omit h hG [W.IsDense] in
theorem pencilSupportLimit_eq_ratIndicator (s : OnePoint (ZMod p)) : pencilSupportLimit O γ (embed2 p s) = ratIndicator O γ 1 (zeroOneInfinity2 p) s := by
  rw [pencilSupportLimit, threePoints_eq_map_zeroOneInfinity, supportFiberLimit_primeField]
  refine projective_op_congr _ s fun v hWitness => ?_
  simp only [zeroOneInfinity2, Finset.mem_insert, Finset.mem_singleton] at hWitness
  rcases hWitness with rfl | rfl | rfl <;> simp [representativeOrZero, projective_embedding_zero, primeFieldProjectiveEmbedding_one, prime_field_projective_embedding_infty2]

theorem saturated_of_lift_base (hγ : isAdmissibleWeight p γ) (hg : preservesFirstTwoSpan g) {a₀ a₁ a₂ b₀ b₁ b₂ e : ℝ≥0} {u₀ u₁ secondVolume : W.M.F}
    (h₀ : ThreePointData O g γ (standardPencil j (0 : ZMod p), a₀, b₀) u₀) (h₁ : ThreePointData O g γ (standardPencil j (1 : ZMod p), a₁, b₁) u₁)
    (h₂ : ThreePointData O g γ (standardPencil j OnePoint.infty, a₂, b₂) secondVolume) (ha : a₀ + a₁ + a₂ = e)
    (hb : b₀ + b₁ + b₂ = e)
    {s : OnePoint (PrimeFieldClosure p)} (hs : s ∉ threePoints p ∨ ∃ t, embed2 p t = s) :
    supportFiberLimit p (threePoints p) (threePointFun u₀ u₁ secondVolume) s ∈ growthMatchingClosure G 1 ∧
      O.inducedMap (supportFiberLimit p (threePoints p) (threePointFun u₀ u₁ secondVolume) s) = pencilSupportLimit O γ s ⊞₂ e • V' O 1 := by
  have T := eq_zero_of_zsmul_eq_zero O h hG g
  have hThreePoints : ∀ v ∈ threePoints p, ThreePointData O g γ (representativeOrZero (standardPencil j (0 : ZMod p)) (standardPencil j (1 : ZMod p))
      (standardPencil j OnePoint.infty) v, representativeOrZero a₀ a₁ a₂ v, representativeOrZero b₀ b₁ b₂ v) (threePointFun u₀ u₁ secondVolume v) := by
    simp only [threePoints, Finset.mem_insert, Finset.mem_singleton]
    rintro v (rfl | rfl | rfl) <;> simpa [representativeOrZero, threePointFun]
  have hPointwise := fun v hWitness => weighted_form_orthogonal_to_pair O h hG g hγ (hThreePoints v hWitness).1
  have hz : ∀ v ∈ threePoints p, EventuallyMatchesGrowth G g (Finsupp.single 0 ((representativeOrZero a₀ a₁ a₂ v : ℝ≥0) : ℝ) +
      Finsupp.single 1 ((representativeOrZero b₀ b₁ b₂ v : ℝ≥0) : ℝ)) (threePointFun u₀ u₁ secondVolume v) :=
    fun v hWitness => (hThreePoints v hWitness).2.1
  have sum := supportFiberLimit_matches_growth h hG hz s
  rw [Finset.sum_add_distrib, ← Finsupp.single_finsetSum, ← Finsupp.single_finsetSum,
    ← NNReal.coe_sum, ← NNReal.coe_sum, sum_threePointValues, sum_threePointValues, ha, hb] at sum
  refine ⟨EventuallyMatchesGrowth.mem_growth_matching_closure ((matches_two_weights_iff_standard h hG hg).1 sum), ?_⟩
  rw [threePoints_eq_map_zeroOneInfinity] at hz hs
  rw [threePoints_eq_map_zeroOneInfinity,
    hs.elim (graph_supportFiberLimit_off_support h hG O card_zeroOneInfinity.ge hz) fun ⟨t, e⟩ => e ▸ graph_supportFiberLimit_primeField h hG O hz t,
    ← threePoints_eq_map_zeroOneInfinity, supportFiberLimit_congr p _ _ _ _ fun v hWitness => (hThreePoints v hWitness).2.2,
    support_fiber_limit_add T.firstOpposite (fun v hWitness => .box T.firstOpposite (hPointwise v hWitness).1 (T.keep.smul _)),
    support_fiber_limit_add T.second_opposite (fun v hWitness => (hPointwise v hWitness).2), sum_threePointValues, sum_threePointValues, ha, hb, ← pair_term_eq_of_same_subfamily h hG hg]
  exact (T.shift (supportFiberLimit_orthogonal T.firstOpposite (fun v hWitness => (hPointwise v hWitness).1) s) e).symm

end AuxiliaryTheory.CoordinateModels.WindowEstimates
