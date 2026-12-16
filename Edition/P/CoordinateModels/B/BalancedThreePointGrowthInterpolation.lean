/- Reading edition
For preservesFirstTwoSpan g and admissible γ, balanced FiltrationConfiguration triples
place supportFiberLimit in growthMatchingClosure G 1 and evaluate O.inducedMap.
-/

module
public import P.CoordinateModels.Z.ZetaEmbeddingsOfLevelLattices
public import P.CoordinateModels.S.SupportFiberLimitCompatibility
public import P.PrimeCoordinates.L.LiftedProjectiveShiftGeometry
public import P.PrimeCoordinates.T.TransvectionsAndRouteSlots
import P.PrimeCoordinates.P.PencilBaseSaturation

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels.ThreePointGrowth
open MetricCone CompleteCATZeroSpace PrimeCoordinates ProjectiveLifts
variable {p : ℕ} [Fact p.Prime]

open Classical in
def zeroOneInfinity2 (p : ℕ) [Fact p.Prime] : Finset (OnePoint (ZMod p)) :=
  {((0 : ZMod p) : OnePoint (ZMod p)), ((1 : ZMod p) : OnePoint (ZMod p)), OnePoint.infty}
open Classical in
def threePointValue {α : Type} (a b c : α) (v : OnePoint (PrimeFieldClosure p)) : α :=
  if v = ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) then a else if v = ((1 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) then b else c

theorem projective_embedding_zero : embed2 (K := PrimeFieldClosure p) p ((0 : ZMod p) : OnePoint (ZMod p)) = ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) :=
  congrArg OnePoint.some (map_zero (algebraMap (ZMod p) (PrimeFieldClosure p)))
theorem primeFieldProjectiveEmbedding_one : embed2 (K := PrimeFieldClosure p) p ((1 : ZMod p) : OnePoint (ZMod p)) = ((1 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) :=
  congrArg OnePoint.some (map_one (algebraMap (ZMod p) (PrimeFieldClosure p)))
theorem threePoints_eq_map_zeroOneInfinity : threePoints p = (zeroOneInfinity2 p).map (embed2 p) := by
  classical
  rw [threePoints, zeroOneInfinity2, Finset.map_insert, Finset.map_insert, Finset.map_singleton, projective_embedding_zero, primeFieldProjectiveEmbedding_one]
  congr
theorem card_zeroOneInfinity : (zeroOneInfinity2 p).card = 3 := by
  classical
  rw [zeroOneInfinity2, Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp), Finset.card_singleton]
theorem sum_threePointValues {α : Type} [AddCommMonoid α] (a b c : α) : ∑ v ∈ threePoints p, threePointValue a b c v = a + b + c := by
  classical
  rw [threePoints, Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton, add_assoc]
  simp [threePointValue]
abbrev standardPencil (j : ℕ) (s : OnePoint (ZMod p)) : CoordSpace p := ProjectiveLifts.generatorPencil (1 : LinearGroup p j) s

variable {W : ResidueClosureModel p} {j : ℕ} {D : WeightedSupportSystem W} {η l : ℝ} {G : LevelFunction W j} [W.IsDense]

def FiltrationConfiguration (O : GrowthActionCompatibility D η l G) (g : LinearGroup p j) (γ : ℝ → ℝ≥0) (w : CoordSpace p × ℝ≥0 × ℝ≥0) (u : W.M.F) : Prop :=
  w.1 ≠ 0 ∧ EventuallyMatchesGrowth G g (Finsupp.single 0 (w.2.1 : ℝ) + Finsupp.single 1 (w.2.2 : ℝ)) u ∧
    O.inducedMap u = O.Z.F γ w.1 ⊞₂ w.2.2 • O.G' (basisImage g 1) ⊞₂ w.2.1 • O.G' (basisImage g 0)

def preservesFirstTwoSpan (g : LinearGroup p j) : Prop := DigitPartitions.SubFamily g {0, 1} = DigitPartitions.SubFamily 1 {0, 1}

variable {O : GrowthActionCompatibility D η l G} (h : PrimeCoordinates.WindowParams p η l) (hG : Good D η l j G) {c : ℝ≥0} {γ : ℝ → ℝ≥0} {q : LevelFunction W (j + 1)}
  {g : LinearGroup p j}
include h hG

theorem filtrationConfiguration_of_lift_first (hq : O.Lift c γ q) (g : LinearGroup p j) : FiltrationConfiguration O g γ (reduceCoeffs (basisImage g 0), c, 0) (q (evenLinearForm (basisImage g 0))) :=
  ⟨SignedCoordinate.reduce_basis_image_ne_zero g 0, by simpa using hq.single_coordinate_condition h hG g 0, by
    rw [hq.map_eval_of_reduction_ne_zero h hG (SignedCoordinate.reduce_basis_image_ne_zero g 0), MetricCone.zero_smul2, box_zero, box_comm]⟩
theorem filtrationConfiguration_of_lift_second (hq : O.Lift c γ q) (g : LinearGroup p j) : FiltrationConfiguration O g γ (reduceCoeffs (basisImage g 1), 0, c) (q (evenLinearForm (basisImage g 1))) :=
  ⟨SignedCoordinate.reduce_basis_image_ne_zero g 1, by simpa using hq.single_coordinate_condition h hG g 1, by
    rw [hq.map_eval_of_reduction_ne_zero h hG (SignedCoordinate.reduce_basis_image_ne_zero g 1), MetricCone.zero_smul2, box_zero, box_comm]⟩

theorem pair_term_eq_of_same_subfamily (hg : preservesFirstTwoSpan g) : V' O g = V' O 1 := by
  rw [V', V', DigitPartitions.generator_pair_eq_graph O h hG g zero_ne_one, DigitPartitions.generator_pair_eq_graph O h hG 1 zero_ne_one, generatorSum_eq_of_span_eq h hG g 1 _ _ hg]
theorem matches_two_weights_iff_standard (hg : preservesFirstTwoSpan g) {u : W.M.F} : EventuallyMatchesGrowth G g (twoCoordinateWeight c) u ↔ EventuallyMatchesGrowth G 1 (twoCoordinateWeight c) u := by
  rw [twoCoordinateWeight, ← DigitPartitions.indicatorWeight_pair zero_ne_one]
  exact ⟨DigitPartitions.matches_growth_of_subFamily_eq h hG hg, DigitPartitions.matches_growth_of_subFamily_eq h hG hg.symm⟩

theorem filtrationConfiguration_of_lift_shifted (hq : O.Lift c γ q) (hg : preservesFirstTwoSpan g) (s) :
    FiltrationConfiguration O g γ (standardPencil j s, c, c) (scaledShiftFamily q (fun E => c • G.up (j + 1) E) 1 s) := by
  obtain ⟨mem, inducedMap⟩ := single_lift_shift_growth_and_image h hG hq 1 s
  have d := generator_pencil_ne_zero (1 : LinearGroup p j) s
  refine ⟨d, (matches_two_weights_iff_standard h hG hg).2 mem, ?_⟩
  rw [inducedMap, ← pair_term_eq_of_same_subfamily h hG hg, (compatibleOppositePairs_of_growth O h hG g).shift (weighted_form_orthogonal_to_pair O h hG g hq.admissible_weight d).1]

def pencilSupportLimit (O : GrowthActionCompatibility D η l G) (γ : ℝ → ℝ≥0) (s : OnePoint (PrimeFieldClosure p)) : O.T.N.F :=
  supportFiberLimit p (threePoints p) (fun v => O.Z.F γ (threePointValue (standardPencil j (0 : ZMod p)) (standardPencil j (1 : ZMod p)) (standardPencil j OnePoint.infty) v)) s

omit h hG [W.IsDense] in
theorem pencilSupportLimit_eq_interpolatedPencil (s : OnePoint (ZMod p)) : pencilSupportLimit O γ (embed2 p s) = interpolatedWeightedPencil O γ 1 (zeroOneInfinity2 p) s := by
  rw [pencilSupportLimit, threePoints_eq_map_zeroOneInfinity, supportFiberLimit_primeField]
  refine projective_op_congr _ s fun v hMem => congrArg _ ?_
  simp only [zeroOneInfinity2, Finset.mem_insert, Finset.mem_singleton] at hMem
  rcases hMem with rfl | rfl | rfl
  · simp [threePointValue, projective_embedding_zero]
  · simp [threePointValue, primeFieldProjectiveEmbedding_one]
  · exact (ite_eq_right (OnePoint.infty_ne_coe _)).trans (ite_eq_right (OnePoint.infty_ne_coe _))

theorem supportFiberLimit_of_balanced_configs (hγ : isAdmissibleWeight p γ) (hg : preservesFirstTwoSpan g) {a₀ a₁ a₂ b₀ b₁ b₂ e : ℝ≥0} {u₀ u₁ u2 : W.M.F}
    (h₀ : FiltrationConfiguration O g γ (standardPencil j (0 : ZMod p), a₀, b₀) u₀) (h₁ : FiltrationConfiguration O g γ (standardPencil j (1 : ZMod p), a₁, b₁) u₁)
    (h₂ : FiltrationConfiguration O g γ (standardPencil j OnePoint.infty, a₂, b₂) u2) (ha : a₀ + a₁ + a₂ = e) (hb : b₀ + b₁ + b₂ = e)
    {s : OnePoint (PrimeFieldClosure p)} (hs : s ∉ threePoints p ∨ ∃ t, embed2 p t = s) :
    supportFiberLimit p (threePoints p) (threePointFun u₀ u₁ u2) s ∈ growthMatchingClosure G 1 ∧
      O.inducedMap (supportFiberLimit p (threePoints p) (threePointFun u₀ u₁ u2) s) = pencilSupportLimit O γ s ⊞₂ e • V' O 1 := by
  have T := compatibleOppositePairs_of_growth O h hG g
  set d : OnePoint (PrimeFieldClosure p) → CoordSpace p := threePointValue (standardPencil j (0 : ZMod p)) (standardPencil j (1 : ZMod p)) (standardPencil j OnePoint.infty)
  have all : ∀ v, FiltrationConfiguration O g γ (d v, threePointValue a₀ a₁ a₂ v, threePointValue b₀ b₁ b₂ v) (threePointFun u₀ u₁ u2 v) := fun v => by
    simp only [d, threePointValue, threePointFun]
    split_ifs <;> assumption
  have mem := fun v (_ : v ∈ threePoints p) => (all v).2.1
  have hPointwise := fun v => weighted_form_orthogonal_to_pair O h hG g hγ (all v).1
  constructor
  · have := supportFiberLimit_matches_growth h hG mem s
    rw [Finset.sum_add_distrib, ← Finsupp.single_finsetSum, ← Finsupp.single_finsetSum, ← NNReal.coe_sum,
      ← NNReal.coe_sum, sum_threePointValues, sum_threePointValues, ha, hb] at this
    exact EventuallyMatchesGrowth.mem_growth_matching_closure ((matches_two_weights_iff_standard h hG hg).1 this)
  have bot : O.inducedMap (supportFiberLimit p (threePoints p) (threePointFun u₀ u₁ u2) s) =
      supportFiberLimit p (threePoints p) (fun v => O.inducedMap (threePointFun u₀ u₁ u2 v)) s := by
    rw [threePoints_eq_map_zeroOneInfinity] at mem hs ⊢
    rcases hs with hs | ⟨t, rfl⟩
    exacts [graph_supportFiberLimit_off_support h hG O card_zeroOneInfinity.ge mem hs, graph_supportFiberLimit_primeField h hG O mem t]
  rw [bot, supportFiberLimit_congr p _ _ _ s fun v _ => (all v).2.2,
    supportFiberLimit_add_smul T.first_join_eq_zero fun v _ => MetricCone.PairingSumZero.box T.first_join_eq_zero (hPointwise v).1 (T.keep.smul _),
    supportFiberLimit_add_smul T.second_opposite fun v _ => (hPointwise v).2, sum_threePointValues, sum_threePointValues, ha, hb, ← pair_term_eq_of_same_subfamily h hG hg,
    ← T.shift (supportFiberLimit_orthogonal T.first_join_eq_zero (fun v _ => (hPointwise v).1) s)]
  rfl

end AuxiliaryTheory.CoordinateModels.ThreePointGrowth
