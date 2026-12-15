/- Reading edition
Defines low and corrected lifts of coordinate subspaces and derives distance,
orthogonality, and box identities from intersections, joins, and complementary
decompositions.
-/

module

public import P.PrimeCoordinates.F.FiniteCoordinateLiftGeometry
public import P.PrimeCoordinates.M.MatrixDimensionInvariantProfiles

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.FiltrationProfiles
open MetricCone CompleteCATZeroSpace Module
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {j : ℕ} {G : LevelFunction W j} (T : EquivariantAsymptoticLimit (evenCoordinateAction W j) (truncatedSum G))

def lowLift (ExpansionTermIndex : Submodule (ZMod p) (CoordSpace p)) : T.N.F := T.low (subspaceLiftSum G ExpansionTermIndex)
def mappedLift (d₀ : ℕ) (ExpansionTermIndex : Submodule (ZMod p) (CoordSpace p)) : T.N.F := T.inducedMap.toFiltration3 (subspaceLiftSum G ExpansionTermIndex d₀)
def mappedCorrection (D : WeightedSupportSystem W) (η l : ℝ) (d₀ : ℕ) : T.N.F := T.inducedMap.toFiltration3 (correctionSum D η l (1 : LinearGroup p j) d₀)

variable [W.IsDense] {D : WeightedSupportSystem W} {η l : ℝ} (h : Orthogonal2 p η l) (hG : Good D η l j G)
  {ExpansionTermIndex subspace : Submodule (ZMod p) (CoordSpace p)} {d₀ : ℕ}
include h hG

private theorem mapped_opposite_and_cancellation (d₀ : ℕ) : Filtration2.IsOpposite (mappedLift T d₀ (firstCoordsSubmodule p d₀)) (mappedCorrection T D η l d₀) ∧
    (∀ u, Filtration2.CancelsOnSteps (fullLiftSum G d₀) (correctionSum D η l (1 : LinearGroup p j) d₀) u →
      Filtration2.CancelsOnSteps (mappedLift T d₀ (firstCoordsSubmodule p d₀)) (mappedCorrection T D η l d₀) (T.inducedMap.toFiltration3 u)) ∧
    ∀ x, IsAdmissibleExtension (truncatedSum G) x → (∀ᶠ d in atTop, Filtration2.CancelsOnSteps (fullLiftSum G d₀) (correctionSum D η l (1 : LinearGroup p j) d₀) (x d)) →
      Filtration2.CancelsOnSteps (mappedLift T d₀ (firstCoordsSubmodule p d₀)) (mappedCorrection T D η l d₀) (T.low x) :=
  T.transfer_opposite_and_cancellation (lift_opposite_polar_supported_cancels h hG (supportedOn_one d₀)).1 ((eventually_ge_atTop d₀).mono fun _ hd =>
    submoduleValue_bot h hG ▸ cancelsAt_f_of_compatible h hG bot_le hd)
theorem opposite_mapped_full_correction (d₀ : ℕ) : Filtration2.IsOpposite (mappedLift T d₀ (firstCoordsSubmodule p d₀)) (mappedCorrection T D η l d₀) := (mapped_opposite_and_cancellation T h hG d₀).1
theorem cancelsOnSteps_mappedLift (hB : ExpansionTermIndex ≤ firstCoordsSubmodule p d₀) : Filtration2.CancelsOnSteps (mappedLift T d₀ (firstCoordsSubmodule p d₀)) (mappedCorrection T D η l d₀) (mappedLift T d₀ ExpansionTermIndex) :=
  (mapped_opposite_and_cancellation T h hG d₀).2.1 _ (cancelsAt_f_of_compatible h hG hB le_rfl)
theorem cancelsOnSteps_lowLift (hB : ExpansionTermIndex ≤ firstCoordsSubmodule p d₀) : Filtration2.CancelsOnSteps (mappedLift T d₀ (firstCoordsSubmodule p d₀)) (mappedCorrection T D η l d₀) (lowLift T ExpansionTermIndex) :=
  (mapped_opposite_and_cancellation T h hG d₀).2.2 _ (admissibleExtension_base h hG hB) ((eventually_ge_atTop d₀).mono fun _ hd => cancelsAt_f_of_compatible h hG hB hd)
private theorem box_add_mapped_lift_eq_zero (d₀ : ℕ) : mappedCorrection T D η l d₀ ⊞₂ mappedLift T d₀ (firstCoordsSubmodule p d₀) = 0 := (box_comm _ _).trans (opposite_mapped_full_correction T h hG d₀)
private theorem orthogonal_of_mapped_cancellation {x : T.N.F} (k : Filtration2.CancelsOnSteps (mappedLift T d₀ (firstCoordsSubmodule p d₀)) (mappedCorrection T D η l d₀) x) :
    MetricCone.Orthogonal2 (mappedCorrection T D η l d₀) (mappedLift T d₀ (firstCoordsSubmodule p d₀)) x := MetricCone.Orthogonal2.symm (((opposite_mapped_full_correction T h hG d₀).compatible_iff_inner_add_eq_zero _).1 k)

theorem map_lift_box_correction (hB : ExpansionTermIndex ≤ firstCoordsSubmodule p d₀) :
    T.inducedMap.toFiltration3 (subspaceLiftSum G ExpansionTermIndex d₀ ⊞₂ correctionSum D η l (1 : LinearGroup p j) d₀) = mappedLift T d₀ ExpansionTermIndex ⊞₂ mappedCorrection T D η l d₀ :=
  (T.transfer_dist_box_of_additivity ((eventually_ge_atTop d₀).mono fun _ hd => submoduleValue_bot h hG ▸ gram_lift_box_correction_add h hG bot_le hB hd)).2
theorem map_functional_eq_corrected_kernel {φ : CoordDual p} (hφ : IsAdmissibleForm p φ) (hd : ∀ i, d₀ ≤ i → φ (Finsupp.single i 1) = 0) :
    T.inducedMap.toFiltration3 (functionalElement D η l G φ) = mappedLift T d₀ (LinearMap.ker φ ⊓ firstCoordsSubmodule p d₀) ⊞₂ mappedCorrection T D η l d₀ := by
  rw [liftFunctional_eq_of_vanish h hG hφ hd, kernelLiftWithCorrection, map_lift_box_correction T h hG inf_le_right]

theorem lowLift_bot : lowLift T ⊥ = 0 := by
  rw [lowLift, show subspaceLiftSum G ⊥ = truncatedSum G from funext fun _ => submoduleValue_bot h hG, T.low_base]
theorem firstMoment_lowLift_eq_zero (hB : ExpansionTermIndex ≤ firstCoordsSubmodule p d₀) : (lowLift T ExpansionTermIndex).mean2 = 0 :=
  T.first_moment_low_of_eventual_sub_eq (admissibleExtension_base h hG hB) ((eventually_ge_atTop d₀).mono fun d hd => by
    rw [← submoduleValue_bot h hG, (submoduleValue_polar_fixed_gram_nonneg h hG (hB.trans (coordinate_space_mono hd))).1.mean2, (submoduleValue_polar_fixed_gram_nonneg h hG bot_le).1.mean2, sub_zero])
theorem dist_sq_lowLift (hB : ExpansionTermIndex ≤ firstCoordsSubmodule p d₀) (hB' : subspace ≤ firstCoordsSubmodule p d₀) : dist (lowLift T ExpansionTermIndex) (lowLift T subspace) ^ 2 = subspaceDistSq ExpansionTermIndex subspace := by
  rw [lowLift, lowLift, T.dist_low_eq_of_additivity (admissibleExtension_base h hG hB) (admissibleExtension_base h hG hB') ((eventually_ge_atTop d₀).mono fun d hd =>
    ⟨gram_pairs_add_base h hG (hB.trans (coordinate_space_mono hd)) (hB'.trans (coordinate_space_mono hd)),
      dist_subspaceLiftSum h hG (hB.trans (coordinate_space_mono hd)) (hB'.trans (coordinate_space_mono hd))⟩), Real.sq_sqrt (subspaceDistSq_nonneg hB hB')]
theorem gram_lowLift_eq_zero_of_disjoint (hB : ExpansionTermIndex ≤ firstCoordsSubmodule p d₀) (hB' : subspace ≤ firstCoordsSubmodule p d₀) (linear_relation_descent : ExpansionTermIndex ⊓ subspace = ⊥) : pairing2 (lowLift T ExpansionTermIndex) (lowLift T subspace) = 0 := by
  rw [pairing2, norm2, norm2, ← lowLift_bot T h hG, dist_sq_lowLift T h hG hB bot_le, dist_sq_lowLift T h hG hB' bot_le, dist_sq_lowLift T h hG hB hB']
  rw [subspaceDistSq, subspaceDistSq, subspaceDistSq, linear_relation_descent, inf_bot_eq, inf_bot_eq, finrank_bot]
  ring
theorem lowLift_box_of_disjoint (hB : ExpansionTermIndex ≤ firstCoordsSubmodule p d₀) (hB' : subspace ≤ firstCoordsSubmodule p d₀) (linear_relation_descent : ExpansionTermIndex ⊓ subspace = ⊥) :
    lowLift T ExpansionTermIndex ⊞₂ lowLift T subspace = lowLift T (ExpansionTermIndex ⊔ subspace) :=
  T.low_box_of_eventual_box_eq (admissibleExtension_base h hG hB) (admissibleExtension_base h hG hB') (admissibleExtension_base h hG (sup_le hB hB'))
    ((eventually_ge_atTop d₀).mono fun d hd => ⟨gram_pairs_add_base h hG (hB.trans (coordinate_space_mono hd)) (hB'.trans (coordinate_space_mono hd)), by
      rw [(submoduleValue_gram_and_sup_inf h hG (hB.trans (coordinate_space_mono hd)) (hB'.trans (coordinate_space_mono hd))).2, linear_relation_descent, submoduleValue_bot h hG]⟩)

theorem lowLift_box_mappedLift_of_disjoint (hB : ExpansionTermIndex ≤ firstCoordsSubmodule p d₀) (hB' : subspace ≤ firstCoordsSubmodule p d₀) (linear_relation_descent : ExpansionTermIndex ⊓ subspace = ⊥) :
    lowLift T ExpansionTermIndex ⊞₂ mappedLift T d₀ subspace = mappedLift T d₀ (ExpansionTermIndex ⊔ subspace) := by
  have ev := (eventually_ge_atTop d₀).mono fun d hd => box_disjoint_lifts_and_gram_add h hG hB hB' linear_relation_descent hd
  have e := ev.mono fun _ hd => hd.1.symm
  rw [lowLift, mappedLift, T.low_box_transfer (admissibleExtension_base h hG hB) ((admissible_constant_translate _ _).congr e) (ev.mono fun _ hd => hd.2), mappedLift, T.graph_eq_low,
    T.low_congr (admissible_constant_translate _ _) e]
theorem opposite_corrected_of_complements (hB : ExpansionTermIndex ≤ firstCoordsSubmodule p d₀) (hB' : subspace ≤ firstCoordsSubmodule p d₀) (linear_relation_descent : ExpansionTermIndex ⊓ subspace = ⊥) (sup : ExpansionTermIndex ⊔ subspace = firstCoordsSubmodule p d₀) :
    Filtration2.IsOpposite (lowLift T ExpansionTermIndex) (mappedLift T d₀ subspace ⊞₂ mappedCorrection T D η l d₀) := by
  rw [Filtration2.IsOpposite, ← MetricCone.Orthogonal2.box_assoc2 (box_add_mapped_lift_eq_zero T h hG d₀) (orthogonal_of_mapped_cancellation T h hG (cancelsOnSteps_lowLift T h hG hB))
    (orthogonal_of_mapped_cancellation T h hG (cancelsOnSteps_mappedLift T h hG hB')), lowLift_box_mappedLift_of_disjoint T h hG hB hB' linear_relation_descent, sup]
  exact opposite_mapped_full_correction T h hG d₀
theorem gram_low_corrected_nonneg_of_le (hB : ExpansionTermIndex ≤ subspace) (hB' : subspace ≤ firstCoordsSubmodule p d₀) :
    0 ≤ pairing2 (lowLift T ExpansionTermIndex) (mappedLift T d₀ subspace ⊞₂ mappedCorrection T D η l d₀) := by
  rw [← map_lift_box_correction T h hG hB']
  refine T.le_gram_low_transfer (admissibleExtension_base h hG (hB.trans hB')) _ ((eventually_ge_atTop d₀).mono fun d hd => ?_)
  rw [← submoduleValue_bot h hG, gram_lift_corrected_eq_zero_of_le h hG hB hB' hd, gram_lift_corrected_eq_zero_of_le h hG bot_le hB' hd, sub_zero]

private theorem mappedLift_dist_and_box (hB : ExpansionTermIndex ≤ firstCoordsSubmodule p d₀) (hB' : subspace ≤ firstCoordsSubmodule p d₀) :
    dist (mappedLift T d₀ ExpansionTermIndex) (mappedLift T d₀ subspace) = dist (subspaceLiftSum G ExpansionTermIndex d₀) (subspaceLiftSum G subspace d₀) ∧
      T.inducedMap.toFiltration3 (subspaceLiftSum G ExpansionTermIndex d₀ ⊞₂ subspaceLiftSum G subspace d₀) = mappedLift T d₀ ExpansionTermIndex ⊞₂ mappedLift T d₀ subspace :=
  T.transfer_dist_box_of_additivity ((eventually_ge_atTop d₀).mono fun _ hd => gram_base_box_lifts_add h hG hB hB' hd)
theorem dist_sq_corrected_lift (hB : ExpansionTermIndex ≤ firstCoordsSubmodule p d₀) (hB' : subspace ≤ firstCoordsSubmodule p d₀) :
    dist (mappedLift T d₀ ExpansionTermIndex ⊞₂ mappedCorrection T D η l d₀) (mappedLift T d₀ subspace ⊞₂ mappedCorrection T D η l d₀) ^ 2 = subspaceDistSq ExpansionTermIndex subspace := by
  rw [MetricCone.Orthogonal2.dist_box_eq_of_compatible (box_add_mapped_lift_eq_zero T h hG d₀) (orthogonal_of_mapped_cancellation T h hG (cancelsOnSteps_mappedLift T h hG hB)) (orthogonal_of_mapped_cancellation T h hG (cancelsOnSteps_mappedLift T h hG hB')),
    (mappedLift_dist_and_box T h hG hB hB').1, dist_subspaceLiftSum h hG hB hB', Real.sq_sqrt (subspaceDistSq_nonneg hB hB')]
theorem gram_corrected_eq_zero_of_sup (hB : ExpansionTermIndex ≤ firstCoordsSubmodule p d₀) (hB' : subspace ≤ firstCoordsSubmodule p d₀) (sup : ExpansionTermIndex ⊔ subspace = firstCoordsSubmodule p d₀) :
    pairing2 (mappedLift T d₀ ExpansionTermIndex ⊞₂ mappedCorrection T D η l d₀) (mappedLift T d₀ subspace ⊞₂ mappedCorrection T D η l d₀) = 0 := by
  have : Module.Finite (ZMod p) ExpansionTermIndex := Submodule.finiteDimensional_of_le hB
  have : Module.Finite (ZMod p) subspace := Submodule.finiteDimensional_of_le hB'
  have dim := congrArg (Nat.cast : ℕ → ℝ) (Submodule.finrank_sup_add_finrank_inf_eq ExpansionTermIndex subspace)
  have zero : mappedLift T d₀ (firstCoordsSubmodule p d₀) ⊞₂ mappedCorrection T D η l d₀ = 0 := opposite_mapped_full_correction T h hG d₀
  rw [sup, Nat.cast_add, Nat.cast_add] at dim
  rw [pairing2, norm2, norm2, ← zero, dist_sq_corrected_lift T h hG hB le_rfl, dist_sq_corrected_lift T h hG hB' le_rfl, dist_sq_corrected_lift T h hG hB hB', subspaceDistSq, subspaceDistSq,
    subspaceDistSq, inf_eq_left.2 hB, inf_eq_left.2 hB']
  linear_combination Real.log p * dim
theorem box_corrected_lifts_eq_sup_inf (hB : ExpansionTermIndex ≤ firstCoordsSubmodule p d₀) (hB' : subspace ≤ firstCoordsSubmodule p d₀) :
    (mappedLift T d₀ ExpansionTermIndex ⊞₂ mappedCorrection T D η l d₀) ⊞₂ (mappedLift T d₀ subspace ⊞₂ mappedCorrection T D η l d₀) =
      T.inducedMap.toFiltration3 (subspaceLiftSum G (ExpansionTermIndex ⊔ subspace) d₀ ⊞₂ subspaceLiftSum G (ExpansionTermIndex ⊓ subspace) d₀) ⊞₂ mappedCorrection T D η l d₀ ⊞₂ mappedCorrection T D η l d₀ := by
  have o := box_add_mapped_lift_eq_zero T h hG d₀
  have k := orthogonal_of_mapped_cancellation T h hG (cancelsOnSteps_mappedLift T h hG hB)
  have k' := orthogonal_of_mapped_cancellation T h hG (cancelsOnSteps_mappedLift T h hG hB')
  rw [← MetricCone.Orthogonal2.box_assoc2 o (k.box o (compatible_self_of_box_eq_zero o)) k', box_comm _ (mappedLift T d₀ subspace), ← MetricCone.Orthogonal2.box_assoc2 o k' k,
    box_comm (mappedLift T d₀ subspace), ← (mappedLift_dist_and_box T h hG hB hB').2, (submoduleValue_gram_and_sup_inf h hG hB hB').2]

end AuxiliaryTheory.PrimeCoordinates.FiltrationProfiles
