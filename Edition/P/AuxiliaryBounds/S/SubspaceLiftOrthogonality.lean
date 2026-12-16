/- Reading edition
Combines eventual cancellation of correction sums with transported lifts to show subspace
lifts are additive and orthogonal on trivially intersecting subspaces, with squared
distances matching subspace distances.
-/

module

public import P.AuxiliaryBounds.F.FirstCoordinateSubspaceLifts
public import P.PrimeCoordinates.M.MatrixStepsAndFiltrationProfiles

namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
export _root_.AuxiliaryTheory.PrimeCoordinates (admissible_constant_translate)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.InvariantAction
open _root_.AuxiliaryTheory _root_.AuxiliaryTheory.PrimeCoordinates _root_.AuxiliaryTheory.PrimeCoordinates.InvariantAction

open MetricCone CompleteCATZeroSpace Module

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {j : ℕ} {G : DigitFamily W j}
  (T : EquivariantAsymptoticLimit (evenAction W j) (initialLiftSum G))

def lowSubspaceValue (baseSubmodule : Submodule (ZMod p) (CoordSpace p)) : T.N.F := T.low (levelContribution G baseSubmodule)

def mappedLift (d₀ : ℕ) (baseSubmodule : Submodule (ZMod p) (CoordSpace p)) : T.N.F := T.inducedMap.toFiltration3 (levelContribution G baseSubmodule d₀)

def mappedCorrection (D : WeightedSupportData W) (η l : ℝ) (d₀ : ℕ) : T.N.F := T.inducedMap.toFiltration3 (oppositeLiftSum D η l (1 : LinearGroup p j) d₀)

variable [W.IsDense] {D : WeightedSupportData W} {η l : ℝ} (h : WindowBounds p η l) (hG : Good D η l j G)
  {baseSubmodule otherSubmodule : Submodule (ZMod p) (CoordSpace p)} {d₀ : ℕ}

include h hG

private theorem eventually_cancelsOnSteps_oppositePairs (d₀ : ℕ) :
    ∀ᶠ d in atTop, Filtration2.CancelsOnSteps (fullSubspaceLiftSum G d₀) (oppositeLiftSum D η l (1 : LinearGroup p j) d₀) (initialLiftSum G d) := by
  filter_upwards [eventually_ge_atTop d₀] with d hd
  simpa only [subspace_lift_sum_bot h hG] using cancelsOnSteps_correction h hG (baseSubmodule := ⊥) bot_le hd

theorem isOpposite_mappedLift_correction (d₀ : ℕ) : Filtration2.IsOpposite (mappedLift T d₀ (initialCoordSubspace p d₀)) (mappedCorrection T D η l d₀) :=
  (T.transfer_opposite_and_cancellation (opposite_lift_sum_properties h hG (supportedOn_one d₀)).1 (eventually_cancelsOnSteps_oppositePairs h hG d₀)).1

theorem cancelsOnSteps_mappedLift (hB : baseSubmodule ≤ initialCoordSubspace p d₀) :
    Filtration2.CancelsOnSteps (mappedLift T d₀ (initialCoordSubspace p d₀)) (mappedCorrection T D η l d₀) (mappedLift T d₀ baseSubmodule) :=
  (T.transfer_opposite_and_cancellation (opposite_lift_sum_properties h hG (supportedOn_one d₀)).1 (eventually_cancelsOnSteps_oppositePairs h hG d₀)).2.1 _ (cancelsOnSteps_correction h hG hB le_rfl)

theorem cancelsOnSteps_lowSubspaceValue (hB : baseSubmodule ≤ initialCoordSubspace p d₀) :
    Filtration2.CancelsOnSteps (mappedLift T d₀ (initialCoordSubspace p d₀)) (mappedCorrection T D η l d₀) (lowSubspaceValue T baseSubmodule) := by
  refine (T.transfer_opposite_and_cancellation (opposite_lift_sum_properties h hG (supportedOn_one d₀)).1 (eventually_cancelsOnSteps_oppositePairs h hG d₀)).2.2 _ (admissible_extension_subspace_lift_sum h hG hB) ?_
  filter_upwards [eventually_ge_atTop d₀] with d hd
  exact cancelsOnSteps_correction h hG hB hd

theorem toFiltration_subspaceLiftSum_box (hB : baseSubmodule ≤ initialCoordSubspace p d₀) :
    T.inducedMap.toFiltration3 (levelContribution G baseSubmodule d₀ ⊞₂ oppositeLiftSum D η l (1 : LinearGroup p j) d₀) = mappedLift T d₀ baseSubmodule ⊞₂ mappedCorrection T D η l d₀ := by
  refine (T.transfer_dist_box_of_additivity ?_).2
  filter_upwards [eventually_ge_atTop d₀] with d hd
  simpa only [subspace_lift_sum_bot h hG] using gram_subspaceLiftSum_box_correction h hG (baseSubmodule := ⊥) bot_le hB hd

theorem functional_eq_mappedLift_ker {φ : CoordDual p} (hφ : IsAdmissibleForm p φ) (hd : ∀ i, d₀ ≤ i → φ (Finsupp.single i 1) = 0) :
    T.inducedMap.toFiltration3 (hyperplaneLift D η l G φ) = mappedLift T d₀ (LinearMap.ker φ ⊓ initialCoordSubspace p d₀) ⊞₂ mappedCorrection T D η l d₀ := by
  rw [hyperplane_lift_eq_finite_of_vanish_above h hG hφ hd]
  exact toFiltration_subspaceLiftSum_box T h hG inf_le_right

theorem lowSubspaceValue_bot : lowSubspaceValue T ⊥ = 0 := by
  rw [lowSubspaceValue, show levelContribution G ⊥ = initialLiftSum G from funext fun _ => subspace_lift_sum_bot h hG]
  exact T.low_base

theorem firstMoment_lowSubspaceValue (hB : baseSubmodule ≤ initialCoordSubspace p d₀) : (lowSubspaceValue T baseSubmodule).mean2 = 0 := by
  refine T.first_moment_low_of_eventual_sub_eq (admissible_extension_subspace_lift_sum h hG hB) ?_
  filter_upwards [eventually_ge_atTop d₀] with d hd
  have h0 := (subspace_lift_sum_polar_fixed_gram_nonneg h hG (baseSubmodule := ⊥) (d := d) bot_le).1; rw [subspace_lift_sum_bot h hG] at h0
  rw [(subspace_lift_sum_polar_fixed_gram_nonneg h hG (hB.trans (firstCoordsSubmodule_mono hd))).1.mean2, h0.mean2, sub_zero]

theorem dist_lowSubspaceValue_sq (hB : baseSubmodule ≤ initialCoordSubspace p d₀) (hB' : otherSubmodule ≤ initialCoordSubspace p d₀) :
    dist (lowSubspaceValue T baseSubmodule) (lowSubspaceValue T otherSubmodule) ^ 2 = logDistanceSq2 baseSubmodule otherSubmodule := by
  rw [lowSubspaceValue, lowSubspaceValue, T.dist_low_eq_of_additivity (admissible_extension_subspace_lift_sum h hG hB) (admissible_extension_subspace_lift_sum h hG hB') (r := √(logDistanceSq2 baseSubmodule otherSubmodule)) ?_,
    Real.sq_sqrt (subspaceDistSq_nonneg hB hB')]
  filter_upwards [eventually_ge_atTop d₀] with d hd
  have hm := firstCoordsSubmodule_mono (p := p) hd
  exact ⟨gram_subspace_lift_sum_add h hG (hB.trans hm) (hB'.trans hm), dist_subspaceLiftSum h hG (hB.trans hm) (hB'.trans hm)⟩

theorem gram_lowSubspaceValue_eq_zero (hB : baseSubmodule ≤ initialCoordSubspace p d₀) (hB' : otherSubmodule ≤ initialCoordSubspace p d₀) (hInfEqBot : baseSubmodule ⊓ otherSubmodule = ⊥) :
    pairing2 (lowSubspaceValue T baseSubmodule) (lowSubspaceValue T otherSubmodule) = 0 := by
  have hn : ∀ {B}, B ≤ initialCoordSubspace p d₀ → norm2 (lowSubspaceValue T B) ^ 2 = logDistanceSq2 B ⊥ := fun hB => by
    rw [norm2, ← lowSubspaceValue_bot T h hG]; exact dist_lowSubspaceValue_sq T h hG hB bot_le
  unfold pairing2
  rw [hn hB, hn hB', dist_lowSubspaceValue_sq T h hG hB hB']
  simp only [logDistanceSq2]
  rw [inf_bot_eq, inf_bot_eq, hInfEqBot, finrank_bot]
  push_cast; ring

theorem lowSubspaceValue_box_of_disjoint (hB : baseSubmodule ≤ initialCoordSubspace p d₀) (hB' : otherSubmodule ≤ initialCoordSubspace p d₀) (hInfEqBot : baseSubmodule ⊓ otherSubmodule = ⊥) :
    lowSubspaceValue T baseSubmodule ⊞₂ lowSubspaceValue T otherSubmodule = lowSubspaceValue T (baseSubmodule ⊔ otherSubmodule) := by
  refine T.low_box_of_eventual_box_eq (admissible_extension_subspace_lift_sum h hG hB) (admissible_extension_subspace_lift_sum h hG hB') (admissible_extension_subspace_lift_sum h hG (sup_le hB hB')) ?_
  filter_upwards [eventually_ge_atTop d₀] with d hd
  have hm := firstCoordsSubmodule_mono (p := p) hd
  exact ⟨gram_subspace_lift_sum_add h hG (hB.trans hm) (hB'.trans hm),
    (subspaceLiftSum_box_of_disjoint h hG (hB.trans hm) (hB'.trans hm) hInfEqBot le_rfl).1⟩

theorem lowSubspaceValue_box_mappedLift (hB : baseSubmodule ≤ initialCoordSubspace p d₀) (hB' : otherSubmodule ≤ initialCoordSubspace p d₀) (hInfEqBot : baseSubmodule ⊓ otherSubmodule = ⊥) :
    lowSubspaceValue T baseSubmodule ⊞₂ mappedLift T d₀ otherSubmodule = mappedLift T d₀ (baseSubmodule ⊔ otherSubmodule) := by
  have e : ∀ᶠ d in atTop, levelContribution G baseSubmodule d ⊞₂ levelContribution G otherSubmodule d₀ = levelContribution G (baseSubmodule ⊔ otherSubmodule) d₀ ⊞₂ initialLiftSum G d := by
    filter_upwards [eventually_ge_atTop d₀] with d hd
    exact (subspaceLiftSum_box_of_disjoint h hG hB hB' hInfEqBot hd).1
  have ha := (admissible_constant_translate (initialLiftSum G) (levelContribution G (baseSubmodule ⊔ otherSubmodule) d₀)).congr (e.mono fun _ h => h.symm)
  rw [lowSubspaceValue, mappedLift, T.low_box_transfer (admissible_extension_subspace_lift_sum h hG hB) ha ?_, T.low_congr ha e, ← T.filtration_eq_low]
  · rfl
  filter_upwards [eventually_ge_atTop d₀] with d hd
  exact (subspaceLiftSum_box_of_disjoint h hG hB hB' hInfEqBot hd).2

theorem isOpposite_lowSubspaceValue_complement (hB : baseSubmodule ≤ initialCoordSubspace p d₀) (hB' : otherSubmodule ≤ initialCoordSubspace p d₀) (hInfEqBot : baseSubmodule ⊓ otherSubmodule = ⊥)
    (sup : baseSubmodule ⊔ otherSubmodule = initialCoordSubspace p d₀) : Filtration2.IsOpposite (lowSubspaceValue T baseSubmodule) (mappedLift T d₀ otherSubmodule ⊞₂ mappedCorrection T D η l d₀) := by
  have o := isOpposite_mappedLift_correction T h hG d₀; show _ ⊞₂ _ = 0
  rw [← o.symm.box_add_assoc (cancelsOnSteps_lowSubspaceValue T h hG hB).symm (cancelsOnSteps_mappedLift T h hG hB').symm,
    lowSubspaceValue_box_mappedLift T h hG hB hB' hInfEqBot, sup]
  exact o

theorem gram_lowSubspaceValue_nonneg (hB : baseSubmodule ≤ otherSubmodule) (hB' : otherSubmodule ≤ initialCoordSubspace p d₀) :
    0 ≤ pairing2 (lowSubspaceValue T baseSubmodule) (mappedLift T d₀ otherSubmodule ⊞₂ mappedCorrection T D η l d₀) := by
  rw [← toFiltration_subspaceLiftSum_box T h hG hB']
  refine T.le_gram_low_transfer (admissible_extension_subspace_lift_sum h hG (hB.trans hB')) _ ?_
  filter_upwards [eventually_ge_atTop d₀] with d hd
  rw [gram_subspaceLiftSum_of_le_eq_zero h hG hB hB' hd, ← subspace_lift_sum_bot h hG, gram_subspaceLiftSum_of_le_eq_zero h hG bot_le hB' hd, sub_zero]

theorem dist_mappedLift_box_sq (hB : baseSubmodule ≤ initialCoordSubspace p d₀) (hB' : otherSubmodule ≤ initialCoordSubspace p d₀) :
    dist (mappedLift T d₀ baseSubmodule ⊞₂ mappedCorrection T D η l d₀) (mappedLift T d₀ otherSubmodule ⊞₂ mappedCorrection T D η l d₀) ^ 2 = logDistanceSq2 baseSubmodule otherSubmodule := by
  rw [(isOpposite_mappedLift_correction T h hG d₀).symm.dist_box_eq_of_compatible (cancelsOnSteps_mappedLift T h hG hB).symm (cancelsOnSteps_mappedLift T h hG hB').symm,
    mappedLift, mappedLift, (T.transfer_dist_box_of_additivity (u := levelContribution G baseSubmodule d₀) (u' := levelContribution G otherSubmodule d₀) ?_).1, dist_subspaceLiftSum h hG hB hB',
    Real.sq_sqrt (subspaceDistSq_nonneg hB hB')]
  filter_upwards [eventually_ge_atTop d₀] with d hd
  exact gram_oppositePairs_box h hG hB hB' hd

theorem gram_mappedLift_eq_zero_of_sup (hB : baseSubmodule ≤ initialCoordSubspace p d₀) (hB' : otherSubmodule ≤ initialCoordSubspace p d₀) (sup : baseSubmodule ⊔ otherSubmodule = initialCoordSubspace p d₀) :
    pairing2 (mappedLift T d₀ baseSubmodule ⊞₂ mappedCorrection T D η l d₀) (mappedLift T d₀ otherSubmodule ⊞₂ mappedCorrection T D η l d₀) = 0 := by
  have o := isOpposite_mappedLift_correction T h hG d₀
  have hn : ∀ {B}, B ≤ initialCoordSubspace p d₀ → norm2 (mappedLift T d₀ B ⊞₂ mappedCorrection T D η l d₀) ^ 2 = logDistanceSq2 B (initialCoordSubspace p d₀) :=
    fun hB => by
      rw [norm2, ← show mappedLift T d₀ (initialCoordSubspace p d₀) ⊞₂ mappedCorrection T D η l d₀ = 0 from o]
      exact dist_mappedLift_box_sq T h hG hB le_rfl
  unfold pairing2
  rw [hn hB, hn hB', dist_mappedLift_box_sq T h hG hB hB']
  have := Submodule.finiteDimensional_of_le hB; have := Submodule.finiteDimensional_of_le hB'
  have e := Submodule.finrank_sup_add_finrank_inf_eq baseSubmodule otherSubmodule
  rw [sup] at e
  simp only [logDistanceSq2]
  rw [inf_eq_left.2 hB, inf_eq_left.2 hB']
  have e' : (finrank (ZMod p) (initialCoordSubspace p d₀) : ℝ) +
      finrank (ZMod p) (baseSubmodule ⊓ otherSubmodule : Submodule (ZMod p) (CoordSpace p)) =
    finrank (ZMod p) baseSubmodule + finrank (ZMod p) otherSubmodule := by exact_mod_cast e
  linear_combination (Real.log p) * e'

theorem mappedLift_box_box (hB : baseSubmodule ≤ initialCoordSubspace p d₀) (hB' : otherSubmodule ≤ initialCoordSubspace p d₀) :
    (mappedLift T d₀ baseSubmodule ⊞₂ mappedCorrection T D η l d₀) ⊞₂ (mappedLift T d₀ otherSubmodule ⊞₂ mappedCorrection T D η l d₀) =
      T.inducedMap.toFiltration3 (levelContribution G (baseSubmodule ⊔ otherSubmodule) d₀ ⊞₂ levelContribution G (baseSubmodule ⊓ otherSubmodule) d₀) ⊞₂ mappedCorrection T D η l d₀ ⊞₂
        mappedCorrection T D η l d₀ := by
  have o := (isOpposite_mappedLift_correction T h hG d₀).symm
  have kX := (cancelsOnSteps_mappedLift T h hG hB).symm; have kY := (cancelsOnSteps_mappedLift T h hG hB').symm
  have e : mappedLift T d₀ otherSubmodule ⊞₂ mappedLift T d₀ baseSubmodule = T.inducedMap.toFiltration3 (levelContribution G (baseSubmodule ⊔ otherSubmodule) d₀ ⊞₂ levelContribution G (baseSubmodule ⊓ otherSubmodule) d₀) := by
    rw [box_comm, ← (gram_and_add_subspace_lift_sums h hG hB hB').2]
    refine ((T.transfer_dist_box_of_additivity ?_).2).symm
    filter_upwards [eventually_ge_atTop d₀] with d hd
    exact gram_oppositePairs_box h hG hB hB' hd
  rw [← o.box_add_assoc (o.compatible_box kX o.compatible_left) kY,
    box_comm (mappedLift T d₀ baseSubmodule ⊞₂ mappedCorrection T D η l d₀) (mappedLift T d₀ otherSubmodule), ← o.box_add_assoc kY kX, e]

end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.InvariantAction
