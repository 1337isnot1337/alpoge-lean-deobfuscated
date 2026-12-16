/- Reading edition
Defines low lifts, mapped lifts and mapped corrections from subspace lift sums, then
proves opposite pairings, zero means, distance formulas via subspace distance,
orthogonality and box additivity over submodules.
-/

module

public import P.PrimeCoordinates.S.SubspaceLiftSumGramAndDistancePart2
public import P.PrimeCoordinates.M.MatrixStepsAndFiltrationProfiles

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace AuxiliaryTheory.PrimeCoordinates.InvariantAction

open MetricCone CompleteCATZeroSpace Module

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {j : ℕ} {G : LevelFunction W j}
  (T : EquivariantAsymptoticLimit (evenCoordinateAction W j) (truncatedSum G))

def lowLift (baseSubmodule : Submodule (ZMod p) (CoordSpace p)) : T.N.F := T.low (subspaceLiftSum G baseSubmodule)

def mappedLift (d₀ : ℕ) (baseSubmodule : Submodule (ZMod p) (CoordSpace p)) : T.N.F := T.inducedMap.toFiltration3 (subspaceLiftSum G baseSubmodule d₀)

def mappedCorrection (D : WeightedSupportSystem W) (η l : ℝ) (d₀ : ℕ) : T.N.F := T.inducedMap.toFiltration3 (correctionSum D η l (1 : LinearGroup p j) d₀)

variable [W.IsDense] {D : WeightedSupportSystem W} {η l : ℝ} (h : WindowParameterBounds p η l) (hG : Good D η l j G)
  {baseSubmodule otherSubmodule : Submodule (ZMod p) (CoordSpace p)} {d₀ : ℕ}

include h hG

private theorem hCone2 (d₀ : ℕ) :
    ∀ᶠ d in atTop, Filtration2.CancelsOnSteps (fullLiftSum G d₀) (correctionSum D η l (1 : LinearGroup p j) d₀) (truncatedSum G d) := by
  filter_upwards [eventually_ge_atTop d₀] with d hd
  simpa only [submoduleValue_bot h hG] using cancelsOnSteps_correction h hG (baseSubmodule := ⊥) bot_le hd

theorem opposite_mapped_full_correction (d₀ : ℕ) : Filtration2.IsOpposite (mappedLift T d₀ (firstCoordsSubmodule p d₀)) (mappedCorrection T D η l d₀) :=
  (T.transfer_opposite_and_cancellation (lift_opposite_polar_supported_cancels h hG (supportedOn_one d₀)).1 (hCone2 h hG d₀)).1

theorem cancelsOnSteps_mappedLift (hB : baseSubmodule ≤ firstCoordsSubmodule p d₀) :
    Filtration2.CancelsOnSteps (mappedLift T d₀ (firstCoordsSubmodule p d₀)) (mappedCorrection T D η l d₀) (mappedLift T d₀ baseSubmodule) :=
  (T.transfer_opposite_and_cancellation (lift_opposite_polar_supported_cancels h hG (supportedOn_one d₀)).1 (hCone2 h hG d₀)).2.1 _ (cancelsOnSteps_correction h hG hB le_rfl)

theorem cancelsOnSteps_lowLift (hB : baseSubmodule ≤ firstCoordsSubmodule p d₀) :
    Filtration2.CancelsOnSteps (mappedLift T d₀ (firstCoordsSubmodule p d₀)) (mappedCorrection T D η l d₀) (lowLift T baseSubmodule) := by
  refine (T.transfer_opposite_and_cancellation (lift_opposite_polar_supported_cancels h hG (supportedOn_one d₀)).1 (hCone2 h hG d₀)).2.2 _ (admissibleExtension_base h hG hB) ?_
  filter_upwards [eventually_ge_atTop d₀] with d hd
  exact cancelsOnSteps_correction h hG hB hd

theorem map_lift_box_correction (hB : baseSubmodule ≤ firstCoordsSubmodule p d₀) :
    T.inducedMap.toFiltration3 (subspaceLiftSum G baseSubmodule d₀ ⊞₂ correctionSum D η l (1 : LinearGroup p j) d₀) = mappedLift T d₀ baseSubmodule ⊞₂ mappedCorrection T D η l d₀ := by
  refine (T.transfer_dist_box_of_additivity ?_).2
  filter_upwards [eventually_ge_atTop d₀] with d hd
  simpa only [submoduleValue_bot h hG] using gram_lift_box_correction_add h hG (baseSubmodule := ⊥) bot_le hB hd

theorem map_functional_eq_corrected_kernel {φ : CoordDual p} (hφ : IsAdmissibleForm p φ) (hd : ∀ i, d₀ ≤ i → φ (Finsupp.single i 1) = 0) :
    T.inducedMap.toFiltration3 (functionalElement D η l G φ) = mappedLift T d₀ (LinearMap.ker φ ⊓ firstCoordsSubmodule p d₀) ⊞₂ mappedCorrection T D η l d₀ := by
  rw [liftFunctional_eq_of_vanish h hG hφ hd]
  exact map_lift_box_correction T h hG inf_le_right

theorem lowLift_bot : lowLift T ⊥ = 0 := by
  rw [lowLift, show subspaceLiftSum G ⊥ = truncatedSum G from funext fun _ => submoduleValue_bot h hG]
  exact T.low_base

theorem firstMoment_lowLift_eq_zero (hB : baseSubmodule ≤ firstCoordsSubmodule p d₀) : (lowLift T baseSubmodule).mean2 = 0 := by
  refine T.first_moment_low_of_eventual_sub_eq (admissibleExtension_base h hG hB) ?_
  filter_upwards [eventually_ge_atTop d₀] with d hd
  have h0 := (submoduleValue_polar_fixed_gram_nonneg h hG (baseSubmodule := ⊥) (d := d) bot_le).1; rw [submoduleValue_bot h hG] at h0
  rw [(submoduleValue_polar_fixed_gram_nonneg h hG (hB.trans (coordinate_space_mono hd))).1.mean2, h0.mean2, sub_zero]

theorem dist_sq_lowLift (hB : baseSubmodule ≤ firstCoordsSubmodule p d₀) (hB' : otherSubmodule ≤ firstCoordsSubmodule p d₀) :
    dist (lowLift T baseSubmodule) (lowLift T otherSubmodule) ^ 2 = logDistanceSq baseSubmodule otherSubmodule := by
  rw [lowLift, lowLift, T.dist_low_eq_of_additivity (admissibleExtension_base h hG hB) (admissibleExtension_base h hG hB') (r := √(logDistanceSq baseSubmodule otherSubmodule)) ?_,
    Real.sq_sqrt (subspaceDistSq_nonneg hB hB')]
  filter_upwards [eventually_ge_atTop d₀] with d hd
  have hm := coordinate_space_mono (p := p) hd
  exact ⟨gram_pairs_add_base h hG (hB.trans hm) (hB'.trans hm), dist_subspaceLiftSum h hG (hB.trans hm) (hB'.trans hm)⟩

theorem gram_lowLift_eq_zero_of_disjoint (hB : baseSubmodule ≤ firstCoordsSubmodule p d₀) (hB' : otherSubmodule ≤ firstCoordsSubmodule p d₀) (hInfEqBot : baseSubmodule ⊓ otherSubmodule = ⊥) :
    pairing2 (lowLift T baseSubmodule) (lowLift T otherSubmodule) = 0 := by
  have hn : ∀ {B}, B ≤ firstCoordsSubmodule p d₀ → norm2 (lowLift T B) ^ 2 = logDistanceSq B ⊥ := fun hB => by
    rw [norm2, ← lowLift_bot T h hG]; exact dist_sq_lowLift T h hG hB bot_le
  unfold pairing2
  rw [hn hB, hn hB', dist_sq_lowLift T h hG hB hB']
  simp only [logDistanceSq]
  rw [inf_bot_eq, inf_bot_eq, hInfEqBot, finrank_bot]
  push_cast; ring

theorem lowLift_box_of_disjoint (hB : baseSubmodule ≤ firstCoordsSubmodule p d₀) (hB' : otherSubmodule ≤ firstCoordsSubmodule p d₀) (hInfEqBot : baseSubmodule ⊓ otherSubmodule = ⊥) :
    lowLift T baseSubmodule ⊞₂ lowLift T otherSubmodule = lowLift T (baseSubmodule ⊔ otherSubmodule) := by
  refine T.low_box_of_eventual_box_eq (admissibleExtension_base h hG hB) (admissibleExtension_base h hG hB') (admissibleExtension_base h hG (sup_le hB hB')) ?_
  filter_upwards [eventually_ge_atTop d₀] with d hd
  have hm := coordinate_space_mono (p := p) hd
  exact ⟨gram_pairs_add_base h hG (hB.trans hm) (hB'.trans hm),
    (box_disjoint_lifts_and_gram_add h hG (hB.trans hm) (hB'.trans hm) hInfEqBot le_rfl).1⟩

theorem lowLift_box_mappedLift_of_disjoint (hB : baseSubmodule ≤ firstCoordsSubmodule p d₀) (hB' : otherSubmodule ≤ firstCoordsSubmodule p d₀) (hInfEqBot : baseSubmodule ⊓ otherSubmodule = ⊥) :
    lowLift T baseSubmodule ⊞₂ mappedLift T d₀ otherSubmodule = mappedLift T d₀ (baseSubmodule ⊔ otherSubmodule) := by
  have e : ∀ᶠ d in atTop, subspaceLiftSum G baseSubmodule d ⊞₂ subspaceLiftSum G otherSubmodule d₀ = subspaceLiftSum G (baseSubmodule ⊔ otherSubmodule) d₀ ⊞₂ truncatedSum G d := by
    filter_upwards [eventually_ge_atTop d₀] with d hd
    exact (box_disjoint_lifts_and_gram_add h hG hB hB' hInfEqBot hd).1
  have ha := (admissible_constant_translate (truncatedSum G) (subspaceLiftSum G (baseSubmodule ⊔ otherSubmodule) d₀)).congr (e.mono fun _ h => h.symm)
  rw [lowLift, mappedLift, T.low_box_transfer (admissibleExtension_base h hG hB) ha ?_, T.low_congr ha e, ← T.filtration_eq_low]
  · rfl
  filter_upwards [eventually_ge_atTop d₀] with d hd
  exact (box_disjoint_lifts_and_gram_add h hG hB hB' hInfEqBot hd).2

theorem opposite_corrected_of_complements (hB : baseSubmodule ≤ firstCoordsSubmodule p d₀) (hB' : otherSubmodule ≤ firstCoordsSubmodule p d₀) (hInfEqBot : baseSubmodule ⊓ otherSubmodule = ⊥)
    (sup : baseSubmodule ⊔ otherSubmodule = firstCoordsSubmodule p d₀) : Filtration2.IsOpposite (lowLift T baseSubmodule) (mappedLift T d₀ otherSubmodule ⊞₂ mappedCorrection T D η l d₀) := by
  have o := opposite_mapped_full_correction T h hG d₀; show _ ⊞₂ _ = 0
  rw [← o.symm.box_add_assoc (cancelsOnSteps_lowLift T h hG hB).symm (cancelsOnSteps_mappedLift T h hG hB').symm,
    lowLift_box_mappedLift_of_disjoint T h hG hB hB' hInfEqBot, sup]
  exact o

theorem gram_low_corrected_nonneg_of_le (hB : baseSubmodule ≤ otherSubmodule) (hB' : otherSubmodule ≤ firstCoordsSubmodule p d₀) :
    0 ≤ pairing2 (lowLift T baseSubmodule) (mappedLift T d₀ otherSubmodule ⊞₂ mappedCorrection T D η l d₀) := by
  rw [← map_lift_box_correction T h hG hB']
  refine T.le_gram_low_transfer (admissibleExtension_base h hG (hB.trans hB')) _ ?_
  filter_upwards [eventually_ge_atTop d₀] with d hd
  rw [gram_lift_corrected_eq_zero_of_le h hG hB hB' hd, ← submoduleValue_bot h hG, gram_lift_corrected_eq_zero_of_le h hG bot_le hB' hd, sub_zero]

theorem dist_sq_corrected_lift (hB : baseSubmodule ≤ firstCoordsSubmodule p d₀) (hB' : otherSubmodule ≤ firstCoordsSubmodule p d₀) :
    dist (mappedLift T d₀ baseSubmodule ⊞₂ mappedCorrection T D η l d₀) (mappedLift T d₀ otherSubmodule ⊞₂ mappedCorrection T D η l d₀) ^ 2 = logDistanceSq baseSubmodule otherSubmodule := by
  rw [(opposite_mapped_full_correction T h hG d₀).symm.dist_box_eq_of_compatible (cancelsOnSteps_mappedLift T h hG hB).symm (cancelsOnSteps_mappedLift T h hG hB').symm,
    mappedLift, mappedLift, (T.transfer_dist_box_of_additivity (u := subspaceLiftSum G baseSubmodule d₀) (u' := subspaceLiftSum G otherSubmodule d₀) ?_).1, dist_subspaceLiftSum h hG hB hB',
    Real.sq_sqrt (subspaceDistSq_nonneg hB hB')]
  filter_upwards [eventually_ge_atTop d₀] with d hd
  exact gram_base_box_lifts_add h hG hB hB' hd

theorem gram_corrected_eq_zero_of_sup (hB : baseSubmodule ≤ firstCoordsSubmodule p d₀) (hB' : otherSubmodule ≤ firstCoordsSubmodule p d₀) (sup : baseSubmodule ⊔ otherSubmodule = firstCoordsSubmodule p d₀) :
    pairing2 (mappedLift T d₀ baseSubmodule ⊞₂ mappedCorrection T D η l d₀) (mappedLift T d₀ otherSubmodule ⊞₂ mappedCorrection T D η l d₀) = 0 := by
  have o := opposite_mapped_full_correction T h hG d₀
  have hn : ∀ {B}, B ≤ firstCoordsSubmodule p d₀ → norm2 (mappedLift T d₀ B ⊞₂ mappedCorrection T D η l d₀) ^ 2 = logDistanceSq B (firstCoordsSubmodule p d₀) :=
    fun hB => by
      rw [norm2, ← show mappedLift T d₀ (firstCoordsSubmodule p d₀) ⊞₂ mappedCorrection T D η l d₀ = 0 from o]
      exact dist_sq_corrected_lift T h hG hB le_rfl
  unfold pairing2
  rw [hn hB, hn hB', dist_sq_corrected_lift T h hG hB hB']
  have := Submodule.finiteDimensional_of_le hB; have := Submodule.finiteDimensional_of_le hB'
  have e := Submodule.finrank_sup_add_finrank_inf_eq baseSubmodule otherSubmodule
  rw [sup] at e
  simp only [logDistanceSq]
  rw [inf_eq_left.2 hB, inf_eq_left.2 hB']
  have e' : (finrank (ZMod p) (firstCoordsSubmodule p d₀) : ℝ) +
      finrank (ZMod p) (baseSubmodule ⊓ otherSubmodule : Submodule (ZMod p) (CoordSpace p)) =
    finrank (ZMod p) baseSubmodule + finrank (ZMod p) otherSubmodule := by exact_mod_cast e
  linear_combination (Real.log p) * e'

theorem box_corrected_lifts_eq_sup_inf (hB : baseSubmodule ≤ firstCoordsSubmodule p d₀) (hB' : otherSubmodule ≤ firstCoordsSubmodule p d₀) :
    (mappedLift T d₀ baseSubmodule ⊞₂ mappedCorrection T D η l d₀) ⊞₂ (mappedLift T d₀ otherSubmodule ⊞₂ mappedCorrection T D η l d₀) =
      T.inducedMap.toFiltration3 (subspaceLiftSum G (baseSubmodule ⊔ otherSubmodule) d₀ ⊞₂ subspaceLiftSum G (baseSubmodule ⊓ otherSubmodule) d₀) ⊞₂ mappedCorrection T D η l d₀ ⊞₂
        mappedCorrection T D η l d₀ := by
  have o := (opposite_mapped_full_correction T h hG d₀).symm
  have kX := (cancelsOnSteps_mappedLift T h hG hB).symm; have kY := (cancelsOnSteps_mappedLift T h hG hB').symm
  have e : mappedLift T d₀ otherSubmodule ⊞₂ mappedLift T d₀ baseSubmodule = T.inducedMap.toFiltration3 (subspaceLiftSum G (baseSubmodule ⊔ otherSubmodule) d₀ ⊞₂ subspaceLiftSum G (baseSubmodule ⊓ otherSubmodule) d₀) := by
    rw [box_comm, ← (submoduleValue_gram_and_sup_inf h hG hB hB').2]
    refine ((T.transfer_dist_box_of_additivity ?_).2).symm
    filter_upwards [eventually_ge_atTop d₀] with d hd
    exact gram_base_box_lifts_add h hG hB hB' hd
  rw [← o.box_add_assoc (o.compatible_box kX o.compatible_left) kY,
    box_comm (mappedLift T d₀ baseSubmodule ⊞₂ mappedCorrection T D η l d₀) (mappedLift T d₀ otherSubmodule), ← o.box_add_assoc kY kX, e]

end AuxiliaryTheory.PrimeCoordinates.InvariantAction
