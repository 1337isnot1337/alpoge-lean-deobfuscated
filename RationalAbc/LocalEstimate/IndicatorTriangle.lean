import RationalAbc.LocalEstimate.PairIndicators
import RationalAbc.LocalEstimate.TwoPointNoise

/-!
# Three indicator inputs

At 0 and infinity, two complementary subspaces already force the
first step to be top. Adding the third indicator can only increase it.
A two-column witness gives the second step. These two lower bounds
use up the entire first moment, so equality holds at every level.
Translating the inputs by minus one half then centres the output.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open RationalAbcReading.Lifts
open RationalAbcReading.LocalGeometry.LinearSystems
open LatticeFiltration

noncomputable section
namespace RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation.AtomRemoval

variable {K Y : Type} [Field K] [DecidableEq (OnePoint K)] [MetricSpace Y] [MetricCone Y]
  {M : ValuedSpace.{0} K} {J : ProjectiveInterpolation K M.UnitFiltration Y}

def nodes (K : Type) [Field K] [DecidableEq (OnePoint K)] : Finset (OnePoint K) :=
  {((1 : K) : OnePoint K), ((0 : K) : OnePoint K), .infty}

theorem nodes_card : (nodes K).card = 3 := by simp [nodes]

variable (integral : J.IntegralJetSteps) (mono : J.PreservesSteps) (mass : M.totalValue = 1)
  (Λ : OnePoint K → M.Sub Unit) (len : ∀ v, val (Λ v) = 1 / 2)
  (disjoint : Λ (0 : K) ⊓ Λ .infty = ⊥)
include integral mono mass len disjoint

-- Project 11 · P.M18442 · lines 45–61 and 69–74
theorem first_step (s : OnePoint K) :
    (J.interpolate (nodes K) (fun v => indicatorFiltration (Λ v)) s).step 1 = ⊤ := by
  let P : Finset (OnePoint K) := {((0 : K) : OnePoint K), .infty}
  let z := fun v => indicatorFiltration (Λ v)
  let z' := fun v => if v = ((1 : K) : OnePoint K) then 0 else z v
  have span : Λ (0 : K) ⊔ Λ .infty = ⊤ := by
    apply CompleteValuedLattice.eq_top_of_total_le
    have e := ValuedLattice.valuation_sup_add_inf (Λ (0 : K)) (Λ .infty)
    rw [disjoint, CompleteValuedLattice.val_bot, len, len] at e
    change M.totalValue ≤ _
    linarith only [e, mass]
  have low : J.interpolate (nodes K) z' s = const 1 := by
    change J.interpolate (insert ((1 : K) : OnePoint K) P) z' s = _
    rw [interpolate_insert_zero (J := J) P z' (v := ((1 : K) : OnePoint K)) (by simp [P]) (by simp [z'])]
    refine (J.interpolate_congr P z' z s ?_).trans (pair_indicators integral mass Λ span len s)
    intro v hv
    have ne : v ≠ ((1 : K) : OnePoint K) := by
      rintro rfl
      simp [P] at hv
    simp [z', ne]
  apply top_unique
  refine le_trans ?_ (mono (nodes K) z' z s ?_ 1)
  · rw [low, step_const_of_le le_rfl]
  · intro v _ a
    by_cases h : v = ((1 : K) : OnePoint K)
    · simp only [z', h, ite_true, z, step_zero, step_indicator]
      split_ifs <;> simp
    · simp [z', h]

-- Project 11 · P.M18442 · lines 66–86
theorem indicator_result (s : OnePoint K)
    (second : Λ s ≤ (J.interpolate (nodes K) (fun v => indicatorFiltration (Λ v)) s).step 2) :
    J.interpolate (nodes K) (fun v => indicatorFiltration (Λ v)) s =
      (indicatorFiltration (Λ s)).translate 1 := by
  have top := first_step integral mono mass Λ len disjoint s
  refine (eq_of_steps_and_firstMoment_ge (fun a => ?_) ?_).symm
  · rw [step_translate, step_indicator]
    split_ifs
    · exact top.ge.trans (anti _ (by linarith))
    · exact second.trans (anti _ (by linarith))
    · exact bot_le
  · have hm : totalValue (M.Sub Unit) = 1 := mass
    simp only [interpolate_firstMoment, firstMoment_translate, firstMoment_indicator, len,
      hm, Finset.sum_const, nsmul_eq_mul, nodes_card]
    norm_num

-- Project 11 · P.M18442 · lines 95–99
theorem centered_result (four : J.FourPointProbe) (s : OnePoint K)
    (second : Λ s ≤ (J.interpolate (nodes K) (fun v => indicatorFiltration (Λ v)) s).step 2) :
    J.interpolate (nodes K) (fun v => halfIndicator (Λ v)) s = halfIndicator (Λ s) := by
  have hm : totalValue (M.Sub Unit) = 1 := mass
  unfold halfIndicator
  rw [J.interpolate_translate four hm (nodes K) (fun v => indicatorFiltration (Λ v)) s
      (fun _ => -(1 / 2)), indicator_result integral mono mass Λ len disjoint s second,
    translate_translate, Finset.sum_const, nsmul_eq_mul, nodes_card]
  norm_num

end RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation.AtomRemoval
