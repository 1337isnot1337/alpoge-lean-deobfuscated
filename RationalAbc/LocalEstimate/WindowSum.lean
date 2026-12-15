import RationalAbc.LocalEstimate.WindowMoments
import RationalAbc.LocalEstimate.TripleColumns
import RationalAbc.LocalEstimate.IntegralClosure

/-!
# The energy that pays for the coefficient losses

Reflection pairs the steps of the first two flags into complements.
Their first moments cancel. Thus, if an output filtration has the sum
of all three first moments, only the squared norms survive when we
subtract its triangular dimension formula from the one for the third
input. The dimension comparison below is needed only up to length 6R.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/
open RationalAbcReading.Lifts RationalAbcReading.Lifts.MetricCone

open scoped NNReal
open RationalAbcReading.LocalGeometry.LinearSystems
open SubmoduleModel Coordinates.GaussianGrid ValuedSpace LatticeFiltration
noncomputable section
namespace RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation
open WeightWindow
variable {K : Type} [Field K] {M : ValuedSpace.{0} K}

namespace IntegralTriple
variable (T : IntegralTriple M)

-- Project 11 · P.M17080 · lines 87–102
theorem firstMoment_cancel : T.x₀.firstMoment + T.x'.firstMoment = 0 := by
  have h₀ := T.int₀.firstMoment_sum
  have h' := T.intInf.firstMoment_sum
  simp only [val_eq_dim] at h₀ h'
  rw [← Finset.sum_range_reflect] at h'
  have sum : ∑ i ∈ Finset.range (2 * T.R), subspaceLength (T.x₀.step (T.R - i)) +
      ∑ i ∈ Finset.range (2 * T.R), subspaceLength (T.x'.step (T.R - (2 * T.R - 1 - i : ℕ))) = 2 * T.R * (totalValue (M.Sub Unit)) := by
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl (g := fun _ => (totalValue (M.Sub Unit))) fun i hi => ?_]
    · simp
    · have hi := Finset.mem_range.1 hi
      have h := T.compl (T.R - i)
      have e : ((2 * T.R - 1 - i : ℕ) : ℝ) = 2 * T.R - 1 - i := by
        rw [Nat.sub_sub, Nat.cast_sub (by omega)]; push_cast; ring
      rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast,
        show 1 - ((T.R : ℝ) - i) = T.R - (2 * T.R - 1 - i) by ring, ← e] at h
      rw [← length_modular, h.sup_eq_top, h.inf_eq_bot, dim_bot, add_zero, show subspaceLength (⊤ : M.Sub Unit) = totalValue (M.Sub Unit) from rfl]
  linarith

-- Project 11 · P.M17080 · lines 175–191, with the output properties
-- from P.M07097 lines 35–55 exposed individually.
theorem lossSum_le_energy {z : M.UnitFiltration} (hz : IntegralLevels z (3 * T.R))
    (moment : z.firstMoment = T.x₀.firstMoment + T.x'.firstMoment + T.x₁.firstMoment)
    (dimensions : ∀ e : ℕ, e ≤ 2 * (3 * T.R) →
      ∑ j ∈ Finset.range e, subspaceLength (z.step ((3 * T.R : ℕ) - j)) ≤
        subspaceLength (T.jets e)) :
    T.lossSum ≤ (coneNorm T.x₁ ^ 2 - coneNorm z ^ 2) / 2 := by
  have small := T.int₁.mono (by omega : T.R ≤ 3 * T.R)
  have hm := hz.triangle
  have h₁ := small.triangle
  simp only [val_eq_dim] at hm h₁
  rw [moment, T.firstMoment_cancel, zero_add] at hm
  refine T.lossSum_le.trans ?_
  simp only [lengthLoss, Finset.sum_sub_distrib]
  rw [h₁]
  apply le_trans (sub_le_sub_left (Finset.sum_le_sum
    (s := Finset.range (2 * (3 * T.R))) fun e he => dimensions (e + 1) (Finset.mem_range.1 he)) _)
  rw [hm]
  apply le_of_eq; ring

end IntegralTriple

end RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation
