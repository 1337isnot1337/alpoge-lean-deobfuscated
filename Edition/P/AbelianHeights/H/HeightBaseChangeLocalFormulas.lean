/- Reading edition
Rewrites archimedean logarithmic norm sums as real casts into extended reals and uses
local formulas to show the relative height is preserved under base change of models.
-/

module
public import P.AbelianHeights.T.TopFormDescentAndHeightCriteria

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open NumberField Module

private lemma coe_sum_ereal {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : EReal) = ∑ i ∈ s, (f i : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, EReal.coe_add, ih]

private lemma ereal_mul_neg_add {n : ℝ} (hn : 0 ≤ n) (a : ℝ) (x : EReal) :
    (n : EReal) * -(x + (a : EReal)) = -((n : EReal) * x + ((n * a : ℝ) : EReal)) := by
  rcases hn.eq_or_lt with rfl | hn
  · simp
  induction x using EReal.rec with
  | bot =>
    rw [EReal.bot_add, EReal.neg_bot, EReal.coe_mul_bot_of_pos hn, EReal.bot_add, EReal.neg_bot,
      EReal.coe_mul_top_of_pos hn]
  | top =>
    rw [EReal.top_add_coe, EReal.neg_top, EReal.coe_mul_bot_of_pos hn,
      EReal.coe_mul_top_of_pos hn, EReal.top_add_coe, EReal.neg_top]
  | coe x =>
    rw [← EReal.coe_add, ← EReal.coe_neg, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add,
      ← EReal.coe_neg, EReal.coe_eq_coe_iff]
    ring

variable {g : ℕ}

private lemma sum_log_archSqNorm_coe {K E : Type} [Field K] [NumberField K] [Field E] [Algebra K E]
    (m : ImportedTopFormModel K E g) (hm : m.Regular2) :
    ∑ s : K →+* ℂ, ((1 / 2 : ℝ) : EReal) * ENNReal.log (m.archSqNorm2 s) =
      ((∑ s : K →+* ℂ, 1 / 2 * Real.log (m.archSqNorm2 s).toReal : ℝ) : EReal) := by
  rw [coe_sum_ereal]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [ENNReal.log_pos_real (hm s).1.ne' (hm s).2.ne, ← EReal.coe_mul]

public theorem height_base_change_of_local : heightBaseChangeOfLocalFormulas := by
  intro hApprox hSlotCard hValuationData g K L E E' _ _ _ _ _ _ _ _ _ φ hφ hE m m' hm hm' hCoord hcoeff hSup
  have hfin : m'.finLogNormSum2 = ((finrank K L : ℝ) : EReal) * m.finLogNormSum2 :=
    hSlotCard K L m.finLogNorm2 m'.finLogNorm2 fun w w' hw =>
      hApprox g K L E E' φ hφ hE m m' hm hm' hCoord hcoeff w w' hw
  have hLogSum3 : ∑ s : L →+* ℂ, 1 / 2 * Real.log (m'.archSqNorm2 s).toReal =
      (finrank K L : ℝ) * ∑ s : K →+* ℂ, 1 / 2 * Real.log (m.archSqNorm2 s).toReal := by
    simp_rw [hSup]
    exact hValuationData K L fun t => 1 / 2 * Real.log (m.archSqNorm2 t).toReal
  unfold ImportedTopFormModel.relFaltingsHeight2
  rw [sum_log_archSqNorm_coe m hm, sum_log_archSqNorm_coe m' hm', hLogSum3, hfin,
    ereal_mul_neg_add (Nat.cast_nonneg _)]

end ArithmeticCore.AbelianHeights2
