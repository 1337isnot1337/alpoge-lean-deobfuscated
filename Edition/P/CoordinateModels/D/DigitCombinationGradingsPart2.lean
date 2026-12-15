/- Reading edition
Shows that the p-power multiples relate gradings at different depths through tagged slot
indices and that projecting a deeper grading onto truncated digits recovers the shallower
grading.
-/

module
public import P.CoordinateModels.W.WindowSchemeGeneratorConePart2
import P.CoordinateModels.D.DigitShearTripleAssociativityPart2
import P.CoordinateModels.D.DigitSplitIndependenceNormBoundPart2
import P.PrimeCoordinates.B.BoxSumAndIndependenceToolkitPart2

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels
open MetricCone PrimeCoordinates
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {D : WeightedSupportSystem W} [W.IsDense] (S : Scheme2 D) {γ : ℝ → ℝ≥0}
  {n i j j' : ℕ}
namespace Scheme2

private theorem generator_digit_relation_pow (hγ : isWindowWeight p γ) (hj : j ≤ n) (hj' : j' ≤ n) (h : j ≤ j' + i) :
    DigitCombination.TaggedSlotIndex ((p : ZMod (p ^ n)) ^ i) (S.G γ n j) (S.G γ n j') := by
  induction i generalizing j' with
  | zero => simpa using S.sh γ n j j' 0 hγ hj hj' (by simpa using h)
  | succ i ih =>
    have hk : min (j' + 1) n ≤ n := min_le_right _ _
    have low := ih hk (by omega)
    rw [pow_succ]
    exact ControlledApproxOps.shear_compatible_mul (S.up_symmetric hγ hj) (S.up_symmetric hγ hk) (S.up_symmetric hγ hj').eqv low
      (by simpa using S.sh γ n _ j' 1 hγ hk hj' (by simp))

theorem generator_digit_relation_pow_mul (hγ : isWindowWeight p γ) (hj : j ≤ n) (hj' : j' ≤ n) (h : j ≤ j' + i) (χ : ZMod (p ^ n)) :
    DigitCombination.TaggedSlotIndex ((p : ZMod (p ^ n)) ^ i * χ) (S.G γ n j) (S.G γ n j') :=
  (S.generator_digit_relation_pow hγ hj hj' h).mul χ

theorem stabilizerProj_generator_succ (hγ : isWindowWeight p γ) (hj : j + 1 ≤ n) {E : SampleDomain → ZMod (p ^ n)} (hE : Uniform2 E) :
    stabilizerProj (reduce2 p j ∘ E) (S.G γ n (j + 1) E) = S.G γ n j E := by
  have hL : Uniform2 (reduce2 p (j + 1) ∘ E) := hE.comp (balanced_reduce hj)
  have hCompSuccEq : reduce2 p j ∘ (reduce2 p (j + 1) ∘ E) = reduce2 p j ∘ E :=
    funext fun ω => reduce_reduce j.le_succ hj (E ω)
  have le := ControlledApproxOps.norm_prefix_stabilizerProj_le (D := D) (γ := fun _ => γ) (fun _ => hγ.1) hL
    ((S.symmetric2 γ (j + 1) hγ).eqv.perm_apply_eq_of_fixes_torsion hL) (S.controlled_approx_of_same_point γ (j + 1) _ hγ hL)
  rw [hCompSuccEq, ← (S.controlled_approx_of_same_point γ j _ hγ (hE.comp (balanced_reduce (by omega)))).extendedGroupLaw.2.1] at le
  have ge := (subcone_projection_estimates (stabilizer_fixed_closed_subcone (X := W.M.F) (reduce2 p j ∘ E)).1 (stabilizer_fixed_closed_subcone _).2
    (S.G γ n (j + 1) E)).2.2.1 _ (S.generator_fixed_by_reduced_stabilizer hγ (by omega) hE)
  have gram := S.gram γ γ n (j + 1) j E hγ hγ hj (by omega) hE
  have sq := S.gram γ γ n j j E hγ hγ (by omega) (by omega) hE
  rw [min_eq_right j.le_succ] at gram
  exact WeightedDigitApproximation.eq_of_norm_le_and_sq_le_gram le (by rw [← inner_self, sq, min_self, ← gram]; exact ge)

end Scheme2
end AuxiliaryTheory.CoordinateModels
