/- Reading edition
For nondegenerate labels and a small target alphabet, the Gram pairing of vanishing weight
vectors against partition elements is stable across choices up to 40·e·√T.
-/

module
public import P.AuxiliaryBounds.C.CrossEnergyAndGramComparisons

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open scoped NNReal BigOperators
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

theorem gram_partition_le (w : Setup2) {sc : InfiniteDepthScaling} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J J' : w.VanishingWeights sc q a)
    {X X' : SampleDomain → ZMod q} (hX : Uniform2 X) (hX' : Uniform2 X') {Γ : Type} [Fintype Γ]
    (f : ZMod q → Γ) (hf : Real.log (Fintype.card Γ) ≤ sc.T) :
    pairing2 (J.Y X) (partitionValue w.A.toEquivariantModel (f ∘ X)) ≤ pairing2 (J'.Y X') (partitionValue w.A.toEquivariantModel (f ∘ X')) + 40 * sc.e * √sc.T := by
  have hGramPartitionEq : pairing2 (J.Y X) (partitionValue w.A.toEquivariantModel (f ∘ X)) = pairing2 (J.Y X') (partitionValue w.A.toEquivariantModel (f ∘ X')) :=
    Eqv.inner_eq_integral_mul (x := J.Y) (y := fun E : SampleDomain → ZMod q => partitionValue w.A.toEquivariantModel (f ∘ E)) J.eqv
      (fun g E hE => smul_partitionElement g (hE.1.comp f)) hX' hX
  have hpr : prob (fun ω => lift2 X' ω ≠ lift2 X' ω) ≤ sc.τ / 2 := by
    have h0 : prob (fun ω => lift2 X' ω ≠ lift2 X' ω) = 0 := by simp [prob]
    rw [h0]; linarith [sc.eps_pos]
  have hdist : dist (J.Y X') (J'.Y X') ≤ 20 * sc.e := Setup2.VanishingWeights.dist_le_of_small_disagreement w J J' hX' hX' hpr
  have hH : H (f ∘ X') ≤ sc.T := by
    have h1 : H (f ∘ X') ≤ H X' := entropy_le_of_measurable hX'.1 (fun ω ω' h => by simp [Function.comp, h])
    rw [hX'.H, ZMod.card] at h1
    exact h1.trans J.q_le
  have hTNonneg : 0 ≤ sc.T := by linarith [sc.hundred_le_T]
  have hPartitionNormLeSqrtT : norm2 (partitionValue w.A.toEquivariantModel (f ∘ X')) ≤ √sc.T := by
    rw [← Real.sqrt_sq (normOf_nonneg _), normFromZero_partitionElement_sq (hX'.1.comp f)]
    exact Real.sqrt_le_sqrt hH
  have hsub : |pairing2 (partitionValue w.A.toEquivariantModel (f ∘ X')) (J.Y X') - pairing2 (partitionValue w.A.toEquivariantModel (f ∘ X')) (J'.Y X')| ≤
      norm2 (partitionValue w.A.toEquivariantModel (f ∘ X')) * dist (J.Y X') (J'.Y X') := abs_inner_sub_le_norm_mul_dist _ _ _
  rw [inner_comm (partitionValue _ _) (J.Y X'), inner_comm (partitionValue _ _) (J'.Y X')] at hsub
  have he : 0 ≤ sc.e := sc.tPowInvPos.le
  have hs : 0 ≤ √sc.T := Real.sqrt_nonneg _
  have hNormMulDistLe : norm2 (partitionValue w.A.toEquivariantModel (f ∘ X')) * dist (J.Y X') (J'.Y X') ≤ √sc.T * (20 * sc.e) :=
    mul_le_mul hPartitionNormLeSqrtT hdist dist_nonneg hs
  have := (le_abs_self _).trans hsub
  rw [hGramPartitionEq]
  nlinarith [mul_nonneg he hs]

end ZeroEstimates
