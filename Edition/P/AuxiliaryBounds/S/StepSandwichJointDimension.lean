/- Reading edition
Under a step sandwich condition, bounds the dimension of the joint vertex subspace by its
length times the dimension of the sandwich subspace three steps earlier.
-/

module
public import P.AuxiliaryBounds.V.VertexSymmetricPowerSubobjects
import P.AuxiliaryBounds.J.JointVertexSubspaceDimension

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace ZeroEstimates.Field.IntegralControl.DimensionGrowth
open AuxiliaryTheory MetricCone PrimeCoordinates
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : LocalExpansionData L} {k : ℕ}

theorem dim_window_le (E : h.ExpansionData k) {s : Fin k → ℕ} {W : ℤ → h.W.M.Sub Unit}
    (hW : h.StepSandwich E s W) (hk : 1 ≤ k) (n : ℤ) :
    FiniteRankModel.size2 (ExpansionMatrix.jointVertexSub E s n (2 * ∑ v, s v + 1)) ≤ (2 * ∑ v, s v + 1) * FiniteRankModel.size2 (W (n - 3)) := by
  classical
  have hForAllLtMultiplicity : ∀ (v : Fin k) (m : ℤ) (i : ℕ), i < s v →
      FiniteRankModel.size2 ((E.z v).step ((m : ℝ) * s v - i)) ≤ FiniteRankModel.size2 (W (m - 2)) := by
    intro v m i hi
    apply FiniteRankModel.dim_mono
    have h1 : (E.z v).step ((m : ℝ) * s v - i) ≤ (E.z v).step (((m - 1 : ℤ) : ℝ) * s v) := by
      apply (E.z v).anti
      have : (i : ℝ) ≤ s v := by exact_mod_cast hi.le
      push_cast
      nlinarith
    have h2 := hW.ge v (m - 1)
    rw [show m - 1 - 1 = m - 2 by ring] at h2
    exact h1.trans h2
  have hsum : ∀ m : ℤ, n - 1 ≤ m →
      ∑ v, ∑ i ∈ Finset.range (s v), FiniteRankModel.size2 ((E.z v).step ((m : ℝ) * s v - i)) ≤
        (∑ v, (s v : ℝ)) * FiniteRankModel.size2 (W (n - 3)) := by
    intro m hm
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun v _ => ?_
    calc ∑ i ∈ Finset.range (s v), FiniteRankModel.size2 ((E.z v).step ((m : ℝ) * s v - i))
        ≤ ∑ i ∈ Finset.range (s v), FiniteRankModel.size2 (W (n - 3)) := by
          refine Finset.sum_le_sum fun i hi => ?_
          exact (hForAllLtMultiplicity v m i (Finset.mem_range.mp hi)).trans (FiniteRankModel.dim_mono (hW.anti (by omega)))
      _ = (s v : ℝ) * FiniteRankModel.size2 (W (n - 3)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hbot : FiniteRankModel.size2 (ExpansionMatrix.jointVertexSub E s (n - 2) 1) ≤ FiniteRankModel.size2 (W (n - 3)) := by
    let v0 : Fin k := ⟨0, hk⟩
    have hle : ExpansionMatrix.jointVertexSub E s (n - 2) 1 ≤ ExpansionMatrix.vertexSymPowSub E v0 ((n - 2) * s v0) 1 := iInf_le _ v0
    refine (FiniteRankModel.dim_mono hle).trans ?_
    unfold ExpansionMatrix.vertexSymPowSub
    rw [LocalModels.Truncation.dim_map_of_comap_bot (LocalModels.Truncation.comap_bot_of_det_ne_zero (LocalModels.det_symPowMatrix_ne_zero (E.det v0) 1)), LocalModels.rank_sigmaTensor,
      Fin.sum_univ_one]
    apply FiniteRankModel.dim_mono
    have h2 := hW.ge v0 (n - 2)
    rw [show n - 2 - 1 = n - 3 by ring] at h2
    convert h2 using 2
    push_cast
    simp
  have h1 := ExpansionMatrix.SylvesterBlock.dim_joint_sub_succ_le E s (n - 1) (∑ v, s v + 1)
  have h2 := ExpansionMatrix.SylvesterBlock.dim_joint_sub_succ_le E s (n - 2) 1
  rw [show n - 1 + 1 = n by ring] at h1
  rw [show n - 2 + 1 = n - 1 by ring, show 1 + ∑ v, s v = ∑ v, s v + 1 by ring] at h2
  rw [show 2 * ∑ v, s v + 1 = ∑ v, s v + 1 + ∑ v, s v by ring]
  have h3 := hsum n (by omega)
  have h4 := hsum (n - 1) le_rfl
  push_cast at h1 h2 h3 h4 ⊢
  nlinarith

end ZeroEstimates.Field.IntegralControl.DimensionGrowth
