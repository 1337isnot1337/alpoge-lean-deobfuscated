/- Reading edition
Derives bounds for cone evaluations of tiered weights from vanishing-weight data modulo N1
when m is small compared with T^(1/1000), stated under the standard scale hypotheses.
-/

module

public import P.Zeta.N.NodeGradedFamiliesAndPrimeEvaluations
public import P.Zeta.F.FullRegimeScaledStack
public import P.Zeta.P.PascalShiftMatrixAlgebra
public import P.ZeroEstimates.M.MultiCoordinateLayeredConeProperties
public import P.ZeroEstimates.G.GeometricGridRectangleIntegrals

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.Full2.ConeApproximationAssembly
open ZetaTheory.Full2
open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZetaTheory.ProjectiveLineShells ZetaTheory.Filter

namespace TieredWeightModuli

theorem is_decreasing_profile_frame_weight (g : ExtendedGridPoint) {m n : ℕ} (hmn : m ≤ n) (i₀ kl logTwoSteps : ℕ) (α : CoordIndex2 1 m) :
    ZeroEstimates.IsDecreasingProfile n (BlockIndex3.tieredWeight g (κ := 1) i₀ kl logTwoSteps α) := by
  refine ⟨fun j => ?_, ?_, fun j μ => ?_, fun j hj => ?_⟩
  · unfold BlockIndex3.tieredWeight
    refine Finset.measurable_sum _ fun i _ => ?_
    exact measurable_const.mul ((measurable_const.indicator measurableSet_Ioc))
  · refine ⟨∑ i ∈ Finset.Ico (i₀ - kl) (i₀ + logTwoSteps), ((m : ℝ≥0) + 1), fun j μ => ?_⟩
    unfold BlockIndex3.tieredWeight
    refine Finset.sum_le_sum fun i _ => ?_
    have hind : (g.schemeTensor i).indicator (1 : ℝ → ℝ≥0) μ ≤ 1 := by
      by_cases h : μ ∈ g.schemeTensor i <;> simp [h]
    have hc : (if i₀ ≤ i then ((m - (α.2 : ℕ) - j : ℕ) : ℝ≥0) / (5 * m) else if j < m then 1 else 0) ≤
        (m : ℝ≥0) + 1 := by
      split_ifs
      · calc ((m - (α.2 : ℕ) - j : ℕ) : ℝ≥0) / (5 * m) ≤ ((m - (α.2 : ℕ) - j : ℕ) : ℝ≥0) := by
              rcases Nat.eq_zero_or_pos m with h0 | h0
              · simp [h0]
              · exact div_le_self (by positivity) (by
                  have : (1 : ℝ≥0) ≤ (m : ℝ≥0) := by exact_mod_cast h0
                  calc (1 : ℝ≥0) ≤ m := this
                    _ ≤ 5 * m := by nlinarith)
          _ ≤ (m : ℝ≥0) + 1 := by
              have : ((m - (α.2 : ℕ) - j : ℕ) : ℝ≥0) ≤ (m : ℝ≥0) := by exact_mod_cast (by omega)
              exact this.trans (le_add_of_nonneg_right zero_le_one)
      · exact le_add_of_nonneg_left (by positivity)
      · positivity
    calc _ ≤ ((m : ℝ≥0) + 1) * 1 := mul_le_mul' hc hind
      _ = _ := mul_one _
  · unfold BlockIndex3.tieredWeight
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (by positivity)
    split_ifs with h1
    · exact div_le_div_of_nonneg_right (by exact_mod_cast (by omega)) (by positivity)
    all_goals first | exact le_rfl | exact zero_le_one | (exfalso; omega)
  · funext μ
    unfold BlockIndex3.tieredWeight
    refine Finset.sum_eq_zero fun i _ => ?_
    have h1 : m - (α.2 : ℕ) - j = 0 := by omega
    have h2 : ¬ j < m := by omega
    simp [h1, h2]

theorem frame_weight_apply (g : ExtendedGridPoint) {m : ℕ} (i₀ kl logTwoSteps : ℕ) (α : CoordIndex2 1 m) (j : ℕ) (μ : ℝ) :
    BlockIndex3.tieredWeight g (κ := 1) i₀ kl logTwoSteps α j μ ≤ 1 := by
  have hcf : ∀ i, (if i₀ ≤ i then ((m - (α.2 : ℕ) - j : ℕ) : ℝ≥0) / (5 * m) else if j < m then 1 else 0) ≤ 1 := by
    intro i
    split_ifs
    · refine div_le_one_of_le₀ ?_ (zero_le)
      have h1 : ((m - (α.2 : ℕ) - j : ℕ) : ℝ≥0) ≤ (m : ℝ≥0) := by
        exact_mod_cast (by omega : m - (α.2 : ℕ) - j ≤ m)
      exact h1.trans (le_mul_of_one_le_left (zero_le) (by norm_num))
    · exact le_rfl
    · exact zero_le_one
  by_cases hμ : ∃ i ∈ Finset.Ico (i₀ - kl) (i₀ + logTwoSteps), μ ∈ g.schemeTensor i
  · obtain ⟨i, hi, hiSpec⟩ := hμ
    unfold BlockIndex3.tieredWeight
    rw [Finset.sum_eq_single i]
    · rw [Set.indicator_of_mem hiSpec, Pi.one_apply, mul_one]
      exact hcf i
    · intro b _ hb
      have : μ ∉ g.schemeTensor b := fun h => Set.disjoint_left.mp (g.grid_intervals_disjoint hb) h hiSpec
      rw [Set.indicator_of_notMem this, mul_zero]
    · intro h
      exact absurd hi h
  · have h0 : BlockIndex3.tieredWeight g (κ := 1) i₀ kl logTwoSteps α j μ = 0 := by
      unfold BlockIndex3.tieredWeight
      refine Finset.sum_eq_zero fun i hi => ?_
      have : μ ∉ g.schemeTensor i := fun h => hμ ⟨i, hi, h⟩
      rw [Set.indicator_of_notMem this, mul_zero]
    rw [h0]
    exact zero_le_one

end TieredWeightModuli

theorem tieredWeight_moduli_bounds {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} (hScaled8 : PrimePowerApproximation.isAdmissible2 sc) (g : ExtendedGridPoint) {m : ℕ} (hmn : m ≤ sc.n)
    (hm : (5 * m : ℝ) + 4 ≤ sc.T ^ (1 / 1000 : ℝ)) (i₀ kl logTwoSteps : ℕ) {N₁ : ℕ} [NeZero N₁]
    (hFamily16 : ∀ α : Unit × Fin (m + 1), w.VanishingWeights sc N₁ (BlockIndex3.tieredWeight g (κ := 1) i₀ kl logTwoSteps ((0 : Fin 1), α.2)))
    (hN : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * N₁) (hLogNLe2 : Real.log N₁ ≤ sc.T ^ (1 / 1000 : ℝ)) :
    HasPrimewiseApproximation sc (sc.τ / sc.T) (StructuralData.smul (5 * m : ℝ≥0) (StructuralData.stack fun α => (hFamily16 α).toRationalApproximantFamily.toStructuralData))
      (fun P E => if h : 7 ≤ (P : ℕ) then ZeroEstimates.Cone.coneSum2 (w.sys P h) sc.n
        (fun i => (5 * m : ℝ≥0) • BlockIndex3.tieredWeight g (κ := 1) i₀ kl logTwoSteps ((0 : Fin 1), i)) (fun o i => E o ((), i)) else 0)
      (PrimePowerApproximation.lowDigitSum sc 6) ∧
    TransferCertificate.HasUniformPathApproximation (StructuralData.smul (5 * m : ℝ≥0) (StructuralData.stack fun α => (hFamily16 α).toRationalApproximantFamily.toStructuralData)) (sc.G ^ 4) (sc.G ^ 30) (1 / sc.T) := by
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hc' : ((5 * m : ℝ≥0) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by push_cast; linarith
  have hnm : (Fintype.card (Unit × Fin (m + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    simp only [Fintype.card_prod, Fintype.card_unit, Fintype.card_fin, one_mul]
    push_cast
    linarith
  have hst : ∀ α : Unit × Fin (m + 1), ZeroEstimates.IsDecreasingProfile sc.n (BlockIndex3.tieredWeight g (κ := 1) i₀ kl logTwoSteps ((0 : Fin 1), α.2)) :=
    fun α => TieredWeightModuli.is_decreasing_profile_frame_weight g hmn i₀ kl logTwoSteps _
  obtain ⟨hFormula, hFormulaAux⟩ := GradedFlag.Approximation15.scaled_stack_full_regime_cert (w := w) (Φ := Unit) (r := m) hScaled8 N₁ (5 * m : ℝ≥0) hc'
    (a' := fun α => BlockIndex3.tieredWeight g (κ := 1) i₀ kl logTwoSteps ((0 : Fin 1), α.2)) hst
    (fun α j μ => TieredWeightModuli.frame_weight_apply g i₀ kl logTwoSteps _ j μ) hFamily16 hnm hN (fun _ => hLogNLe2)
  refine ⟨?_, hFormulaAux⟩
  intro X hX
  refine PrimeWeights2.ForMostGoodPrimes.mono sc.ω (hFormula X hX) le_rfl fun P _ h E hE hECondition => ?_
  have key : (if h : 7 ≤ (P : ℕ) then ZeroEstimates.Cone.coneSum2 (w.sys P h) sc.n
        (fun i => (5 * m : ℝ≥0) • BlockIndex3.tieredWeight g (κ := 1) i₀ kl logTwoSteps ((0 : Fin 1), i)) (fun o i => E o ((), i)) else 0) =
      (5 * m : ℝ≥0) • GradedFlag.nodeFrameSum P sc.n (fun (φ : Unit) (l : Fin (m + 1)) =>
        BlockIndex3.tieredWeight g (κ := 1) i₀ kl logTwoSteps ((0 : Fin 1), (φ, l).2)) E (some 0) := by
    unfold GradedFlag.nodeFrameSum
    split_ifs with h7
    · rw [Finset.univ_unique, finsetBoxSum_singleton]
      have hUnitSliceNondeg : Uniform2 fun o (l : Fin (m + 1)) => E o ((), l) :=
        Uniform2.reindex3 (E := fun α o => E o α) hE (i := fun l : Fin (m + 1) => ((), l))
          fun a b hab => congrArg Prod.snd hab
      have e0 : nodeShellPoint (w.sys P h7) sc.n (fun l => BlockIndex3.tieredWeight g (κ := 1) i₀ kl logTwoSteps ((0 : Fin 1), l))
          (fun o l => E o ((), l)) (some 0) =
          ZeroEstimates.Cone.coneSum2 (w.sys P h7) sc.n (fun l => BlockIndex3.tieredWeight g (κ := 1) i₀ kl logTwoSteps ((0 : Fin 1), l))
            (fun o l => E o ((), l)) := by
        simp only [nodeShellPoint, finiteShellPoint, binomialMatrix, Int.cast_zero, pascalShiftMatrix_zero, Matrix.one_mulVec]
      rw [e0]
      exact ZeroEstimates.Cone.cone_sum_smul (w.sys P h7) (fun i => hst ((), i)) _ hUnitSliceNondeg
    · rw [MetricCone.smul_zero2]
  beta_reduce
  rw [key]
  exact h E hE hECondition

end ZetaTheory.Full2.ConeApproximationAssembly
