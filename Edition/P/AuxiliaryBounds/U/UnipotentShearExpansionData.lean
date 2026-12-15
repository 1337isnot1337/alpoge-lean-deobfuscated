/- Reading edition
Builds expansion data from unipotent integer shear matrices, shows the generic fiber is
finite basic, integer stepped and sums first moments, and bounds the resulting expansion
quantity explicitly.
-/

module
public import P.AuxiliaryBounds.G.GaloisTwistedRationalApproximantFamilies
public import P.AuxiliaryBounds.S.ShearMatrixInterpolationBounds
public import P.AuxiliaryBounds.F.FiltrationDegreeEstimates
public import P.AuxiliaryBounds.A.AdaptedSectionFiniteness
public import P.Auxiliary.S.SupportFiltrationGenericFiberEstimates

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open scoped NumberField
noncomputable section
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory ZeroEstimates.Field
namespace UnipotentExpansion

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem branch_space_injective (k : ℕ) : Function.Injective fun v : Fin k => ((PrimeCoordinates.Branch2.branchSpace k v : ℤ) : L) := by
  intro a b h
  simp only [PrimeCoordinates.Branch2.branchSpace, Int.cast_neg, Int.cast_natCast, neg_inj, Nat.cast_inj] at h
  exact Fin.ext h

def unipotentExpansionData (w : Setup2 L) {k : ℕ} (hk : 1 ≤ k) (z : Fin k → w.W.M.F) (R : ℕ) (hf : ∀ v, w.isFiniteBasic (z v))
    (hz : ∀ v, LocalModels.IsIntegerStep (z v) R) : w.ExpansionData k where
  toData2 := PrimeCoordinates.Branch2.chartData (branch_space_injective k) z R hz
  mappedLift v := !![1, ((v : ℕ) : 𝓞 L); 0, 1]
  cast v := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [PrimeCoordinates.Branch2.chartData, intMatrixCast, toF]
  one v := by simp [Matrix.det_fin_two]
  fin := hf
  H := k
  one_le := hk
  bound v i j := by
    have hVCastLeK : ((v : ℕ) : ℝ) ≤ k := by exact_mod_cast v.2.le
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    fin_cases i <;> fin_cases j
    · simpa using (show NumberField.house (((1 : ℤ) : L)) ≤ k by rw [NumberField.house_intCast]; simpa using hk')
    · simpa using (show NumberField.house ((((v : ℕ) : ℤ) : L)) ≤ k by rw [NumberField.house_intCast]; simpa using hVCastLeK)
    · simpa using (show NumberField.house (((0 : ℤ) : L)) ≤ k by rw [NumberField.house_intCast]; simp)
    · simpa using (show NumberField.house (((1 : ℤ) : L)) ≤ k by rw [NumberField.house_intCast]; simpa using hk')

theorem genericFiber_props_unipotent (w : Setup2 L) {k : ℕ} (E : w.ExpansionData k) (hg : ∀ v, E.mappedLift v = !![1, ((v : ℕ) : 𝓞 L); 0, 1])
    {Q : ℕ} (hQ : 1 ≤ Q) :
    w.isFiniteBasic (E.eval2 ((Q : L), 1)) ∧ LocalModels.IsIntegerStep (E.eval2 ((Q : L), 1)) E.degree2 ∧
      (E.eval2 ((Q : L), 1)).mean2 = ∑ v, (E.z v).mean2 := by
  have hoff : E.IsAdapted ((Q : L), 1) := FiltrationDegree.isAdapted_unipotent_pair w.toLocalExpansionData E hg hQ
  have hp0 : ((Q : L), (1 : L)) ≠ 0 := hoff.1
  refine ⟨AdaptedSectionFiniteness.finite_basic_data_fiber w.toLocalExpansionData E hoff, ?_, ?_⟩
  · rw [← LocalModels.Data2.supportFiltration_eval_of_adapted _ hoff]; exact LocalModels.Data2.supportFiltration_eval_boundedBy _ hp0
  · rw [← LocalModels.Data2.supportFiltration_eval_of_adapted _ hoff]; exact LocalModels.Data2.supportFiltration_degree_eq_sum _ hp0

theorem expansion_bound_unipotent (w : Setup2 L) {k : ℕ} (E : w.ExpansionData k) {R Q : ℕ} {z : w.W.M.F} {l B' : ℝ} (hOneLe29 : 1 ≤ k)
    (hOneLeQ7 : 1 ≤ Q) (hTotalRadiusEq2 : (E.degree2 : ℝ) = k * R) (hH : E.H = k) (hDz : ∀ v, w.negativeDegreeIntegral (E.z v) = w.negativeDegreeIntegral z)
    (hHeightBound30 : w.negativeDegreeIntegral z ≤ l * B') (hMulBoundNonneg : 0 ≤ l * B') (hc0 : 0 ≤ w.supportedSet) :
    w.nodeHeightBudget w.supportedSet E (Q + k) ≤ w.supportedSet / 1000 * (2000 * ((k : ℝ) * R + 1) ^ 2 * ((k : ℝ) * (l * B') + ((k : ℝ) * R + 1) ^ 2 *
      (Real.log (2 * (k : ℝ) * ((k : ℝ) * R + 1)) + Real.log Q + Real.log k))) := by
  have hOneLeKCast : (1 : ℝ) ≤ k := by exact_mod_cast hOneLe29
  have hQR : (1 : ℝ) ≤ Q := by exact_mod_cast hOneLeQ7
  have hRCastNonneg : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have hLogKNonneg : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg hOneLeKCast
  have hLogQNonneg : 0 ≤ Real.log (Q : ℝ) := Real.log_nonneg hQR
  unfold LocalExpansionData.nodeHeightBudget
  rw [Finset.sum_congr rfl (fun v _ => hDz v), Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, hTotalRadiusEq2, hH]
  have hK1 : (1 : ℝ) ≤ (k : ℝ) * R + 1 := by nlinarith
  have hTwoLeProduct : (2 : ℝ) ≤ 2 * (k : ℝ) * ((k : ℝ) * R + 1) := by nlinarith
  have hLogTwoLeLogProduct : Real.log 2 ≤ Real.log (2 * (k : ℝ) * ((k : ℝ) * R + 1)) := Real.log_le_log (by norm_num) hTwoLeProduct
  have hLogProductNonneg : 0 ≤ Real.log (2 * (k : ℝ) * ((k : ℝ) * R + 1)) := le_trans (Real.log_nonneg (by norm_num)) hLogTwoLeLogProduct
  have hLogAddLeSum : Real.log ((Q + k : ℕ) : ℝ) ≤ Real.log 2 + Real.log Q + Real.log k := by
    rw [← Real.log_mul (by norm_num) (by linarith), ← Real.log_mul (by positivity) (by linarith)]
    apply Real.log_le_log (by positivity)
    push_cast
    nlinarith
  have hLogQAddKNonneg : 0 ≤ Real.log ((Q + k : ℕ) : ℝ) := Real.log_nonneg (by norm_cast; omega)
  have hMulLogAddLe : ((k : ℝ) * R + 1) * Real.log ((Q + k : ℕ) : ℝ) ≤
      ((k : ℝ) * R + 1) ^ 2 * (Real.log (2 * (k : ℝ) * ((k : ℝ) * R + 1)) + Real.log Q + Real.log k) := by
    have h1 : ((k : ℝ) * R + 1) * Real.log ((Q + k : ℕ) : ℝ) ≤ ((k : ℝ) * R + 1) ^ 2 * Real.log ((Q + k : ℕ) : ℝ) := by
      have : (k : ℝ) * R + 1 ≤ ((k : ℝ) * R + 1) ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_right this hLogQAddKNonneg
    have h2 : ((k : ℝ) * R + 1) ^ 2 * Real.log ((Q + k : ℕ) : ℝ) ≤
        ((k : ℝ) * R + 1) ^ 2 * (Real.log (2 * (k : ℝ) * ((k : ℝ) * R + 1)) + Real.log Q + Real.log k) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have hKMulLeKLB : (k : ℝ) * w.negativeDegreeIntegral z ≤ k * (l * B') := mul_le_mul_of_nonneg_left hHeightBound30 (by positivity)
  have hKLBNonneg : 0 ≤ (k : ℝ) * (l * B') := mul_nonneg (by positivity) hMulBoundNonneg
  have hSqMulLogSumNonneg : 0 ≤ ((k : ℝ) * R + 1) ^ 2 * (Real.log (2 * (k : ℝ) * ((k : ℝ) * R + 1)) + Real.log Q + Real.log k) := by
    positivity
  have hCombinedLogEstimate : (k : ℝ) * w.negativeDegreeIntegral z + ((k : ℝ) * R + 1) ^ 2 * Real.log (2 * (k : ℝ) * ((k : ℝ) * R + 1)) +
      ((k : ℝ) * R + 1) * Real.log ((Q + k : ℕ) : ℝ) ≤
      2 * ((k : ℝ) * (l * B') + ((k : ℝ) * R + 1) ^ 2 *
        (Real.log (2 * (k : ℝ) * ((k : ℝ) * R + 1)) + Real.log Q + Real.log k)) := by
    have h3 : ((k : ℝ) * R + 1) ^ 2 * Real.log (2 * (k : ℝ) * ((k : ℝ) * R + 1)) ≤
        ((k : ℝ) * R + 1) ^ 2 * (Real.log (2 * (k : ℝ) * ((k : ℝ) * R + 1)) + Real.log Q + Real.log k) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have hK2 : 0 ≤ w.supportedSet * ((k : ℝ) * R + 1) ^ 2 := by positivity
  calc w.supportedSet * ((k : ℝ) * R + 1) ^ 2 * ((k : ℝ) * w.negativeDegreeIntegral z + ((k : ℝ) * R + 1) ^ 2 *
        Real.log (2 * (k : ℝ) * ((k : ℝ) * R + 1)) + ((k : ℝ) * R + 1) * Real.log ((Q + k : ℕ) : ℝ))
      ≤ w.supportedSet * ((k : ℝ) * R + 1) ^ 2 * (2 * ((k : ℝ) * (l * B') + ((k : ℝ) * R + 1) ^ 2 *
        (Real.log (2 * (k : ℝ) * ((k : ℝ) * R + 1)) + Real.log Q + Real.log k))) :=
        mul_le_mul_of_nonneg_left hCombinedLogEstimate hK2
    _ = _ := by ring

end UnipotentExpansion
end ZeroEstimates.Field.Quantitative2
