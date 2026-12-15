/- Reading edition
Computes dimensions of three two-step subspace chains and bounds the unit-radius pullback
degree difference using node height and squared filtration norms.
-/

module

public import P.Zeta.N.NodePolynomialJetCoordinateMaps
public import P.Zeta.P.PaddedStepFamilyJetPullback
public import P.Zeta.A.AdjustedDegreeLipschitzEstimate
public import P.Zeta.S.StepDimensionNormBound
public import P.Auxiliary.R.RelativeSizeCalculusDimension

@[expose] public section

noncomputable section

namespace ZetaTheory.Probabilistic

open AuxiliaryTheory AuxiliaryTheory.ArithmeticModel AuxiliaryTheory.LocalModels Matrix Polynomial MetricCone

namespace NodeDegreeBounds

namespace UnitRadius

variable {A : ArithmeticModel} {k : ℕ}

theorem dim_stackJetSubspaces {b : ℕ} (U : Fin k → Fin (2 * b) → A.M.Sub Unit) :
    FiniteRankModel.size2 (stackJetSubspaces U) = ∑ v, ∑ m, FiniteRankModel.size2 (U v m) := by
  unfold stackJetSubspaces
  rw [FiniteRankModel.dim_prod]
  simp only [LocalModels.rank_sigmaTensor]

theorem sum_fin_two_mul_one (f : Fin (2 * 1) → ℝ) : ∑ m, f m = f ⟨0, by norm_num⟩ + f ⟨1, by norm_num⟩ :=
  Fin.sum_univ_two f

def zeroStepChain (z : Fin k → A.M.F) : Fin k → Fin (2 * 1) → A.M.Sub Unit :=
  fun v m => if (m : ℕ) = 0 then ⊥ else (z v).step 0

def bottomTopChain : Fin k → Fin (2 * 1) → A.M.Sub Unit :=
  fun _ m => if (m : ℕ) = 0 then ⊥ else ⊤

def unitRadiusChain (z : Fin k → A.M.F) : Fin k → Fin (2 * 1) → A.M.Sub Unit :=
  fun v m => (z v).step (((1 : ℕ) : ℝ) - m)

theorem jetSpace_one_eq_stack (z : Fin k → A.M.F) : stackedShiftedSteps z 1 = stackJetSubspaces (unitRadiusChain z) := rfl

theorem unit_chain_dimensions (z : Fin k → A.M.F) :
    FiniteRankModel.size2 (stackJetSubspaces (unitRadiusChain z)) = ∑ v, (FiniteRankModel.size2 ((z v).step 1) + FiniteRankModel.size2 ((z v).step 0)) ∧
    FiniteRankModel.size2 (stackJetSubspaces (zeroStepChain z)) = ∑ v, FiniteRankModel.size2 ((z v).step 0) ∧
    FiniteRankModel.size2 (stackJetSubspaces (bottomTopChain (A := A) (k := k))) = ∑ _v : Fin k, (1 : ℝ) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [dim_stackJetSubspaces]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [sum_fin_two_mul_one]
    simp [unitRadiusChain]
  · rw [dim_stackJetSubspaces]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [sum_fin_two_mul_one]
    simp [zeroStepChain, FiniteRankModel.dim_bot]
  · rw [dim_stackJetSubspaces]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [sum_fin_two_mul_one]
    simp [bottomTopChain, FiniteRankModel.dim_bot, FiniteRankModel.dim_top, A.toEquivariantModel.mass]

theorem dim_step_le_one (y : A.M.F) (a : ℝ) : FiniteRankModel.size2 (y.step a) ≤ 1 := by
  calc FiniteRankModel.size2 (y.step a) ≤ FiniteRankModel.size2 (⊤ : A.M.Sub Unit) := FiniteRankModel.dim_mono le_top
    _ = 1 := by simp [FiniteRankModel.dim_top, A.toEquivariantModel.mass]

theorem monotone_jet_families (z : Fin k → A.M.F) (hz : ∀ v, A.isFiniteBasic (z v)) :
    (∀ v, Monotone (unitRadiusChain z v)) ∧ (∀ v, Monotone (zeroStepChain z v)) ∧ (∀ v, Monotone (bottomTopChain (A := A) (k := k) v)) ∧
    (∀ v m, zeroStepChain z v m ≤ unitRadiusChain z v m) ∧ (∀ v m, zeroStepChain z v m ≤ bottomTopChain (A := A) (k := k) v m) ∧
    (∀ v m, A.Generated (unitRadiusChain z v m)) ∧ (∀ v m, A.Generated (zeroStepChain z v m)) ∧ (∀ v m, A.Generated (bottomTopChain (A := A) (k := k) v m)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v m m' h
    show (z v).step _ ≤ (z v).step _
    apply (z v).anti
    have : ((m : ℕ) : ℝ) ≤ ((m' : ℕ) : ℝ) := by exact_mod_cast h
    linarith
  · intro v m m' h
    have h' : (m : ℕ) ≤ m' := h
    simp only [zeroStepChain]
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact bot_le
    · omega
    · exact le_rfl
  · intro v m m' h
    have h' : (m : ℕ) ≤ m' := h
    simp only [bottomTopChain]
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact bot_le
    · omega
    · exact le_rfl
  · intro v m
    simp only [zeroStepChain, unitRadiusChain]
    split_ifs with h1
    · exact bot_le
    · apply (z v).anti
      have : (1 : ℝ) ≤ ((m : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h1
      push_cast
      linarith
  · intro v m
    simp only [zeroStepChain, bottomTopChain]
    split_ifs
    · exact le_rfl
    · exact le_top
  · intro v m
    exact (hz v).2 _
  · intro v m
    simp only [zeroStepChain]
    split_ifs
    · exact ArithmeticModel.generated_bot
    · exact (hz v).2 _
  · intro v m
    simp only [bottomTopChain]
    split_ifs
    · exact ArithmeticModel.generated_bot
    · exact ArithmeticModel.generated_top

end UnitRadius

open UnitRadius

theorem adjustedDegree_one_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : ArithmeticModel) (d : DegreeTheory A) (k : ℕ) (node : Fin k → ℤ) (H R : ℕ)
    (z : Fin k → A.M.F), Function.Injective node → 1 ≤ H → (∀ v, |node v| ≤ H) → (∀ v, A.isFiniteBasic (z v)) →
    (∀ v, IsIntegerStep (z v) R) →
      pullDegreeDefect node d 1 (stackedShiftedSteps z 1) ≤ C * k * Real.log (2 * H) * ∑ v, norm2 (z v) ^ 2 + C * sizeLogCost (6 * k) := by
  obtain ⟨C0, hC0Bound⟩ := exists_degree_difference_bound
  refine ⟨2 * max C0 0, by positivity, fun A d k node H R z hinj hH hNodeCondition hz hR => ?_⟩
  have hOneLeH : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hLogTwoHNonneg : 0 ≤ Real.log (2 * H) := Real.log_nonneg (by linarith)
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hSixKTermNonneg : 0 ≤ sizeLogCost (6 * k) := sizeLogCost_nonneg _
  have hMaxC0Nonneg : 0 ≤ max C0 0 := le_max_right _ _
  have hC0LeMax : C0 ≤ max C0 0 := le_max_left _ _
  obtain ⟨hPowLeS, hmM, hBLe, hLeOne, hMapLe, hwAux, hMAux, hwB⟩ := monotone_jet_families z hz
  have h1 := hC0Bound A d k node H 1 (unitRadiusChain z) (zeroStepChain z) hinj hH hNodeCondition le_rfl hPowLeS hmM hLeOne hwAux hMAux
  have h2 := hC0Bound A d k node H 1 (bottomTopChain (A := A)) (zeroStepChain z) hinj hH hNodeCondition le_rfl hBLe hmM hMapLe hwB hMAux
  have h0 : pullDegreeDefect node d 1 (stackJetSubspaces (bottomTopChain (A := A) (k := k))) = 0 := adjusted_degree_trivial_eq_zero node d hinj
  obtain ⟨hFirstEq2, hSecondEq, hBoundAux⟩ := unit_chain_dimensions z
  rw [hFirstEq2, hSecondEq] at h1
  rw [hBoundAux, hSecondEq] at h2
  have hA : ∑ v, (FiniteRankModel.size2 ((z v).step 1) + FiniteRankModel.size2 ((z v).step 0)) - ∑ v, FiniteRankModel.size2 ((z v).step 0) =
      ∑ v, FiniteRankModel.size2 ((z v).step 1) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  have hB : ∑ _v : Fin k, (1 : ℝ) - ∑ v, FiniteRankModel.size2 ((z v).step 0) = ∑ v, (1 - FiniteRankModel.size2 ((z v).step 0)) := by
    rw [← Finset.sum_sub_distrib]
  rw [hA] at h1
  rw [hB] at h2
  simp only [Nat.cast_one, mul_one] at h1 h2
  have hUpperBound := (abs_le.1 h1).2
  have h2' := (abs_le.1 h2).1
  rw [h0] at h2'
  have ha : 0 ≤ ∑ v, FiniteRankModel.size2 ((z v).step 1) := Finset.sum_nonneg fun v _ => FiniteRankModel.dim_nonneg _
  have hb : 0 ≤ ∑ v, (1 - FiniteRankModel.size2 ((z v).step 0)) :=
    Finset.sum_nonneg fun v _ => by linarith [dim_step_le_one (z v) 0]
  have hD : ∑ v, FiniteRankModel.size2 ((z v).step 1) + ∑ v, (1 - FiniteRankModel.size2 ((z v).step 0)) ≤ ∑ v, norm2 (z v) ^ 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    have := StepNormBound.dim_step_one_sub_le_norm_sq (hR v)
    linarith
  have hN : 0 ≤ ∑ v, norm2 (z v) ^ 2 := Finset.sum_nonneg fun v _ => sq_nonneg _
  have hK : C0 * k * Real.log (2 * H) ≤ max C0 0 * k * Real.log (2 * H) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC0LeMax hk) hLogTwoHNonneg
  have hK0 : 0 ≤ max C0 0 * k * Real.log (2 * H) := by positivity
  have e1 := mul_le_mul_of_nonneg_left hK (add_nonneg ha hb)
  have e2 := mul_le_mul_of_nonneg_right hD hK0
  have hC0MulLeMaxMul := mul_le_mul_of_nonneg_right hC0LeMax hSixKTermNonneg
  have hNMulKNonneg := mul_nonneg hN hK0
  rw [jetSpace_one_eq_stack]
  nlinarith [e1, e2, hC0MulLeMaxMul, hNMulKNonneg, hUpperBound, h2']

end NodeDegreeBounds

end ZetaTheory.Probabilistic
