/- Reading edition
Bounds the squared norm of stacked well-behaved cells by summed cross energies plus
card/T, and absorbs the error into a constant times the sixth scale squared times the
cardinality.
-/

module

public import P.Zeta.H.HarmonicBalanceParameterBundle
public import P.Zeta.P.PeakWindowRampProfileDefinitions
public import P.Zeta.P.PushedFamilyProperties
public import P.Zeta.P.PrimePowerApproximationConditions
public import P.Zeta.G.GradedFamilyChartAveraging
public import P.ZeroEstimates.M.MixedRowsBoxSumSplitting

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SieveParams.ShearedNodeEstimates.StackNormBounds

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.ProjectiveLineShells ZetaTheory.SieveParams

variable {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {σ : Type} [Fintype σ] [DecidableEq σ]

theorem stack_norm_sq_le_energy {q : ℕ} [NeZero q] {a : σ → ℕ → ℝ → ℝ≥0} (ζ : ∀ x, CellStableFamily w sc q (a x))
    (hζ : ∀ x, PrimePowerApproximation.CellApproximationBounds (ζ x)) (X : SampleDomain → σ → ZMod q) (hX : Uniform2 X) :
    norm2 ((StructuralData.stack fun x => (ζ x).toStructuralData).Y X) ^ 2 ≤
      ∑ x, crossEnergy sc.n (a x) (a x) + (Fintype.card σ : ℝ) / sc.T := by
  have hX' : Uniform2 fun o (x : σ) => (fun x o => X o x) x o := hX
  obtain ⟨hu, hI⟩ := nondegenerate_family_iff.1 hX'
  have hreg := (splitPowerCoordinates (A := w.A) hI (x := fun x => (ζ x).Y fun o => X o x)
    (y := fun x => (ζ x).Y fun o => X o x) (fun x => ⟨(ζ x).mean _ (hu x), (ζ x).fix _ (hu x)⟩)
    (fun x => ⟨(ζ x).mean _ (hu x), (ζ x).fix _ (hu x)⟩)).2.1
  have hY : (StructuralData.stack fun x => (ζ x).toStructuralData).Y X = coneSum Finset.univ fun x => (ζ x).Y fun o => X o x := rfl
  rw [hY, hreg]
  have hc : (Fintype.card σ : ℝ) / sc.T = ∑ _x : σ, 1 / sc.T := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div]
  rw [hc, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  have h := (hζ x).norm_sq_eq_weighted_step_sum _ (hu x)
  linarith [le_abs_self (norm2 ((ζ x).Y fun o => X o x) ^ 2 - crossEnergy sc.n (a x) (a x))]

theorem coordinate_stack_norm_sq_le_energy {Φ : Type} [Fintype Φ] [DecidableEq Φ] {β : ℝ} {r : ℕ} {q q' : ℕ} [NeZero q]
    [NeZero q'] {a : GridParameters Φ β r → ℕ → ℝ → ℝ≥0} (ζ : ∀ x, CellStableFamily w sc q (a x)) (hζ : ∀ x, PrimePowerApproximation.CellApproximationBounds (ζ x))
    (v : IntegralProjectivePoint) (Z : SampleDomain → WeightedStepFiberCompatibility.Box fun _ : GridParameters Φ β r => q') (hDataZ : Uniform2 Z) :
    norm2 ((coordinateSetoid v q' (StructuralData.stack fun x => (ζ x).toStructuralData)).Y Z) ^ 2 ≤
      ∑ x, crossEnergy sc.n (a x) (a x) + (Fintype.card (GridParameters Φ β r) : ℝ) / sc.T := by
  set S := ∑ x, crossEnergy sc.n (a x) (a x) + (Fintype.card (GridParameters Φ β r) : ℝ) / sc.T
  set ρ : ℝ≥0 := (shiftedLevelCount β r : ℝ≥0)
  set Y := StructuralData.stack fun x => (ζ x).toStructuralData
  have hS : 0 ≤ S := by
    have hpos : ∀ X : SampleDomain → GridParameters Φ β r → ZMod q, Uniform2 X → 0 ≤ S := fun X hX =>
      le_trans (sq_nonneg _) (stack_norm_sq_le_energy ζ hζ X hX)
    by_cases h : ∃ X : SampleDomain → GridParameters Φ β r → ZMod q, Uniform2 X
    · obtain ⟨X, hX⟩ := h
      exact hpos X hX
    · have hsum : 0 ≤ ∑ x, crossEnergy sc.n (a x) (a x) := Finset.sum_nonneg fun x _ => by
        unfold crossEnergy
        refine Finset.sum_nonneg fun m _ => setIntegral_nonneg measurableSet_Ioi fun μ hμ => ?_
        have : (0 : ℝ) < μ := hμ
        positivity
      have hT : 0 ≤ (Fintype.card (GridParameters Φ β r) : ℝ) / sc.T := by
        have := sc.hundred_le_T
        positivity
      linarith
  have hF : familyNorm (StructuralData.smul ρ Y) ≤ ρ * Real.sqrt S := by
    unfold familyNorm
    split_ifs with h
    · change norm2 (ρ • Y.Y h.choose) ≤ _
      rw [normOf_smul]
      refine mul_le_mul_of_nonneg_left ?_ ρ.2
      rw [← Real.sqrt_sq (normOf_nonneg _)]
      exact Real.sqrt_le_sqrt (stack_norm_sq_le_energy ζ hζ _ h.choose_spec)
    · positivity
  have hE : norm2 ((GradedFlag.pushNodeFamily (fun _ : GridParameters Φ β r => q') v (2 * r : ℝ≥0) (StructuralData.smul ρ Y)).Y Z) ≤ ρ * Real.sqrt S := by
    rw [← unselectedFactor_eq_normFromZero _ Z hDataZ]
    exact (GradedFlag.unselectedFactor_pushed_le _ _ _).trans hF
  have hL : norm2 ((coordinateSetoid v q' Y).Y Z) ≤ Real.sqrt S := by
    change norm2 (ρ⁻¹ • _) ≤ _
    rw [normOf_smul]
    by_cases hρ : ρ = 0
    · rw [hρ]
      simp
    · calc ((ρ⁻¹ : ℝ≥0) : ℝ) * norm2 ((GradedFlag.pushNodeFamily (fun _ : GridParameters Φ β r => q') v (2 * r : ℝ≥0) (StructuralData.smul ρ Y)).Y Z)
          ≤ ((ρ⁻¹ : ℝ≥0) : ℝ) * (ρ * Real.sqrt S) := mul_le_mul_of_nonneg_left hE (ρ⁻¹).2
        _ = Real.sqrt S := by
          rw [← mul_assoc, NNReal.coe_inv, inv_mul_cancel₀ (by exact_mod_cast hρ), one_mul]
  calc norm2 ((coordinateSetoid v q' Y).Y Z) ^ 2 ≤ Real.sqrt S ^ 2 := pow_le_pow_left₀ (normOf_nonneg _) hL 2
    _ = S := Real.sq_sqrt hS

theorem inv_T_le_scale_six_sq {sc : InfiniteDepthScaling} (hT : PrimePowerApproximation.isAdmissible2 sc) : 1 / sc.T ≤ PrimePowerApproximation.lowDigitSum sc 6 ^ 2 := by
  have h1 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have h0 : (0 : ℝ) ≤ sc.T := by linarith
  unfold PrimePowerApproximation.lowDigitSum
  rw [← Real.rpow_natCast, ← Real.rpow_mul h0, one_div, ← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)

theorem exists_const_stack_norm_sq_le : ∃ C : ℝ, ∀ {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {q smallModulus : ℕ} [NeZero q] [NeZero smallModulus] {a : GridParameters Φ β r → ℕ → ℝ → ℝ≥0},
    PrimePowerApproximation.isAdmissible2 sc → (Fintype.card (GridParameters Φ β r) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) →
    ∀ ζ : ∀ x : GridParameters Φ β r, CellStableFamily w sc q (a x), (∀ x, PrimePowerApproximation.CellApproximationBounds (ζ x)) →
      ∀ (v : IntegralProjectivePoint) (Z : SampleDomain → WeightedStepFiberCompatibility.Box fun _ : GridParameters Φ β r => smallModulus), Uniform2 Z →
        norm2 ((coordinateSetoid v smallModulus (StructuralData.stack fun x => (ζ x).toStructuralData)).Y Z) ^ 2 ≤
          ∑ x, ZeroEstimates.crossEnergy sc.n (a x) (a x) + C * PrimePowerApproximation.lowDigitSum sc 6 ^ 2 * (Fintype.card (GridParameters Φ β r) : ℝ) := by
  refine ⟨1, ?_⟩
  intro w sc β r Φ _ _ q smallModulus _ _ a hT _ ζ hζ v Z hDataZ
  have h := coordinate_stack_norm_sq_le_energy ζ hζ v Z hDataZ
  have hc : (0 : ℝ) ≤ (Fintype.card (GridParameters Φ β r) : ℝ) := Nat.cast_nonneg _
  have he : (Fintype.card (GridParameters Φ β r) : ℝ) / sc.T ≤ 1 * PrimePowerApproximation.lowDigitSum sc 6 ^ 2 * (Fintype.card (GridParameters Φ β r) : ℝ) := by
    rw [div_eq_mul_one_div, one_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (inv_T_le_scale_six_sq hT) hc
  linarith

end ZetaTheory.SieveParams.ShearedNodeEstimates.StackNormBounds
