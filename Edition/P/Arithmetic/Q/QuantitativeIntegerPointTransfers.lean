/- Reading edition
Defines explicit degree, exponent and size bounds and combines Frobenius lift and integer
point estimates to establish quantitative transfer statements.
-/

module
public import P.Arithmetic.U.UniformArithmeticBoundTransfers
public import P.Arithmetic.S.SmallSolutionExplicitConstants
public import P.Arithmetic.P.PolynomialMapModuloStabilizerAssembly
public import P.Arithmetic.I.IntegralCoefficientHeightAssembly

@[expose] public section

namespace ArithmeticCore.UniformSelection.Height4
open ArithmeticCore.UniformSelection.Core ArithmeticCore.UniformSelection.SplitGadget ArithmeticCore.UniformSelection.IsSplitGadget ArithmeticCore.UniformSelection.HasSmallRelation3 ArithmeticCore.UniformSelection.HasSmallRelation3.SmallDeterminantLatticeExists

def quadraticDegreeParameter (g : ℕ) : ℕ := 2 * g * g + 1
def towerDegreeParameter (g : ℕ) : ℕ := g * (g * ((2 * g + g * g + 1) * quadraticDegreeParameter g) + 1)
def frobeniusLiftExponent (boundFn8 : ℕ → ℕ → ℕ) (g : ℕ) : ℕ := boundFn8 (g * g) ((towerDegreeParameter g + quadraticDegreeParameter g) * g)
def exponentSum5 (g : ℕ) : ℕ := pullbackExponent g g (quadraticDegreeParameter g) (towerDegreeParameter g) + clearedExponent2 g g (quadraticDegreeParameter g) (towerDegreeParameter g)
def combinedBound4 (κ g : ℕ) : ℕ := taylorSpanBound g g (quadraticDegreeParameter g) (towerDegreeParameter g) + clearedDegree g g (quadraticDegreeParameter g) (towerDegreeParameter g) +
  taylorSpanWeight g g (quadraticDegreeParameter g) (towerDegreeParameter g) + g * exponentSum5 g + κ
def integerPointInputSize (κ g m : ℕ) : ℕ :=
  refactorParamBound g κ (exponentSum5 g) (combinedBound4 κ g) (m + 1) (factorialShift ((κ + 1) ^ g)) (towerDegreeParameter g) +
    latticeSizeBound ((κ + 1) ^ g) (m + 1) + 3 * ((κ + 1) ^ g * (κ + 1) ^ g) + g * g + g + 3
def integerTransferSize (boundFn8 : ℕ → ℕ → ℕ) (g m : ℕ) : ℕ := 4 * integerPointInputSize (frobeniusLiftExponent boundFn8 g) g m ^ 2

theorem of_le5 {ι : Type} {k Q Q' : ℕ} {J : ℝ} {F : MvPolynomial ι ℤ} (hQ : Q ≤ Q') (h : SmallHeight k Q' J F) : SmallHeight k Q J F :=
  ⟨h.1, fun a => (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hQ) (ExtendedRelationSystem.integerLogHeight_nonneg _)).trans (h.2 a)⟩

theorem integer_transfer_of_frobenius_lifts (hRE : RelationWittPolynomialDegreeBound) (hTaylorSpan : TaylorSpanWeightBounds) (hLocalDiv : LocalDivisibilityByLift) (hSC : PulledDerivativesInSpan)
    (hAnnihilator2 : HomogeneousAnnihilatorExists) (hWittDescent : TaylorSpanEstimate) (hT : QuantitativeInputs) (hSM : IntegerBoxStatement) (h3 : WittFamilyDegreeEstimate) (hLemma2 : FrobeniusLiftProperties)
    (heightWindow : PowerShiftStatement) (detPointBound : HeightEvalBound) {boundFn8 : ℕ → ℕ → ℕ}
    (hE : ∀ S N S' N', S ≤ S' → N ≤ N' → BoundedFrobeniusLiftInDerivativeIdeal S N (boundFn8 S' N')) : VanishingImpliesUniformBound (frobeniusLiftExponent boundFn8) (integerTransferSize boundFn8) := by
  classical
  intro B hB α β σ φ _ _ _ _ _ n k g m hn hk hg
  have hnLeG : n ≤ g := by omega
  have hkLeG3 : k ≤ g := by omega
  have sg : Fintype.card σ ≤ g := by omega
  have hDimBound5 : wittDimensionBound (Fintype.card σ) n ≤ quadraticDegreeParameter g := by
    have : n - 1 ≤ g := by omega
    unfold wittDimensionBound quadraticDegreeParameter
    gcongr
  generalize hθ : wittDimensionBound (Fintype.card σ) n = θ at hDimBound5
  have hBound : k * (k * ((2 * k + n * k + 1) * θ) + 1) ≤ towerDegreeParameter g := by
    unfold towerDegreeParameter
    gcongr
  have hA := quantitative_bound_of_inputs hRE hTaylorSpan hLocalDiv hSC hAnnihilator2 hWittDescent hT (Fintype.card σ) n k (k * (k * ((2 * k + n * k + 1) * θ) + 1))
    (frobeniusLiftExponent boundFn8 g) hn (hE _ _ _ _ (Nat.mul_le_mul sg (by omega)) (by rw [hθ]; gcongr))
  rw [hθ] at hA
  simp only [integerTransferSize]
  generalize frobeniusLiftExponent boundFn8 g = κ at hA ⊢
  have := finite_exactDegree σ κ
  let : Fintype (DegreeExponent2 σ κ) := Fintype.ofFinite _
  have hCardLe : Fintype.card (DegreeExponent2 σ κ) ≤ (κ + 1) ^ g := (card_exactDegree_le σ κ).trans (Nat.pow_le_pow_right κ.succ_pos sg)
  have hSqComparison := Nat.mul_le_mul hCardLe hCardLe
  have cM' := hCardLe.trans (Nat.le_mul_self _)
  have hMulLe := Nat.mul_le_mul hkLeG3 (by omega : Fintype.card α ≤ g)
  obtain ⟨inputSize, hInputSize⟩ : ∃ inputSize, inputSize = integerPointInputSize κ g m := ⟨_, rfl⟩
  rw [← hInputSize]
  rw [integerPointInputSize] at hInputSize
  have sq : 2 * inputSize ≤ 4 * inputSize ^ 2 := by nlinarith
  have hC := hB (ExtendedVariable2 α β σ κ) (RelationIndex5 β σ κ) (Option φ) n 3 (4 * inputSize ^ 2)
    (by simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; omega)
    (by simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; omega)
    (by rw [Fintype.card_option]; omega) hn (by omega) (by omega)
  have hM := integral_main_assembly hT h3 hLemma2 heightWindow detPointBound α β σ φ n k _ κ _ _ (m + 1) _ _ inputSize _ _ hn hk m.succ_pos hA
    (small_solution_explicit_constants hSM σ κ (m + 1) k _ m.succ_pos hCardLe) (rescaled_prime_selection_of_bound (by omega) hC) (by
      generalize k * (k * ((2 * k + n * k + 1) * θ) + 1) = a at hBound
      have eg : pullbackExponent n k θ a + clearedExponent2 n k θ a ≤ exponentSum5 g := by
        unfold exponentSum5 pullbackExponent clearedExponent2
        gcongr
      generalize pullbackExponent n k θ a + clearedExponent2 n k θ a = E at eg
      have dg : taylorSpanBound n k θ a + clearedDegree n k θ a + taylorSpanWeight n k θ a + k * E + κ ≤ combinedBound4 κ g := by
        unfold combinedBound4 taylorSpanBound clearedDegree taylorSpanWeight
        gcongr
      refine le_trans ?_ (show refactorParamBound g κ (exponentSum5 g) (combinedBound4 κ g) (m + 1) (factorialShift ((κ + 1) ^ g)) (towerDegreeParameter g) ≤ inputSize
        by omega)
      unfold refactorParamBound
      gcongr)
  generalize B (4 * inputSize ^ 2) = T at hM ⊢
  have hundred_le_lam : T * 5 ≤ T * (4 * inputSize ^ 2) := Nat.mul_le_mul_left T (by omega)
  have hQ : 2 * T + 1 ≤ (T + 1) * (4 * inputSize ^ 2) := by rw [add_mul]; omega
  intro J z den num e u τ γ M h1 h2 h4 h5 h6 h7 hMulLe33 hGrowth hAux hEleven h12 h13 hFour hPowLe
  obtain ⟨H, H0, hScaledBounds, hDiagEq, hHermite⟩ := hM J z den num e u τ γ M (le_trans (Nat.cast_le.2 (by rw [add_mul]; omega)) h1) h2 h4
    (of_le5 hQ h5) (fun l => of_le5 hQ (h6 l)) h7 hMulLe33 hGrowth hAux hEleven h12 h13 hFour hPowLe
  exact ⟨H, H0, hScaledBounds, of_le5 m.le_succ hDiagEq, hHermite⟩

def diagonalGadgetBound (g : ℕ) : ℕ := gadgetDegreeBound g g (DegreeOneLift.bound g g g) g g g g
def rationalTransferSize (g : ℕ) : ℕ := diagonalGadgetBound g * (g + 3) + 2 * g * g ^ 2 + (g + 1) * g + 8 * g + 4

theorem integer_to_rational_transfer (hT : QuantitativeInputs) (hGadget : GadgetReductionAssembly) (hHomog : HomogenizationProperties) (hRenameMonomial : PolynomialBoundRenameMonomial) (hCD : CommonDenominatorBound) (hScaledLevel : ScaledLevelEstimates)
    (hPR : PrimeValuationSumScaling) (hStepInput9 : HeightEvalBound) : integerToRationalTransfer rationalTransferSize := by
  classical
  intro ackermannBound dyadicThreshold hM σ ν ζ φ _ _ _ _ n k g m hn hk hg
  have hnLeG : n ≤ g := by omega
  have hkLeG3 : k ≤ g := by omega
  have c1 : Fintype.card σ ≤ g := by omega
  have c2 : Fintype.card ν ≤ g := by omega
  have hCardZetaLe : Fintype.card ζ ≤ g := by omega
  have hCardPhiLe : Fintype.card φ ≤ g := by omega
  have pos : 0 < diagonalGadgetBound g := Nat.succ_pos _
  have p1 : (Fintype.card φ + 1) * Fintype.card ζ ≤ (g + 1) * g := by gcongr
  have p2 : 2 * n * k ^ 2 ≤ 2 * g * g ^ 2 := by gcongr
  have hSizeLe : diagonalGadgetBound g * (Fintype.card σ + Fintype.card ν + Fintype.card ζ + Fintype.card φ + 2) + diagonalGadgetBound g ≤
      diagonalGadgetBound g * (g + 3) := by
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ (by omega)
  have hP := hGadget hHomog hRenameMonomial hCD hScaledLevel hPR hStepInput9 σ ν ζ φ n k _ (diagonalGadgetBound g) _ m _ _ hn hk
    (fun _ _ D b bi Q₀ R => DegreeOneLift.exists_weighted_lift_polynomial hT hHomog hn hk D b bi Q₀ R)
    (hM (GridBoundary σ ν φ) (DependsOnAtMost ζ φ) (Option σ) φ n (diagonalGadgetBound g) (rationalTransferSize g) m hn pos (by
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_option, rationalTransferSize]
      omega))
    (by
      unfold diagonalGadgetBound gadgetDegreeBound DegreeOneLift.bound
      gcongr)
  simp only [rescaledThreshold, Function.comp]
  generalize dyadicThreshold (rationalTransferSize g) m = T at hP ⊢
  obtain ⟨S, hS⟩ : ∃ S, S = rationalTransferSize g := ⟨_, rfl⟩
  rw [← hS] at hP ⊢
  rw [rationalTransferSize] at hS
  have hundred_le_lam : T * 4 ≤ T * S := Nat.mul_le_mul_left T (by omega)
  have hQ : 3 * T + 2 * n * k ^ 2 + 1 ≤ (T + 1) * S := by rw [add_mul]; omega
  intro J t D b bi cls M h1 h2 h3 h4 h5 h6 h7 hMulLe33
  exact hP J t D b bi cls M (le_trans (Nat.cast_le.2 (by rw [add_mul]; omega)) h1) h2 (of_le5 hQ h3)
    (fun f w => of_le5 hQ (h4 f w)) h5 h6 h7 fun w =>
      (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hQ) (Real.log_nonneg (le_max_left _ _))).trans (hMulLe33 w)

end ArithmeticCore.UniformSelection.Height4
