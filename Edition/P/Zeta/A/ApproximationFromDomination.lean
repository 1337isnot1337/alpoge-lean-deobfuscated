/- Reading edition
From a domination hypothesis, derives a lower bound for the Gram pairing between a family
and stacked approximants. Combined with norm bounds, this yields an explicit square-root
approximation error.
-/

module

public import P.Zeta.D.DominatedValuationPredicate
public import P.Analytic.N.NineModulePublicReexport
public import P.Zeta.G.GradedFamilyChartAveraging
public import P.Zeta.G.GramLowerBoundsFromShiftData
public import P.Zeta.I.IndependentSumGram

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.PrimePowerApproximation

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate

variable {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ}
  [∀ α, NeZero (q α)] {p : σ → ℕ → ℝ → ℝ≥0} {lo U δ : ℝ}

theorem gram_lower_bound_of_dominates (hT : isAdmissible2 sc) (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {g : σ → ℕ → ℝ → ℝ≥0} {scaledRoot : ℝ} (hOneLeLevel : 1 ≤ scaledRoot) (hNormLe19 : scaledRoot ≤ sc.T ^ (1 / 1000 : ℝ))
    (hgp : ∀ α, crossEnergy sc.n (p α) (p α) ≤ scaledRoot ^ 2) (hgg : ∀ α, crossEnergy sc.n (g α) (g α) ≤ scaledRoot ^ 2)
    (y : StructuralData w (∀ α, ZMod (q α))) (h : UniformStackApproximation sc p y lo U δ)
    (hy : ∀ X : SampleDomain → ∀ α, ZMod (q α), Uniform2 X → norm2 (y.Y X) ≤ sc.T ^ (1 / 2 : ℝ))
    {Q : σ → ℕ} [∀ α, NeZero (Q α)] (hQ : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α)
    (hQl : ∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U) (hLogQBound4 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hYAux7 : ∀ α, w.VanishingWeights sc (Q α) (p α)) (yPrime2 : ∀ α, w.VanishingWeights sc (Q α) (g α))
    {ζ : ∀ α, CellStableFamily w sc (q α) (g α)} (hζ : ∀ α, CellApproximationBounds (ζ α)) {X : SampleDomain → ∀ α, ZMod (q α)} (hX : Uniform2 X) :
    ∑ α, crossEnergy sc.n (p α) (g α) - 10 * (δ + thirdOrderTolerance sc) * Fintype.card σ * scaledRoot ≤
      pairing2 (y.Y X) ((StructuralData.stack fun α => (ζ α).toStructuralData).Y X) := by
  classical
  have hle := h Q hQ hQl hYAux7
  have key := gram_lower_bound_stack hT hσ hOneLeLevel hNormLe19 hgp hgg hYAux7 y hy hle hQ hLogQBound4 yPrime2 hζ hX
  have hOneLeT : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have he : lowDigitSum sc 1 ≤ thirdOrderTolerance sc := by
    unfold thirdOrderTolerance lowDigitSum
    exact Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
  have hc0 : 0 ≤ thirdOrderTolerance sc := by
    unfold thirdOrderTolerance lowDigitSum
    exact Real.rpow_nonneg (by linarith) _
  have hLowDigitOneLe : lowDigitSum sc 1 ≤ 10 * thirdOrderTolerance sc * scaledRoot := by nlinarith
  have hcard : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
  have h2 : lowDigitSum sc 1 * Fintype.card σ ≤ 10 * thirdOrderTolerance sc * scaledRoot * Fintype.card σ :=
    mul_le_mul_of_nonneg_right hLowDigitOneLe hcard
  nlinarith

theorem approx_of_dominates_and_norm (hT : isAdmissible2 sc) (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {scaledRoot : ℝ} (hOneLeLevel : 1 ≤ scaledRoot) (hNormLe19 : scaledRoot ≤ sc.T ^ (1 / 1000 : ℝ))
    (hgp : ∀ α, crossEnergy sc.n (p α) (p α) ≤ scaledRoot ^ 2)
    (y : StructuralData w (∀ α, ZMod (q α))) (h : UniformStackApproximation sc p y lo U δ)
    (hy : ∀ X : SampleDomain → ∀ α, ZMod (q α), Uniform2 X → norm2 (y.Y X) ≤ sc.T ^ (1 / 2 : ℝ)) {e₀ : ℝ} (he₀ : 0 ≤ e₀) (hEZeroLeQuarterPow : e₀ ≤ sc.T ^ (1 / 4 : ℝ))
    (hn : ∀ X : SampleDomain → ∀ α, ZMod (q α), Uniform2 X →
      norm2 (y.Y X) ≤ √(∑ α, crossEnergy sc.n (p α) (p α)) + e₀)
    {Q : σ → ℕ} [∀ α, NeZero (Q α)] (hQ : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α)
    (hQl : ∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U) (hLogQBound4 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hYAux7 : ∀ α, w.VanishingWeights sc (Q α) (p α)) {ζ : ∀ α, CellStableFamily w sc (q α) (p α)} (hζ : ∀ α, CellApproximationBounds (ζ α)) :
    ControlledApprox y (StructuralData.stack fun α => (ζ α).toStructuralData)
      √(2 * e₀ * √(∑ α, crossEnergy sc.n (p α) (p α)) + e₀ ^ 2 + Fintype.card σ / sc.T +
        20 * (δ + thirdOrderTolerance sc) * Fintype.card σ * scaledRoot) := by
  classical
  intro X hX
  have hip := gram_lower_bound_of_dominates hT hσ hOneLeLevel hNormLe19 hgp hgp y h hy hQ hQl hLogQBound4 hYAux7 hYAux7 hζ hX
  have hIndepX := (nondegenerate_family_iff (E := fun α ω => X ω α)).1 hX
  have mZ : ∀ α, (ζ α).Y (fun o => X o α) ∈ stabilizerSlice w.A (fun o => X o α) :=
    fun α => ⟨(ζ α).fix _ (hIndepX.1 α), (ζ α).mean _ (hIndepX.1 α)⟩
  have P : norm2 ((StructuralData.stack fun α => (ζ α).toStructuralData).Y X) ^ 2 =
      ∑ α, norm2 ((ζ α).Y fun o => X o α) ^ 2 := by
    rw [← inner_self]
    simp only [← inner_self]
    exact IndependentSums.gram_boxSum_of_indep hIndepX.2 mZ mZ
  have hNormSqLe : ∀ α, norm2 ((ζ α).Y fun o => X o α) ^ 2 ≤ crossEnergy sc.n (p α) (p α) + 1 / sc.T :=
    fun α => by linarith [(abs_le.1 ((hζ α).norm_sq_eq_weighted_step_sum _ (hIndepX.1 α))).2]
  have hsum : norm2 ((StructuralData.stack fun α => (ζ α).toStructuralData).Y X) ^ 2 ≤
      ∑ α, crossEnergy sc.n (p α) (p α) + Fintype.card σ / sc.T := by
    rw [P]
    refine (Finset.sum_le_sum fun α _ => hNormSqLe α).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  have hSumNonneg : 0 ≤ ∑ α, crossEnergy sc.n (p α) (p α) := by
    refine Finset.sum_nonneg fun α _ => Finset.sum_nonneg fun m _ => ?_
    refine MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun μ hμ => ?_
    exact div_nonneg (mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)) (le_of_lt hμ)
  set G := ∑ α, crossEnergy sc.n (p α) (p α) with hG
  have hs : √G ^ 2 = G := Real.sq_sqrt hSumNonneg
  have hs0 : 0 ≤ √G := Real.sqrt_nonneg G
  have hny := hn X hX
  have hy0 := normOf_nonneg (y.Y X)
  have hNormYSqLe : norm2 (y.Y X) ^ 2 ≤ G + 2 * e₀ * √G + e₀ ^ 2 := by nlinarith
  have hd := dist_sq_eq_norm_sq_sub_inner (y.Y X) ((StructuralData.stack fun α => (ζ α).toStructuralData).Y X)
  have hDistSqLe : dist (y.Y X) ((StructuralData.stack fun α => (ζ α).toStructuralData).Y X) ^ 2 ≤
      2 * e₀ * √G + e₀ ^ 2 + Fintype.card σ / sc.T +
        20 * (δ + thirdOrderTolerance sc) * Fintype.card σ * scaledRoot := by
    rw [hd]
    linarith
  exact (le_abs_self _).trans (Real.abs_le_sqrt hDistSqLe)

end ZetaTheory.PrimePowerApproximation
