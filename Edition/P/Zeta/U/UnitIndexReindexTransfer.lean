/- Reading edition
Shows that approximation statements survive reindexing coordinates by Unit × Fin (m+1)
instead of Fin (m+1), and uses this to transfer approximations between saturated and
budget cone evaluations at a prime. The transferred error is the square root of 4 δ times
the square root of a Gram value. The archive name hkLe4 is the saturated evaluation, not
an inequality.
-/

module
public import P.Zeta.N.NodeGradedFamiliesAndPrimeEvaluations
public import P.Zeta.M.MainApproximationStatement
public import P.ZeroEstimates.C.ComponentStatementsForMainAssembly
public import P.Zeta.B.BudgetGramSwap
public import P.Zeta.B.BinomialShiftSurjectivity
public import P.Zeta.S.ShiftedProfilesAndInterpolationBounds
public import P.Zeta.G.GradedFamilyChartAveraging

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.Full2.UnitReindex

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZetaTheory.ProjectiveLineShells ZetaTheory.Filter ZetaTheory.Full2

def unitProdEquiv (m : ℕ) (R : Type) : (Fin (m + 1) → R) ≃ (Unit × Fin (m + 1) → R) where
  toFun v x := v x.2
  invFun u i := u ((), i)
  left_inv _ := rfl
  right_inv _ := funext fun _ => rfl

theorem approxLe_of_unit_reindex {w : ZeroEstimates.Setup2} {P : Nat.Primes} [Fact (P : ℕ).Prime] {n m : ℕ} {δ : ℝ}
    {X Y : (SampleDomain → Fin (m + 1) → ZMod ((P : ℕ) ^ n)) → (w.core P).W'.M.F}
    (h : ApproxLe δ (fun E : SampleDomain → Unit × Fin (m + 1) → ZMod ((P : ℕ) ^ n) => X fun o i => E o ((), i))
      (fun E => Y fun o i => E o ((), i))) : ApproxLe δ X Y := by
  intro E E' hU
  have hU' := TransferCertificate.nondegenerate_comp_balanced
    (TransferCertificate.uniform_fibers_equiv ((unitProdEquiv m (ZMod ((P : ℕ) ^ n))).prodCongr (unitProdEquiv m (ZMod ((P : ℕ) ^ n))))) _ hU
  have key := h (fun o => unitProdEquiv m (ZMod ((P : ℕ) ^ n)) (E o)) (fun o => unitProdEquiv m (ZMod ((P : ℕ) ^ n)) (E' o)) hU'
  exact key

end ZetaTheory.Full2.UnitReindex

namespace ZetaTheory.Full2.GridWeightSumFacts
open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZetaTheory.ProjectiveLineShells ZetaTheory.Filter ZetaTheory.Full2

theorem saturated_approx_budget_transfer {w : ZeroEstimates.Setup2} {n : ℕ} {ϖ : ℝ≥0} {g : ExtendedGridPoint} {f : ℕ → ℕ} {r m k i₀ kl logTwoSteps : ℕ}
    (hMKSumEq : m + k = r) (hrn : r ≤ n) {P : Nat.Primes} [Fact (P : ℕ).Prime] (h7 : 7 ≤ (P : ℕ)) (hrLtP : r < (P : ℕ)) (hn : 1 ≤ n)
    (hϖ : 0 < ϖ) (hB : IsSaturated2.AdmissibleBandProfile P n ϖ (gridWeightSum g f)) (hSupportWindow : ∀ i, f i ≠ 0 → i₀ ≤ i ∧ i < i₀ + logTwoSteps)
    {δ : ℝ} (hδ : 0 ≤ δ) (h : ApproxLe δ (hkLe4 n ϖ m k g f P) (budgetConePrimeEval (w := w) r m k n g i₀ kl logTwoSteps P)) :
    ApproxLe (√(4 * δ * √(tableGram P n (IsSaturated2.totalDegreeCutoffMonomialTable r m k (gridWeightSum g f)) (IsSaturated2.totalDegreeCutoffMonomialTable r m k (gridWeightSum g f)))))
      (conePrimeEval (w := w) n (IsSaturated2.shiftMonomialRows r k (IsSaturated2.totalDegreeCutoffMonomialTable r m k (gridWeightSum g f))) P)
      (fun E => hkLe4 n ϖ m k g f P (restrictCoordSlice k m E)) := by
  have h' : ApproxLe δ (fun E : SampleDomain → Unit × Fin (m + 1) → ZMod ((P : ℕ) ^ n) =>
      IsSaturated2.normalizedThreePointFibreInterp (w.sys P h7) n ϖ m k (gridWeightSum g f) fun o i => E o ((), i))
      (fun E => ZeroEstimates.Cone.coneSum2 (w.sys P h7) n (scaledBandProfile r m k n g i₀ kl logTwoSteps) fun o i => E o ((), i)) := by
    intro E E' hU
    have key := h E E' hU
    simp only [hkLe4, budgetConePrimeEval, dif_pos h7] at key
    exact key
  have hD := BudgetGramSwap.approx_swap_via_gram (w := w) hMKSumEq hrn h7 hn hϖ hB hSupportWindow hδ (UnitReindex.approxLe_of_unit_reindex h')
  have hC := BinomialShift.approx_transfer_conePrimeEval (w := w) hMKSumEq h7 hrLtP (IsSaturated2.decreasingTable_levelTable hB) hD
  simp only [hkLe4, dif_pos h7]
  exact hC

end ZetaTheory.Full2.GridWeightSumFacts
