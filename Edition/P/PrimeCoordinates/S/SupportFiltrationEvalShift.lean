/- Reading edition
Shows that shifting each fiber input by even multiples of unipotent orbit vectors changes
the support filtration at s by a scaled orbit vector given by a maximal pair score.
-/

module

public import P.PrimeCoordinates.R.RegularSpecializationOfSLTwoActions
public import P.PrimeCoordinates.G.GradedSLTwoProjectiveFiltrations
public import P.PrimeCoordinates.P.PairScoreMaximizers
import P.PrimeCoordinates.G.GenericFiberBoxAdditionFormula

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace LocalModels Matrix
variable {K : Type} [Field K] [IsAlgClosed K] {M : FiniteRankModel.{0} K}

theorem SL2GradedModel.supportFiltration_eval_shift (S : SL2GradedModel M) {m : ℕ} (hS : S.toIntegerGrading.boundedStepSet m) {k : ℕ} (D D' : Data2 M k) (b : Fin k → K)
    (l : Fin k → OnePoint K) (n : Fin k → ℕ) (hg : ∀ v, D.g v = chartMatrix (b v : OnePoint K)) (hg' : D'.g = D.g)
    (hy : ∀ v a, S.BoundedTensorSublattice ((D.z v).step a)) (hz : ∀ v, D'.z v = ((2 * n v : ℕ) : ℝ≥0) • S.pointFiltration (l v) ⊞₂ D.z v)
    {f g : K[X]} (hfg : IsCoprime f g)
    (hCoprimeBound : ∀ f' g', IsCoprime f' g' → pairScore (fun v => 2 * n v) Finset.univ (fun v => (b v : OnePoint K)) l f' g' ≤
      pairScore (fun v => 2 * n v) Finset.univ (fun v => (b v : OnePoint K)) l f g) (s : K) :
    D'.supportFiltration.eval2 (s, 1) = ((pairScore (fun v => 2 * n v) Finset.univ (fun v => (b v : OnePoint K)) l f g).toNat : ℝ≥0) •
      S.pointFiltration (projectivePairEval f g s) ⊞₂ D.supportFiltration.eval2 (s, 1) := by
  have hb : Set.InjOn (fun v => (b v : OnePoint K)) (Finset.univ : Finset (Fin k)) := fun _ _ _ _ h =>
    RationalSections.injective_chart_parameter hg (OnePoint.coe_injective h)
  obtain ⟨G, x, y, x', y', hG, h, h', hd⟩ := exists_jet_pair_det n Finset.univ (fun v => (b v : OnePoint K)) l hb
  have split := @RationalSections.genericFiber_eq_pointFiltration_box _ _ _ _ _ _ S hS D D' b l n hg hg' hy hz G x y x' y' hG h h' hd
  have hPairSpec := pairScore_dichotomy hb hG h h' hd hfg
  by_cases growthLabelVertex : f * y = g * x
  · rw [hPairSpec.1 growthLabelVertex, split hfg growthLabelVertex s]
    congr 3
  ·
    obtain ⟨f', g', hc, hPairPrimeSpec⟩ := RationalSections.exists_model_for_weighted_support (x := x) (y := y) <| by
      by_contra! h₀
      rw [h₀.1, h₀.2, RationalSections.finiteVanishingProduct_eq_nodePoly_sq, zero_mul, zero_mul, sub_zero] at hd
      exact mul_ne_zero (RationalSections.nodePoly_ne_zero b n) (RationalSections.nodePoly_ne_zero b n) hd.symm
    have hPrimePairEstimate := hCoprimeBound f' g' hc
    rw [(pairScore_dichotomy hb hG h h' hd hc).1 hPairPrimeSpec] at hPrimePairEstimate
    have low := hPairSpec.2 growthLabelVertex
    obtain rfl : G = 0 := by omega
    rw [split hc hPairPrimeSpec s, Int.toNat_eq_zero.2 (by omega)]
    simp
end AuxiliaryTheory.PrimeCoordinates
