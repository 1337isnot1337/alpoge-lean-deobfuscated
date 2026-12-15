/- Reading edition
Shows that adding scaled point filtrations to a pencil family shifts its generic fiber at
affine points. The shift is a pair-score multiple of a single point filtration, where
coprime polynomials maximize the score.
-/

module

public import P.PrimeCoordinates.G.GradedSL2RepresentationsOverRationalFunctions
public import P.PrimeCoordinates.S.SL2ModelPointFiltrations
public import P.PrimeCoordinates.J.JetPairsAndDiagonalScoreRigidity
import P.PrimeCoordinates.G.GenericFiberBoxDecomposition

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace LocalModels Matrix
variable {K : Type} [Field K] [IsAlgClosed K] {M : FiniteRankModel.{0} K}

theorem SL2GradedModel.supportFiltration_eval_shift (S : SL2GradedModel M) {m : ℕ} (hS : S.toIntegerGrading.boundedStepSet m) {k : ℕ} (D D' : Data2 M k)
    (b : Fin k → K) (l : Fin k → OnePoint K) (n : Fin k → ℕ)
    (hg : ∀ v, D.g v = chartMatrix (b v : OnePoint K)) (hg' : D'.g = D.g)
    (hy : ∀ v a, S.BoundedTensorSublattice ((D.z v).step a))
    (hz : ∀ v, D'.z v = ((2 * n v : ℕ) : ℝ≥0) • S.pointFiltration (l v) ⊞₂ D.z v)
    {f g : K[X]} (hfg : IsCoprime f g)
    (hCoprimeBound2 : ∀ f' g', IsCoprime f' g' →
      pairScore (fun v => 2 * n v) Finset.univ (fun v => (b v : OnePoint K)) l f' g' ≤
      pairScore (fun v => 2 * n v) Finset.univ (fun v => (b v : OnePoint K)) l f g) (s : K) :
    D'.supportFiltration.eval2 (s, 1) =
      ((pairScore (fun v => 2 * n v) Finset.univ (fun v => (b v : OnePoint K)) l f g).toNat : ℝ≥0) •
      S.pointFiltration (projectivePairEval f g s) ⊞₂ D.supportFiltration.eval2 (s, 1) := by
  classical
  have hb : Set.InjOn (fun v => (b v : OnePoint K)) (Finset.univ : Finset (Fin k)) :=
    (OnePoint.coe_injective.comp (FiberBounds.injective_chart_parameter hg)).injOn
  obtain ⟨G, x, y, x', y', hG, h, h', hd⟩ := exists_jet_pair_det n Finset.univ _ l hb
  have key {f g} := pairScore_dichotomy (f := f) (g := g) hb hG h h' hd
  have fib {f g} := FiberBounds.genericFiber_eq_pointFiltration_box (f := f) (f' := g) hS hg hg' hy hz hG h h' hd
  by_cases growthLabelVertex : f * y = g * x
  · rw [(key hfg).1 growthLabelVertex, fib hfg growthLabelVertex s]
    norm_cast
  obtain ⟨f₀, g₀, h₀, e₀⟩ : ∃ f₀ g₀ : K[X], IsCoprime f₀ g₀ ∧ f₀ * y = g₀ * x := by
    by_cases h0 : gcd x y = 0
    · exact ⟨1, 0, isCoprime_one_left, by simp [(gcd_eq_zero_iff _ _).1 h0]⟩
    refine ⟨x / gcd x y, y / gcd x y, isCoprime_div_gcd_div_gcd_of_gcd_ne_zero h0, ?_⟩
    rw [mul_comm, ← EuclideanDomain.mul_div_assoc _ (gcd_dvd_left x y), mul_comm,
      EuclideanDomain.mul_div_assoc _ (gcd_dvd_right x y), mul_comm]
  have := (key h₀).1 e₀; have := hCoprimeBound2 f₀ g₀ h₀; have h2 := (key hfg).2 growthLabelVertex
  obtain rfl : G = 0 := by omega
  rw [fib h₀ e₀ s, Int.toNat_eq_zero.2 (h2.trans (by simp))]
  simp [MetricCone.zero_smul']

end AuxiliaryTheory.PrimeCoordinates
