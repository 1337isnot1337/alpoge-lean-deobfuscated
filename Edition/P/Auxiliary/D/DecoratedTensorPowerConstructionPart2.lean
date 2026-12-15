/- Reading edition
Constructs, for suitable tensor powers, a decoration of a planar growth family whose
branch embedding is nonzero, has large component entropies, and whose valuation exceeds
node entropies plus near-optimal energy.
-/

module

public import P.Auxiliary.C.ConstrainedHullValuationMinimizersPart2
public import P.Auxiliary.P.PlanarGrowthValuationBoundPart2
import P.Auxiliary.G.GrowthModelEntropyLowerBoundsPart2
import P.Auxiliary.L.LabelAttachmentCostBoundsPart2

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AuxiliaryTheory.PlanarValuation
variable {B Z W V A : Type} {X : V → Type} [Fintype B] [DecidableEq B] [Fintype Z]
  [Fintype W] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [Fintype A] [DecidableEq A]

theorem exists_tensor_power_growth_witness (F : Flat) {T : StructuralData B Z W V X} {y : V → EuclideanPlane} (h0 : T ≠ 0)
    (hy : 0 < Flat.halfSupportIntegral y) {D : PlanarGrowthData B} {ε γ₀ : ℝ} (hD : D.Good ε γ₀) (hγ : 0 < γ₀)
    (hR : ∀ b, D.nodePoints b ⊆ labelHull y) {κ e₀ : ℝ} (hκ : 0 ≤ κ)
    (h : ∀ t : D.J → ℝ, (∀ j, t j ∈ Set.Icc (0 : ℝ) 1) →
      e₀ + κ * ∑ b, (halfSupportIntegral2 (D.nodePoints b) - halfSupportIntegral2 (D.interpolatedPoints t b)) ≤
        constrainedValue F T y fun b => convexHull ℝ (D.interpolatedPoints t b))
    {ε' : ℝ} (hε' : 0 < ε') (q : ℕ) (hq : 0 < q) :
    ∃ N > 0, q ∣ N ∧ ∃ t : Decoration D (Fin N → Z) (Fin N → W), t.weightedLabelSum (T.scale2 N) ≠ 0 ∧
      (∀ i, κ * N * D.clusterWeight i ≤ t.componentEntropy i) ∧
      ∑ b, t.nodeEntropy b + N * (e₀ - ε') ≤
        F.val (mkLabeled (t.weightedLabelSum (T.scale2 N)) (D.extendedPositions y)) := by
  obtain ⟨n, hn, t, hact, htFirst, htSecond⟩ := FiniteAction.exists_tensor_pow_growth_contraction F (T := T.scale2 q)
    (TensorPowers.tensorPow_ne_zero h0 q) hy hD hγ hR (κ := q * κ) (e₀ := q * e₀)
    (mul_nonneg q.cast_nonneg hκ) (fun t ψ hA => by
      rw [ψ.pow]
      simp only [FiniteAction.totalIntegralDrop]
      linarith [mul_le_mul_of_nonneg_left
        ((h (fun j => t j) fun j => (t j).2).trans (constrained_value_le_val F hA)) q.cast_nonneg])
    (mul_pos (Nat.cast_pos.2 hq) hε')
  obtain ⟨t', htPrimeFirst, htPrimeSecond, hres⟩ := FiniteAction.exists_restriction_of_pullback t
    ((Equiv.curry _ _ Z).symm.trans (finProdFinEquiv.arrowCongr (.refl Z)))
    (fun w k => w (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2)
    (fun _ x k => x (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2)
    fun z w x => FiniteAction.tensor_pow_tensor_pow_apply T n q z w x
  refine ⟨n * q, Nat.mul_pos hn hq, dvd_mul_left q n, t', RatRestricts.ne_zero_of_ne_zero hres hact,
    fun i => by rw [htPrimeSecond]; push_cast; linarith [htFirst i], ?_⟩
  simp only [htPrimeFirst]
  push_cast
  linarith [F.toTensorValuation.upper_companion hres (D.extendedPositions y)]

end AuxiliaryTheory.PlanarValuation
