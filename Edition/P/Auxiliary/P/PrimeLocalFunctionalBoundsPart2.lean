/- Reading edition
Uses minimal flat Liouville data to bound a log ℓ weighted sum over primes of gaps between
valuation and stabilized ℓ-adic cost, and builds a prime local functional from the chain
condition.
-/

module

public import P.Auxiliary.P.PrimeExponentHeightBoundPart2
public import P.Auxiliary.S.StabilizedCostValuationPropertiesPart2
import P.Auxiliary.T.TotalIntegralDropBoundsPart2

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AuxiliaryTheory.PlanarValuation
variable {V P : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)]

theorem prime_sum_tensor_defect_le (C : MinimalFlatLiouvilleData) {T : (∀ v, X v) → ℚ} (hT : Integral T) (h0 : T ≠ 0)
    (y : V → EuclideanPlane) (t : V)
    (A : Finset (X t)) (hA : ∀ x, T x ≠ 0 → x t ∈ A) {epsilon4 j h G : ℝ} (hEpsilonPos : 0 < epsilon4) (hj : 0 ≤ j)
    (hG : Flat.halfSupportIntegral y ≤ G) (hGPos3 : 0 < G)
    (hLowerBound18 : HasUniformSpreadGain T y (C.F.val (mkLabeled T y) - epsilon4) (Real.log A.card - j))
    (hh : ∀ a, open Classical in ∑ x with x t = a, |(T x : ℝ)| ≤ Real.exp h)
    (S : Finset ℕ) (hS : ∀ ℓ ∈ S, ℓ.Prime) (z : ℕ → DiagonalProductData V) :
    ∑ ℓ ∈ S, Real.log ℓ *
      (C.F.val (mkLabeled (tensor2 T (z ℓ).toTensor2) y) - valClosure C.F.toTensorValuation ℓ G (tensor2 T (z ℓ).toTensor2) y) ≤ h + j := by
  haveI : Nonempty V := ⟨t⟩
  obtain ⟨w, hw⟩ := DiagonalProductData.exists_equivalent_big_tensor fun i : S => z i
  obtain ⟨ord, hOrd, ht⟩ := SequentialCertificate.exists_injective_order_min t
  have hTensorCertificate : SequentialCertificate.HasSequentialCertificate (tensor2 T w.toTensor2) y ord (h + 0) (j + 0)
      {F | C.F.val (mkLabeled (tensor2 T w.toTensor2) y) - epsilon4 ≤ F.val (mkLabeled (tensor2 T w.toTensor2) y)} := by
    refine (SequentialCertificate.certificate_of_fiber_sum_bound hOrd ht A hA (fun F hF => hLowerBound18 F ?_) hh).tensor2
      (SequentialCertificate.certificate_diagonal_product hOrd w) h0 w.diagonal_product_ne_zero
    rw [Set.mem_setOf_eq, C.F.mul _ _ y h0 w.diagonal_product_ne_zero, F.mul _ _ y h0 w.diagonal_product_ne_zero] at hF
    linarith [SequentialCertificate.flat_val_diagonal_product_eq C.F F w y]
  have hsum := SequentialCertificate.HasSequentialCertificate.sum_log_mul_deficit_le C (hT.tensor2 w.curve_coordinates_integral_over_x)
    (tensor_ne_zero h0 w.diagonal_product_ne_zero) hEpsilonPos (by linarith) hG hGPos3 hTensorCertificate hS
  simp only [add_zero] at hsum
  refine le_trans (sum_le_sum fun ℓ hℓ => ?_) hsum
  exact mul_le_mul_of_nonneg_left (SequentialCertificate.deficit_tensor_le_diagonal_product (hS ℓ hℓ)
    ((C.F.g_eq_half_support_integral y).trans_le hG) hGPos3 hw h0 ⟨ℓ, hℓ⟩) (Real.log_natCast_nonneg ℓ)

theorem pairModel_property (C : MinimalFlatLiouvilleData) [Nonempty V] {ℓ : ℕ} (hℓ : ℓ.Prime) (y : V → EuclideanPlane) {G : ℝ}
    (hG : Flat.halfSupportIntegral y ≤ G)
    (hGPos3 : 0 < G) : ShiftChainCondition C.F.toTensorValuation ℓ G y := by
  intro z
  have h1 := prime_sum_tensor_defect_le (epsilon4 := 1) (j := 0) (h := 0) C (integral_diagonal (A := Unit) univ)
    (diagonal_ne_zero univ) y (Classical.arbitrary V) univ (fun _ _ => mem_univ _) one_pos le_rfl
    hG hGPos3 (fun F _ => by simpa using diagonal_indicator_growth_bound (M := Unit) F univ_nonempty y)
    (fun a => by simp [diagonalIndicator]) {ℓ} (by simpa using hℓ) fun _ => z
  have he : Equivalent (tensor2 (diagonalIndicator (A := Unit) (univ : Finset V)) z.toTensor2) z.toTensor2 :=
    Equivalent.of_equiv3 (fun _ => Equiv.uniqueProd _ _) fun x => by simp [tensor2, diagonalIndicator]
  have hd := SequentialCertificate.valuation_deficit_congr hℓ ((C.F.g_eq_half_support_integral y).trans_le hG) hGPos3 he z.diagonal_product_ne_zero
  simp only [SequentialCertificate.totalIntegralDrop] at hd
  simp only [sum_singleton, add_zero, hd] at h1
  by_contra hc
  linarith [mul_pos (Real.log_pos (Nat.one_lt_cast.2 hℓ.one_lt)) (sub_pos.2 (not_le.1 hc))]

theorem prime_sum_defect_le (C : MinimalFlatLiouvilleData) {T : (∀ v, X v) → ℚ} (hT : Integral T)
    (h0 : T ≠ 0) (y : V → EuclideanPlane) (t : V)
    (A : Finset (X t)) (hA : ∀ x, T x ≠ 0 → x t ∈ A) {epsilon4 j h G : ℝ} (hEpsilonPos : 0 < epsilon4) (hj : 0 ≤ j)
    (hG : Flat.halfSupportIntegral y ≤ G) (hGPos3 : 0 < G)
    (hLowerBound18 : HasUniformSpreadGain T y (C.F.val (mkLabeled T y) - epsilon4) (Real.log A.card - j))
    (hh : ∀ a, open Classical in ∑ x with x t = a, |(T x : ℝ)| ≤ Real.exp h)
    (S : Finset ℕ) (hS : ∀ ℓ ∈ S, ℓ.Prime) :
    ∑ ℓ ∈ S, Real.log ℓ * (C.F.val (mkLabeled T y) - diagonalStabilizedCost C.F.toTensorValuation ℓ G T y) ≤ h + j := by
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  obtain ⟨ε, hε, hEpsMulLt⟩ := exists_pos_mul_lt hδ (∑ ℓ ∈ S, Real.log ℓ)
  have hz : ∀ ℓ : ℕ, ∃ z : DiagonalProductData V, valClosure C.F.toTensorValuation ℓ G (tensor2 T z.toTensor2) y - C.F.val (mkLabeled z.toTensor2 y) <
      diagonalStabilizedCost C.F.toTensorValuation ℓ G T y + ε := fun ℓ => by
    obtain ⟨r, ⟨z, rfl⟩, hr⟩ := Real.lt_sInf_add_pos
      (s := {r | ∃ z : DiagonalProductData V, r = valClosure C.F.toTensorValuation ℓ G (tensor2 T z.toTensor2) y - C.F.val (mkLabeled z.toTensor2 y)})
      ⟨_, ⟨0, finZeroElim, finZeroElim⟩, rfl⟩ hε
    exact ⟨z, hr⟩
  choose z hz using hz
  have key := prime_sum_tensor_defect_le C hT h0 y t A hA hEpsilonPos hj hG hGPos3 hLowerBound18 hh S hS z
  have hsum : ∑ ℓ ∈ S, Real.log ℓ * (C.F.val (mkLabeled T y) - diagonalStabilizedCost C.F.toTensorValuation ℓ G T y) ≤
      ∑ ℓ ∈ S, (Real.log ℓ *
        (C.F.val (mkLabeled (tensor2 T (z ℓ).toTensor2) y) - valClosure C.F.toTensorValuation ℓ G (tensor2 T (z ℓ).toTensor2) y) +
        Real.log ℓ * ε) := by
    refine sum_le_sum fun ℓ _ => ?_
    rw [C.F.mul _ _ y h0 (z ℓ).diagonal_product_ne_zero, ← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith [hz ℓ]) (Real.log_natCast_nonneg ℓ)
  rw [sum_add_distrib, ← sum_mul] at hsum
  linarith

def _root_.AuxiliaryTheory.MinimalFlatLiouvilleData.primeLocalFunctional (C : MinimalFlatLiouvilleData) [Nonempty V] {ℓ : ℕ} (hℓ : ℓ.Prime)
    (y : V → EuclideanPlane) (hy : 0 < Flat.halfSupportIntegral y) : WeightedValuationBounds V :=
  PlanarValuation.primeLocalFunctional hℓ (C.F.g_eq_half_support_integral y).le hy (pairModel_property C hℓ y le_rfl hy)

end AuxiliaryTheory.PlanarValuation
