/- Reading edition
Selects one node from each block and bounds the mean squared distance to normalized
generic fibers using single-coordinate changes and a Gram estimate.
-/

import P.Arithmetic.P.PreliminaryLevelApproximationFramework
import P.PrimeCoordinates.U.UniformResamplingAndCollisionBounds
import P.PrimeCoordinates.C.ChartGenericFiberMomentsAndStability

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.PreliminaryApproximation
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone Finset

namespace sampledFiberAverageEstimate

variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} {k : ℕ}

theorem fiber_dist_le_of_one_change [Infinite K] (D D' : LocalModels.Data2 M k) (b : Fin k) (hg : ∀ a ≠ b, D.g a = D'.g a)
    (hz : ∀ a ≠ b, D.z a = D'.z a) {p : K × K} (hp : p ≠ 0) :
    dist (D.supportFiltration.eval2 p) (D'.supportFiltration.eval2 p) ≤ norm2 (D.z b) + norm2 (D'.z b) := by
  classical
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by have := b.pos; omega⟩
  let drop : LocalModels.Data2 M (j + 1) → LocalModels.Data2 M (j + 1) := fun E =>
    { E with z := Function.update E.z b 0, R := Function.update E.R b 0,
             int := fun a => by
               by_cases h : a = b
               · subst h; simpa using GenericFiberSampling.isIntegerStep_zero
               · simpa [Function.update_of_ne h] using E.int a }
  let combined_hypotheses : LocalModels.Data2 M j :=
    { g := D.g ∘ b.succAbove, det := fun v => D.det _,
      pairwise_first_rows_independent := fun v w h => D.pairwise_first_rows_independent (b.succAbove_right_injective.ne h),
      z := D.z ∘ b.succAbove, R := D.R ∘ b.succAbove, int := fun v => D.int _ }
  have controlled_approx_of_same_point : ∀ E : LocalModels.Data2 M (j + 1), dist (E.supportFiltration.eval2 p) ((drop E).supportFiltration.eval2 p) ≤ norm2 (E.z b) := fun E => by
    refine (LocalModels.dist_supportFiltration_eval_le E (drop E) rfl p hp).trans_eq ?_
    rw [Finset.sum_eq_single b (fun a _ ha => by simp [drop, Function.update_of_ne ha]) (by simp)]
    simp [drop, norm2]
  have left : ∀ E : LocalModels.Data2 M (j + 1), (∀ a ≠ b, E.g a = D.g a) → (∀ a ≠ b, E.z a = D.z a) →
      (drop E).supportFiltration.eval2 p = combined_hypotheses.supportFiltration.eval2 p := fun E hE hEPrime => by
    have := LocalModels.support_genericFiber_reindex_translate combined_hypotheses (drop E) b.succAboveEmb 0
      (fun v => ⟨1, by simp [drop, combined_hypotheses, hE _ (b.succAbove_ne v)]⟩)
      (fun v => by simp [drop, combined_hypotheses, hEPrime _ (b.succAbove_ne v)])
      (fun w hw => by
        obtain rfl : w = b := by simpa using hw
        simp [drop]) p 1 one_ne_zero
    simpa using this
  have e₁ := left D (fun _ _ => rfl) (fun _ _ => rfl)
  have e₂ := left D' (fun a ha => (hg a ha).symm) (fun a ha => (hz a ha).symm)
  have n₁ := controlled_approx_of_same_point D
  have n₂ := controlled_approx_of_same_point D'
  rw [e₁] at n₁
  rw [e₂] at n₂
  linarith [dist_triangle_right (D.supportFiltration.eval2 p) (D'.supportFiltration.eval2 p) (combined_hypotheses.supportFiltration.eval2 p)]


def branchSpace {m' : ℕ} (σ : Fin k → Fin m') (a : Fin k) : ℕ := (finProdFinEquiv (a, σ a) : ℕ) + 1

theorem nodeIndex_cast_injective {m' : ℕ} (σ : Fin k → Fin m') : Function.Injective (branchSpace σ) := fun _ _ h =>
  (Prod.mk.inj (finProdFinEquiv.injective (Fin.ext (Nat.succ_injective h)))).1

theorem nodeIndex_mem {m' : ℕ} (σ : Fin k → Fin m') (a : Fin k) : 1 ≤ branchSpace σ a ∧ branchSpace σ a ≤ k * m' :=
  ⟨Nat.le_add_left 1 _, (finProdFinEquiv (a, σ a)).2⟩

theorem node_index_update_self {m' : ℕ} (σ : Fin k → Fin m') (b : Fin k) (i : Fin m') :
    branchSpace (Function.update σ b i) b = (finProdFinEquiv (b, i) : ℕ) + 1 := by
  simp [branchSpace]

theorem node_index_update_ne {m' : ℕ} (σ : Fin k → Fin m') {a b : Fin k} (h : a ≠ b) (i : Fin m') :
    branchSpace (Function.update σ b i) a = branchSpace σ a := by
  simp [branchSpace, Function.update_of_ne h]

variable [CharZero K]

def chartData (z : ℕ → M.F) {R : ℕ} (hz : ∀ s, LocalModels.IsIntegerStep (z s) R) (x : Fin k → ℕ) (hx : Function.Injective x) :
    LocalModels.Data2 M k where
  g a := intMatrixCast K !![1, -(x a : ℤ); 0, 1]
  det a := by simp [Matrix.det_fin_two]
  pairwise_first_rows_independent a b h := by simpa [intMatrixCast] using (hx.ne h).symm
  z a := z (x a)
  R _ := R
  int a := hz _

theorem generic_inner_le_sum_node_gram (z : ℕ → M.F) {R : ℕ} (hz : ∀ s, LocalModels.IsIntegerStep (z s) R) (x : Fin k → ℕ)
    (hx : Function.Injective x) :
    (chartData z hz x hx).supportFiltration.genericInner (chartData z hz x hx).supportFiltration ≤
      ∑ a, pairing2 (z (x a)) ((chartData z hz x hx).supportFiltration.eval2 ((x a : K), 1)) := by
  rw [← LocalModels.Data2.filtrationScore_supportFiltration, LocalModels.Data2.filtrationScore]
  have dg := GenericFiberSampling.saturatedFiltration_degree_nonneg (chartData z hz x hx).supportFiltration
  have hSumEstimate4 : ∀ a, (chartData z hz x hx).supportFiltration.truncatedLocalPairing ((chartData z hz x hx).g a) ((chartData z hz x hx).z a)
      ((chartData z hz x hx).R a) ≤ pairing2 (z (x a)) ((chartData z hz x hx).supportFiltration.eval2 ((x a : K), 1)) := fun a => by
    have := (LocalModels.truncated_local_pairing_bounds ((chartData z hz x hx).det a) (chartData z hz x hx).supportFiltration _ _
      ((chartData z hz x hx).int a)).2
    have e : (-(chartData z hz x hx).g a 0 1, (chartData z hz x hx).g a 0 0) = ((x a : K), 1) := by
      simp [chartData, intMatrixCast]
    rwa [e] at this
  linarith [Finset.sum_le_sum fun a (_ : a ∈ univ) => hSumEstimate4 a]

theorem normalized_energy_inequality {k G E r : ℝ} (hk : 0 < k) (h : G - k * E ≤ k * (2 * r ^ 2)) :
    r ^ 2 + k⁻¹ ^ 2 * G - 2 * k⁻¹ * E ≤ r ^ 2 - k⁻¹ ^ 2 * G + 4 * r ^ 2 * k⁻¹ := by
  have scaledSeq := mul_le_mul_of_nonneg_left h (sq_nonneg k⁻¹)
  have e₁ : k⁻¹ ^ 2 * (G - k * E) = k⁻¹ ^ 2 * G - k⁻¹ * E := by field_simp
  have e₂ : k⁻¹ ^ 2 * (k * (2 * r ^ 2)) = 2 * r ^ 2 * k⁻¹ := by field_simp
  linarith

end sampledFiberAverageEstimate

open sampledFiberAverageEstimate in
theorem choose_samples : sampledFiberAverageEstimate := by
  intro K _ _ M k m' R z r hk hm hz hr
  classical
  have : NeZero m' := ⟨by omega⟩
  let D : (Fin k → Fin m') → LocalModels.Data2 M k := fun σ => chartData z hz (branchSpace σ) (nodeIndex_cast_injective σ)
  let h : (Fin k → Fin m') → ℕ → M.F := fun σ x => (D σ).supportFiltration.eval2 ((x : K), 1)
  let G : (Fin k → Fin m') → ℝ := fun σ => (D σ).supportFiltration.genericInner (D σ).supportFiltration
  let f : Fin k → (Fin k → Fin m') → ℝ := fun b σ => pairing2 (z (branchSpace σ b)) (h σ (branchSpace σ b))
  let q : (Fin k → Fin m') → Fin k → Fin m' → ℝ := fun σ b i =>
    pairing2 (z (branchSpace (Function.update σ b i) b)) (h σ (branchSpace (Function.update σ b i) b))
  have hrZeroCond : 0 ≤ r := hr 0 ▸ dist_nonneg
  have deg : ∀ σ, G σ ≤ ∑ b, f b σ := fun σ => generic_inner_le_sum_node_gram z hz (branchSpace σ) (nodeIndex_cast_injective σ)
  have move : ∀ σ b i, f b (Function.update σ b i) - q σ b i ≤ 2 * r ^ 2 := fun σ b i => by
    refine (inner_sub_le_norm_mul_dist _ _ _).trans ?_
    have controlled_approx_of_same_point : dist (h (Function.update σ b i) (branchSpace (Function.update σ b i) b))
        (h σ (branchSpace (Function.update σ b i) b)) ≤ r + r :=
      (fiber_dist_le_of_one_change (D (Function.update σ b i)) (D σ) b
        (fun a ha => by simp [D, chartData, node_index_update_ne σ ha])
        (fun a ha => by simp [D, chartData, node_index_update_ne σ ha]) (GenericFiberSampling.pointToModel_ne_zero (K := K) _)).trans_eq
        (congrArg₂ (· + ·) (hr _) (hr _))
    rw [hr]
    nlinarith
  have avg : ∀ σ, (k : ℝ) * (𝔼 s : Fin (k * m'), pairing2 (z (s + 1)) (h σ (s + 1))) = ∑ b, 𝔼 i, q σ b i := fun σ => by
    rw [← Fintype.expect_equiv finProdFinEquiv (fun p => pairing2 (z (finProdFinEquiv p + 1)) (h σ (finProdFinEquiv p + 1)))
      _ (fun _ => rfl), ← univ_product_univ, expect_product]
    have := Fintype.card_mul_expect fun b : Fin k => 𝔼 i, q σ b i
    rw [Fintype.card_fin] at this
    rw [← this]
    simp only [q, node_index_update_self]
  have swap : 𝔼 σ, ∑ b, 𝔼 i, f b (Function.update σ b i) = 𝔼 σ, ∑ b, f b σ := by
    rw [expect_sum_comm, expect_sum_comm]
    exact sum_congr rfl fun b _ => GenericFiberSampling.expect_update_eq_expect (f b) b
  have bound : ∀ σ, ∑ b, 𝔼 i, f b (Function.update σ b i) - ∑ b, 𝔼 i, q σ b i ≤ k * (2 * r ^ 2) := fun σ => by
    rw [← sum_sub_distrib]
    calc _ ≤ ∑ _b : Fin k, 2 * r ^ 2 := sum_le_sum fun b _ => by
          rw [← expect_sub_distrib]
          exact expect_le univ_nonempty fun i _ => move σ b i
      _ = k * (2 * r ^ 2) := by simp
  have mean : 𝔼 σ, (G σ - k * 𝔼 s : Fin (k * m'), pairing2 (z (s + 1)) (h σ (s + 1))) ≤ k * (2 * r ^ 2) := by
    have le : 𝔼 σ, (G σ - k * 𝔼 s : Fin (k * m'), pairing2 (z (s + 1)) (h σ (s + 1))) ≤
        𝔼 σ, ((∑ b, f b σ - ∑ b, 𝔼 i, f b (Function.update σ b i)) +
          (∑ b, 𝔼 i, f b (Function.update σ b i) - ∑ b, 𝔼 i, q σ b i)) :=
      expect_le_expect fun σ _ => by rw [avg]; linarith [deg σ]
    have e : 𝔼 σ, (∑ b, f b σ - ∑ b, 𝔼 i, f b (Function.update σ b i)) = 0 := by
      rw [expect_sub_distrib, swap, sub_self]
    rw [expect_add_distrib, e, zero_add] at le
    exact le.trans (expect_le univ_nonempty fun σ _ => bound σ)
  obtain ⟨σ, -, hσ⟩ := exists_le_of_expect_le univ_nonempty mean
  refine ⟨branchSpace σ, D σ, nodeIndex_mem σ, fun a => rfl, fun a => rfl, fun a => rfl, ?_⟩
  have norm : ∀ x : ℕ, norm2 (h σ x) ^ 2 = G σ := fun x => ((D σ).supportFiltration.generic_self_eq_fiber_norm_sq (GenericFiberSampling.pointToModel_ne_zero _)).symm
  have term : ∀ s : Fin (k * m'), dist (z (s + 1)) ((k : ℝ≥0)⁻¹ • h σ (s + 1)) ^ 2 =
      r ^ 2 + (k : ℝ)⁻¹ ^ 2 * G σ - 2 * (k : ℝ)⁻¹ * pairing2 (z (s + 1)) (h σ (s + 1)) := fun s => by
    rw [dist_sq_eq_norm_sq_sub_inner, normOf_smul, inner_smul_right2, hr, mul_pow, norm]
    push_cast
    ring
  have zero : norm2 ((k : ℝ≥0)⁻¹ • (D σ).supportFiltration.eval2 (0, 1)) ^ 2 = (k : ℝ)⁻¹ ^ 2 * G σ := by
    rw [normOf_smul, mul_pow, ← (D σ).supportFiltration.generic_self_eq_fiber_norm_sq (GenericFiberSampling.pointToModel_ne_zero _)]
    push_cast
    rfl
  have : NeZero (k * m') := ⟨Nat.mul_ne_zero hk.ne' hm.ne'⟩
  change 𝔼 s : Fin (k * m'), dist (z (s + 1)) ((k : ℝ≥0)⁻¹ • h σ (s + 1)) ^ 2 ≤ _
  rw [expect_congr rfl fun s _ => term s, zero, expect_sub_distrib, expect_add_distrib, ← mul_expect,
    ← mul_expect, Fintype.expect_const, Fintype.expect_const, div_eq_mul_inv]
  exact normalized_energy_inequality (by exact_mod_cast hk) hσ

end ArithmeticCore.E.PreliminaryApproximation
