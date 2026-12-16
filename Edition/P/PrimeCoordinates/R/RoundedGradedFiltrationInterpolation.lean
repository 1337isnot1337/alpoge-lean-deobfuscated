/- Reading edition
Builds rounded chart data and bounds D.supportFiltration.degree4 ≤ D.totalRadius^2/4
for infinite K, M.mass2 = 1. For perfect char-p K with truncation bound τ and residual
β, EvaluationTransfer yields R-bounded χ, totalDegree2 ≤ k*R^2/4, error ≤ τ+1+β.
-/

module

public import P.PrimeCoordinates.B.BoxWitnessConstruction
public import P.PrimeCoordinates.E.EvaluationResidualAndHeightEstimates

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.EventMeasure
open MetricCone

section SaturatedFiltration
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

theorem bounded_of_integerStep2 {z : M.F} {R : ℕ} (h : LocalModels.IsIntegerStep z R) : IsBoundedBy z R := by
  refine ⟨h.2.1, fun a ha => le_bot_iff.1 ?_⟩
  have : ((R : ℤ) : ℝ) + 1 ≤ (⌈a⌉ : ℤ) := by exact_mod_cast Int.lt_ceil.2 (show ((R : ℤ) : ℝ) < a by simpa using ha)
  rw [h.1 a, ← h.2.2]
  exact z.anti (by simpa using this)

theorem rounded_trunc_dist_le (hM : M.mass2 = 1) (R : ℕ) (z : M.F) : dist z (LocalModels.normalizeTrunc R z) ≤ dist z (z.truncate2 R) + 1 := by
  have hm : mass2 (M.Sub Unit) = 1 := hM
  refine (dist_triangle _ (z.truncate2 R) _).trans (add_le_add le_rfl ?_)
  simpa [hm, LocalModels.normalizeTrunc] using Filtration2.dist_discretize_le (θ := 0) one_pos (z.truncate2 R)

def roundedChartData {k : ℕ} (c : Fin k → K) (h : Function.Injective c) (R : ℕ) (z : Fin k → M.F) : LocalModels.Data2 M k where
  g v := LocalModels.chartMatrix (c v : OnePoint K)
  det v := chartMatrix_det_ne_zero2 (c v)
  pairwise_first_rows_independent := chartMatrix_pairwise_cross h
  z v := LocalModels.normalizeTrunc R (z v)
  R _ := R
  int v := LocalModels.boundedBy_rounded_truncation R (z v)

variable [Infinite K] {hM : M.mass2 = 1}

theorem support_degree_le_degree_sq_div_four (hM : M.mass2 = 1) {k : ℕ} (D : LocalModels.Data2 M k) : D.supportFiltration.degree4 ≤ (D.totalRadius : ℝ) ^ 2 / 4 := by
  have pt : ((0, 1) : K × K) ≠ 0 := by simp
  set N := norm2 (D.supportFiltration.eval2 (0, 1))
  have fib : ∀ p ≠ 0, norm2 (D.supportFiltration.eval2 p) = N := fun p hp => by
    rw [← sq_eq_sq₀ (normOf_nonneg _) (normOf_nonneg _), ← D.supportFiltration.generic_self_eq_fiber_norm_sq hp, ← D.supportFiltration.generic_self_eq_fiber_norm_sq pt]
  have con : ∀ v, D.supportFiltration.truncatedLocalPairing (D.g v) (D.z v) (D.R v) ≤ D.R v * N := fun v => by
    have ne : ((-D.g v 0 1, D.g v 0 0) : K × K) ≠ 0 := fun e => D.det v <| by
      rw [Prod.mk_eq_zero, neg_eq_zero] at e
      rw [Matrix.det_fin_two, e.1, e.2, zero_mul, zero_mul, sub_zero]
    refine (LocalModels.truncated_local_pairing_bounds (D.det v) D.supportFiltration _ _ (D.int v)).2.trans ((le_abs_self _).trans ((abs_inner_le_norm_mul_norm _ _).trans ?_))
    rw [fib _ ne]
    exact mul_le_mul_of_nonneg_right ((bounded_of_integerStep2 (D.int v)).norm_le_of_boundedBy hM).1 (normOf_nonneg _)
  have sum := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => con v
  have deg := D.filtrationScore_supportFiltration
  rw [LocalModels.Data2.filtrationScore, D.supportFiltration.generic_self_eq_fiber_norm_sq pt] at deg
  rw [← Finset.sum_mul, ← Nat.cast_sum, ← LocalModels.Data2.totalRadius] at sum
  nlinarith [sq_nonneg (D.totalRadius - 2 * N)]

theorem exists_bounded_support_lift (L : EvaluationTransfer M hM) {k : ℕ} (D : LocalModels.Data2 M k) : ∃ h : Filtration2 L.S,
    (∀ s, L.evalAt s h = D.supportFiltration.eval2 (s, 1)) ∧ IsBoundedBy h D.totalRadius ∧ L.totalDegree2 h ≠ ∞ ∧ (L.totalDegree2 h).toReal ≤ (D.totalRadius : ℝ) ^ 2 / 4 := by
  obtain ⟨h, ev, dg, -⟩ := L.hn D
  have fib : ∀ s, L.evalAt s h = D.supportFiltration.eval2 (s, 1) := fun s => Filtration2.ext (funext (ev s))
  refine ⟨h, fib, (L.evalAt_bounded_iff 0).1 ?_, ne_top_of_le_ne_top ENNReal.ofReal_ne_top dg, ?_⟩
  · rw [fib]
    exact bounded_of_integerStep2 (D.supportFiltration_eval_boundedBy (by simp))
  · exact ENNReal.toReal_le_of_le_ofReal (by positivity) (dg.trans (ENNReal.ofReal_le_ofReal (support_degree_le_degree_sq_div_four hM D)))
end SaturatedFiltration

theorem exists_bounded_integer_interpolant {K : Type} [Field K] [Infinite K] {M : FiniteRankModel.{0} K} {hM : M.mass2 = 1} (L : EvaluationTransfer M hM) (p : ℕ)
    [Fact p.Prime] [CharP K p] [PerfectRing K p] {k : ℕ} (hk : 0 < k)
    (hc : Function.Injective fun v : Fin k => ((((v : ℕ) : ℤ)) : K)) (Φ : ℤ → M.F) (R : ℕ) {β τ : ℝ}
    (clip : ∀ s, dist (Φ s) ((Φ s).truncate2 R) ≤ τ)
    (hβ : ∀ s, dist (fiberInterpInt p (fun v : Fin k => (v : ℕ)) (fun v => Φ (v : ℕ)) s) ((k : ℝ≥0) • Φ s) ≤ k * β) :
    ∃ χ : Filtration2 L.S, IsBoundedBy χ R ∧ L.totalDegree2 χ ≠ ∞ ∧ (L.totalDegree2 χ).toReal ≤ k * R ^ 2 / 4 ∧
      ∀ s : ℤ, dist (L.evalAt (s : K) χ) (Φ s) ≤ τ + 1 + β := by
  have pos : (0 : ℝ) < k := by exact_mod_cast hk
  set D := roundedChartData _ hc R fun v : Fin k => Φ (v : ℕ)
  have totalRadius : (D.totalRadius : ℝ) = k * R := by simp [LocalModels.Data2.totalRadius, D, roundedChartData]
  obtain ⟨h, fib, range, fin, dg⟩ := exists_bounded_support_lift L D
  refine ⟨(k : ℝ≥0)⁻¹ • h, ?_, ?_, ?_, fun s => ?_⟩
  · simpa [totalRadius, pos.ne'] using range.smul (k : ℝ≥0)⁻¹
  · rw [L.totalDegree_smul]
    exact ENNReal.mul_ne_top ENNReal.coe_ne_top fin
  · rw [L.totalDegree_smul, ENNReal.toReal_mul, ENNReal.coe_toReal, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_le_iff₀ pos]
    exact dg.trans_eq (by rw [totalRadius]; ring)
  · have hInterpDistLe : dist (fiberInterpInt p (fun v : Fin k => (v : ℕ)) D.z s) (fiberInterpInt p (fun v : Fin k => (v : ℕ)) (fun v => Φ (v : ℕ)) s) ≤
        k * (τ + 1) := by
      refine (dist_eval_int_le_sum p hc _ _ s).trans ((Finset.sum_le_card_nsmul _ _ (τ + 1) fun v _ => ?_).trans_eq
        (by rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]))
      rw [dist_comm]
      exact (rounded_trunc_dist_le hM R _).trans (add_le_add_left (clip _) 1)
    have hScale12 : Φ s = (k : ℝ≥0)⁻¹ • (k : ℝ≥0) • Φ s := by
      rw [← mul_smul, inv_mul_cancel₀ (by exact_mod_cast hk.ne'), one_smul]
    rw [L.evalAt_smul, fib, ← eval_int_eq_generic_fiber p hc hM D (fun _ => rfl) s, hScale12, MetricCone.dist_smul_smul, NNReal.coe_inv,
      NNReal.coe_natCast, inv_mul_le_iff₀ pos]
    linarith [dist_triangle (fiberInterpInt p (fun v : Fin k => (v : ℕ)) D.z s)
      (fiberInterpInt p (fun v : Fin k => (v : ℕ)) (fun v => Φ (v : ℕ)) s) ((k : ℝ≥0) • Φ s), hβ s]

end AuxiliaryTheory.PrimeCoordinates.EventMeasure
