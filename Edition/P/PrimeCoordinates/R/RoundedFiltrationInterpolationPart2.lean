/- Reading edition
Uses rounded truncations and evaluation transfer to construct a bounded filtration
approximating integer samples with error at most τ + 1 + β and total degree at most kR²/4.
-/

module

public import P.PrimeCoordinates.E.EntropyBoundsAndBoxCutApproximationPart2
public import P.PrimeCoordinates.P.PenalizedEnergyEvaluationBounds

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.EventMeasure
open MetricCone

section SaturatedFiltration
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

theorem bounded_of_integerStep2 {z : M.F} {R : ℕ} (h : LocalModels.IsIntegerStep z R) : IsBoundedBy z R := by
  obtain ⟨hc, hlo, hhi⟩ := h
  refine ⟨hlo, fun a ha => ?_⟩
  have hR : (R : ℝ) + 1 ≤ ((⌈a⌉ : ℤ) : ℝ) := by
    have : (R : ℤ) < ⌈a⌉ := Int.lt_ceil.2 (by exact_mod_cast ha)
    exact_mod_cast this
  rw [hc a, ← le_bot_iff, ← hhi]
  exact z.anti hR

theorem rounded_trunc_dist_le (hM : M.mass2 = 1) (R : ℕ) (z : M.F) :
    dist z (LocalModels.normalizeTrunc R z) ≤ dist z (z.truncate2 R) + 1 := by
  have hDistLe : dist (z.truncate2 R) (LocalModels.normalizeTrunc R z) ≤ 1 := by
    have := Filtration2.dist_discretize_le (θ := 0) one_pos (z.truncate2 R)
    rwa [show mass2 (M.Sub Unit) = 1 from hM, Real.sqrt_one, mul_one] at this
  linarith [dist_triangle z (z.truncate2 R) (LocalModels.normalizeTrunc R z)]

def roundedChartData {k : ℕ} (c : Fin k → K) (h : Function.Injective c) (R : ℕ) (z : Fin k → M.F) :
    LocalModels.Data2 M k where
  g v := LocalModels.chartMatrix (c v : OnePoint K)
  det v := det_chart_matrix (c v)
  pairwise_first_rows_independent := pairwise_chart_det_ne_zero h
  z v := LocalModels.normalizeTrunc R (z v)
  R _ := R
  int v := LocalModels.boundedBy_rounded_truncation R (z v)

variable [Infinite K] {hM : M.mass2 = 1}

theorem support_degree_le_radius_sq_div_four (hM : M.mass2 = 1) {k : ℕ} (D : LocalModels.Data2 M k) :
    D.supportFiltration.degree4 ≤ (D.degree2 : ℝ) ^ 2 / 4 := by
  have p₀ : ((1, 0) : K × K) ≠ 0 := by simp
  set N := norm2 (D.supportFiltration.eval2 (1, 0))
  have hNormConst3 : ∀ p : K × K, p ≠ 0 → norm2 (D.supportFiltration.eval2 p) = N := fun p hp =>
    (sq_eq_sq₀ (normOf_nonneg _) (normOf_nonneg _)).1 (by rw [← D.supportFiltration.generic_self_eq_fiber_norm_sq hp, D.supportFiltration.generic_self_eq_fiber_norm_sq p₀])
  have hcon : ∀ v, D.supportFiltration.truncatedLocalPairing (D.g v) (D.z v) (D.R v) ≤ D.R v * N := fun v => by
    have hp : ((-D.g v 0 1, D.g v 0 0) : K × K) ≠ 0 := fun h0 => D.det v (by
      simp_all [Matrix.det_fin_two])
    refine (LocalModels.truncated_local_pairing_bounds (D.det v) D.supportFiltration _ _ (D.int v)).2.trans
      ((le_abs_self _).trans ((abs_inner_le_norm_mul_norm _ _).trans ?_))
    rw [hNormConst3 _ hp]
    exact mul_le_mul_of_nonneg_right ((bounded_of_integerStep2 (D.int v)).norm_le_of_boundedBy hM).1 (normOf_nonneg _)
  have hsum := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hcon v
  rw [← Finset.sum_mul, ← Nat.cast_sum, ← LocalModels.Data2.degree2] at hsum
  have hDef := D.filtrationScore_supportFiltration
  rw [LocalModels.Data2.filtrationScore, D.supportFiltration.generic_self_eq_fiber_norm_sq p₀] at hDef
  nlinarith [sq_nonneg ((D.degree2 : ℝ) - 2 * N)]

theorem exists_bounded_support_lift (L : EvaluationTransfer M hM) {k : ℕ} (D : LocalModels.Data2 M k) : ∃ h : Filtration2 L.S,
    (∀ s, L.evalAt s h = D.supportFiltration.eval2 (s, 1)) ∧ IsBoundedBy h D.degree2 ∧ L.totalDegree2 h ≠ ∞ ∧
      (L.totalDegree2 h).toReal ≤ (D.degree2 : ℝ) ^ 2 / 4 := by
  obtain ⟨h, hFiberPoint, third_joint_of_generation_and_bounds, -⟩ := L.hn D
  have hNormConst3 : ∀ s, L.evalAt s h = D.supportFiltration.eval2 (s, 1) := fun s => Filtration2.ext (funext (hFiberPoint s))
  have hle : L.totalDegree2 h ≤ ENNReal.ofReal ((D.degree2 : ℝ) ^ 2 / 4) :=
    third_joint_of_generation_and_bounds.trans (ENNReal.ofReal_le_ofReal (support_degree_le_radius_sq_div_four hM D))
  refine ⟨h, hNormConst3, ?_, (hle.trans_lt ENNReal.ofReal_lt_top).ne,
    ENNReal.toReal_le_of_le_ofReal (by positivity) hle⟩
  rw [← L.evalAt_bounded_iff 0, hNormConst3]
  exact bounded_of_integerStep2 (D.supportFiltration_eval_boundedBy (by simp))
end SaturatedFiltration

theorem exists_bounded_integer_interpolant {K : Type} [Field K] [Infinite K] {M : FiniteRankModel.{0} K} {hM : M.mass2 = 1}
    (L : EvaluationTransfer M hM) (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p] {k : ℕ}
    (hk : 0 < k) (hc : Function.Injective fun v : Fin k => ((((v : ℕ) : ℤ)) : K))
    (Φ : ℤ → M.F) (R : ℕ) {β τ : ℝ} (clip : ∀ s, dist (Φ s) ((Φ s).truncate2 R) ≤ τ)
    (hβ : ∀ s, dist (hDataZ p (fun v : Fin k => (v : ℕ)) (fun v => Φ (v : ℕ)) s)
      ((k : ℝ≥0) • Φ s) ≤ k * β) :
    ∃ χ : Filtration2 L.S, IsBoundedBy χ R ∧ L.totalDegree2 χ ≠ ∞ ∧ (L.totalDegree2 χ).toReal ≤ k * R ^ 2 / 4 ∧
      ∀ s : ℤ, dist (L.evalAt (s : K) χ) (Φ s) ≤ τ + 1 + β := by
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
  set D := roundedChartData _ hc R fun v : Fin k => Φ (v : ℕ)
  have hRadiusEq : (D.degree2 : ℝ) = k * R := by simp [LocalModels.Data2.degree2, D, roundedChartData]
  obtain ⟨h, hNormConst3, hAux, hfin, third_joint_of_generation_and_bounds⟩ := exists_bounded_support_lift L D
  refine ⟨(k : ℝ≥0)⁻¹ • h, ?_, ?_, ?_, fun s => ?_⟩
  · simpa [hRadiusEq, hk'.ne'] using hAux.smul (k : ℝ≥0)⁻¹
  · rw [L.totalDegree_smul]
    exact ENNReal.mul_ne_top ENNReal.coe_ne_top hfin
  · rw [L.totalDegree_smul, ENNReal.toReal_mul, ENNReal.coe_toReal, NNReal.coe_inv, NNReal.coe_natCast,
      inv_mul_le_iff₀ hk']
    exact third_joint_of_generation_and_bounds.trans_eq (by rw [hRadiusEq]; ring)
  · have hSumBound := (dist_eval_int_le_sum p hc D.z (fun v => Φ (v : ℕ)) s).trans (Finset.sum_le_sum
      fun v (_ : v ∈ Finset.univ) => (dist_comm _ _).trans_le
        ((rounded_trunc_dist_le hM R _).trans (add_le_add_left (clip (v : ℕ)) 1)))
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hSumBound
    have hΦ : Φ s = (k : ℝ≥0)⁻¹ • (k : ℝ≥0) • Φ s := by
      rw [← mul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 hk.ne'), one_smul]
    rw [L.evalAt_smul, hNormConst3, ← eval_int_eq_generic_fiber p hc hM D (fun _ => rfl) s, hΦ, MetricCone.dist_smul_smul,
      NNReal.coe_inv, NNReal.coe_natCast, inv_mul_le_iff₀ hk']
    linarith [dist_triangle (hDataZ p (fun v : Fin k => (v : ℕ)) D.z s)
      (hDataZ p (fun v : Fin k => (v : ℕ)) (fun v => Φ (v : ℕ)) s) ((k : ℝ≥0) • Φ s), hβ s]

end AuxiliaryTheory.PrimeCoordinates.EventMeasure
