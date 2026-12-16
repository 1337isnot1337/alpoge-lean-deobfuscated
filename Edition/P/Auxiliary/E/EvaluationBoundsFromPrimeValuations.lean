/- Reading edition
Defines DisjointPrimeEvaluationBound and proves it, EvaluationDegreeBound, and
LocalEvaluationBounds for all sufficiently large C by combining adjusted section-degree
estimates, log-weighted disjoint prime valuations, and pairwise common-divisor bounds.
-/

module

public import P.Auxiliary.S.SupportDegreeAndReductionDefectBounds
public import P.Auxiliary.R.RestrictedHeightEstimates
import P.Auxiliary.E.EvaluationVolumeAndLaurentCorrections
import P.Auxiliary.D.DisjointPrimeFactorsWithBoundedRemainders
import P.Auxiliary.F.FiltrationTruncationGeometry

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
namespace DegreeTheory
open ArithmeticModel
variable {A : ArithmeticModel} (d : DegreeTheory A) (C : ℝ)

def _root_.AuxiliaryTheory.primeLogWeight (s : Finset Nat.Primes) (u : ℤ) : ℝ := ∑ ℓ ∈ s, padicValInt ℓ u * Real.log ℓ

def DisjointPrimeEvaluationBound : Prop :=
  ∀ {k} (E : IntegralSupportData A k) (p : ℤ × ℤ) (ν : LocalPointData A) (𝔓 : Fin k → Finset Nat.Primes), IsCoprime p.1 p.2 →
    E.IsAdapted (intPairToRat p) → (Pairwise fun v w => Disjoint (𝔓 v) (𝔓 w)) → (∀ v, Disjoint (𝔓 v) ν.supp) →
    (d.adjustedSubspaceDegree ν (E.sectionSpace (2 * E.totalRadius)) + ht p * (norm2 (E.eval2 (intPairToRat p)) ^ 2 - E.totalRadius ^ 2) +
        (E.totalRadius + (E.eval2 (intPairToRat p)).firstMoment) * ∑ v, (E.R v - (E.z v).firstMoment) * primeLogWeight (𝔓 v) (E.u v p) -
        C * E.totalRadius ^ 2 * Real.log (2 * E.totalRadius) ≤
      ∑ v, ∑ ℓ ∈ 𝔓 v, A.localValuationPairing ℓ (E.u v p) (E.eval2 (intPairToRat p)) (E.z v) - d.adjustedFiltrationDegree ν (E.eval2 (intPairToRat p))) ∧
    ∀ v₀, E.integralMatrices v₀ = 1 → p.1.natAbs < p.2.natAbs →
      d.adjustedSubspaceDegree ν (E.sectionSpace (2 * E.totalRadius)) + ht p * (norm2 (E.eval2 (intPairToRat p)) ^ 2 - E.totalRadius ^ 2) +
        (E.totalRadius + (E.eval2 (intPairToRat p)).firstMoment) * (∑ v, (E.R v - (E.z v).firstMoment) * primeLogWeight (𝔓 v) (E.u v p) +
          (E.R v₀ - (E.z v₀).firstMoment) * Real.log |((p.2 / p.1 : ℚ) : ℝ)|) - C * E.totalRadius ^ 2 * Real.log (2 * E.totalRadius) ≤
      ∑ v, ∑ ℓ ∈ 𝔓 v, A.localValuationPairing ℓ (E.u v p) (E.eval2 (intPairToRat p)) (E.z v) +
        d.laurentVolumeCorrection (E.eval2 (intPairToRat p)) (E.z v₀) E.totalRadius (E.R v₀) (p.2 / p.1) -
            d.adjustedFiltrationDegree ν (E.eval2 (intPairToRat p))

private theorem log_two_mul_nat_nonneg (n : ℕ) : 0 ≤ Real.log (2 * n) := by
  exact_mod_cast Real.log_natCast_nonneg (2 * n)

theorem eventually_disjoint_prime_bound : ∀ᶠ C in atTop, d.DisjointPrimeEvaluationBound C := by
  filter_upwards [eventually_ge_atTop 200] with C hC k E p ν 𝔓 hc hp hd hν
  have hScaledRadiusLe := mul_le_mul_of_nonneg_right hC (mul_nonneg (sq_nonneg (E.totalRadius : ℝ)) (log_two_mul_nat_nonneg E.totalRadius))
  refine ⟨?_, fun v hLiftOne h => ?_⟩
  · have sum := IntegralEvaluation.telescoped_evaluation_bound d E ν hc hp hd hν (fun _ => 0) fun _ => IntegralEvaluation.eval_volume_le d E hc hp
    rw [Finset.sum_const_zero] at sum
    simp only [primeLogWeight]
    linarith
  · have sum := IntegralEvaluation.telescoped_evaluation_bound d E ν hc hp hd hν _ fun _ =>
      IntegralEvaluation.eval_volume_le_with_laurent d E hp hLiftOne h
    rw [IntegralEvaluation.sum_restrictedVolume_sub_eq_correction d (IntegralEvaluation.supportFiltration_eval_boundedBy E hp)] at sum
    simp only [primeLogWeight]
    linarith

section Branching
variable {k : ℕ} (E : IntegralSupportData A k) {p : ℤ × ℤ}

private theorem abs_entry_le_height (v : Fin k) (i j : Fin 2) : |E.integralMatrices v i j| ≤ E.H := by
  rw [← Int.natCast_natAbs, Nat.cast_le]
  exact (Finset.le_sup (f := fun q : Fin 2 × Fin 2 => (E.integralMatrices v q.1 q.2).natAbs) (Finset.mem_univ (i, j))).trans
    (E.bound v)

private theorem one_le_height3 (v : Fin k) : 1 ≤ E.H := by
  by_contra h
  have zero : E.integralMatrices v = 0 := by
    ext i j
    exact abs_nonpos_iff.1 ((abs_entry_le_height E v i j).trans (by omega))
  simpa [zero] using E.one v

private theorem totalRadius_zero_or_lower_bounds : E.totalRadius = 0 ∨ (1 : ℝ) ≤ E.totalRadius ∧ (1 : ℝ) ≤ E.H := by
  refine E.totalRadius.eq_zero_or_pos.imp_right fun h => ?_
  obtain ⟨v, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero h.ne'
  exact ⟨by exact_mod_cast h, by exact_mod_cast one_le_height3 E v⟩

private theorem abs_mul_add_mul_le {a b c e H N : ℤ} (ha : |a| ≤ H) (hb : |b| ≤ N) (hc : |c| ≤ H) (he : |e| ≤ N) :
    |a * b + c * e| ≤ 2 * H * N := by
  have hH := (abs_nonneg a).trans ha
  have h₁ := mul_le_mul ha hb (abs_nonneg _) hH
  have h₂ := mul_le_mul hc he (abs_nonneg _) hH
  have h₃ := abs_add_le (a * b) (c * e)
  rw [abs_mul, abs_mul] at h₃
  linarith

private theorem log_abs_u_le_height_add (hc : IsCoprime p.1 p.2) (hp : E.IsAdapted (intPairToRat p)) (v : Fin k) :
    Real.log |(E.u v p : ℝ)| ≤ ht p + Real.log (2 * E.H) := by
  have hN : (0 : ℝ) < (max p.1.natAbs p.2.natAbs : ℕ) := by exact_mod_cast IntegralEvaluation.one_le_max_abs_of_coprime hc
  have hH : (0 : ℝ) < E.H := by exact_mod_cast one_le_height3 E v
  have le : |E.u v p| ≤ 2 * E.H * (max p.1.natAbs p.2.natAbs : ℕ) :=
    abs_mul_add_mul_le (abs_entry_le_height E v 0 0) (by rw [← Int.natCast_natAbs]; omega) (abs_entry_le_height E v 0 1)
      (by rw [← Int.natCast_natAbs]; omega)
  rw [ht, add_comm, ← Real.log_mul (by positivity) hN.ne']
  exact Real.log_le_log (abs_pos.2 (Int.cast_ne_zero.2 (IntegralEvaluation.u_ne_zero_of_adapted E hp v)))
    (by simpa only [Int.cast_abs, Int.cast_mul, Int.cast_natCast, Int.cast_two] using (Int.cast_le (R := ℝ)).2 le)

private theorem pairwise_common_divisor_bound (hc : IsCoprime p.1 p.2) : Pairwise fun v w => ∃ D : ℤ, D ≠ 0 ∧
    Real.log |(D : ℝ)| ≤ 2 * Real.log (2 * E.H) ∧ ∀ m, m ∣ E.u v p → m ∣ E.u w p → m ∣ D := fun v w h => by
  have ne : E.integralMatrices v 0 0 * E.integralMatrices w 0 1 - E.integralMatrices v 0 1 * E.integralMatrices w 0 0 ≠ 0 := fun e =>
      E.pairwise_first_rows_independent h <| by
    simp only [E.cast, intMatrixCast, Matrix.map_apply]
    exact_mod_cast sub_eq_zero.1 e
  have le : |E.integralMatrices v 0 0 * E.integralMatrices w 0 1 - E.integralMatrices v 0 1 * E.integralMatrices w 0 0| ≤ (2 * E.H) ^ 2 := by
    have := abs_mul_add_mul_le (abs_entry_le_height E v 0 0) (abs_entry_le_height E w 0 1) (abs_entry_le_height E v 0 1)
      ((abs_neg _).trans_le (abs_entry_le_height E w 0 0))
    rw [mul_neg, ← sub_eq_add_neg] at this
    nlinarith
  refine ⟨_, ne, ?_, fun m => IntegralEvaluation.dvd_det_of_dvd_linear_forms hc⟩
  rw [← Nat.cast_two (R := ℝ), ← Real.log_pow]
  exact Real.log_le_log (abs_pos.2 (Int.cast_ne_zero.2 ne)) (by exact_mod_cast le)

private theorem exists_disjoint_eval_primes_with_log_bounds (hc : IsCoprime p.1 p.2) (hp : E.IsAdapted (intPairToRat p)) :
    ∃ 𝔓 : Fin k → Finset Nat.Primes, (Pairwise fun v w => Disjoint (𝔓 v) (𝔓 w)) ∧ ∀ v,
      (∀ ℓ ∈ 𝔓 v, ((ℓ : ℕ) : ℤ) ∣ E.u v p) ∧
      Real.log |(E.u v p : ℝ)| - k * (2 * Real.log (2 * E.H)) ≤ primeLogWeight (𝔓 v) (E.u v p) ∧
      ∀ y z, ∑ ℓ ∈ 𝔓 v, A.localValuationPairing ℓ (E.u v p) y z ≤
        A.globalValuationPairing (E.u v p) y z + k * (2 * Real.log (2 * E.H)) * (norm2 z.centerByFirstMoment * norm2 y.centerByFirstMoment) := by
  classical
  obtain ⟨𝔓, 𝔔, hd, h⟩ := IntegralEvaluation.exists_disjoint_prime_factor_split (IntegralEvaluation.u_ne_zero_of_adapted E hp)
    (mul_nonneg zero_le_two (log_two_mul_nat_nonneg E.H)) (pairwise_common_divisor_bound E hc)
  refine ⟨𝔓, hd, fun v => ?_⟩
  obtain ⟨decomp, mem, hBound⟩ := h v
  have all : ∀ ℓ : Nat.Primes, ((ℓ : ℕ) : ℤ) ∣ E.u v p → ℓ ∈ 𝔓 v ∪ 𝔔 v := fun ℓ hℓ =>
    Finset.mem_union.2 ((mem ℓ).1 hℓ)
  refine ⟨fun ℓ hℓ => (mem ℓ).2 (.inl hℓ), ?_, fun y z => ?_⟩
  · rw [← IntegralEvaluation.factor_log_sum_eq all, Finset.sum_union decomp, primeLogWeight]
    linarith
  · have low := Finset.sum_le_sum fun ℓ (_ : ℓ ∈ 𝔔 v) =>
      (neg_le_abs _).trans (IntegralEvaluation.abs_localValuationPairing_le ℓ (E.u v p) y z)
    rw [Finset.sum_neg_distrib, ← Finset.sum_mul] at low
    rw [valuationPairing_eq_finite_sum (IntegralEvaluation.u_ne_zero_of_adapted E hp v) y z _ all, Finset.sum_union decomp]
    linarith [mul_le_mul_of_nonneg_right hBound (mul_nonneg (normOf_nonneg z.centerByFirstMoment) (normOf_nonneg y.centerByFirstMoment))]

variable {d C} in
private theorem AdjustedSectionDegreeBound.adjustedDegree_lower_at_twice_radius (h : d.AdjustedSectionDegreeBound C)
    (ν : LocalPointData A) :
    -∑ v, d.adjustedFiltrationDegree ν (E.z v) - 4 * C * (E.totalRadius ^ 2 * Real.log (2 * E.H) + E.totalRadius ^ 2 * Real.log (2 * E.totalRadius)) ≤
      d.adjustedSubspaceDegree ν (E.sectionSpace (2 * E.totalRadius)) := by
  refine le_of_eq_of_le ?_ (h E ν _ le_rfl)
  rw [Finset.sum_neg_distrib, Nat.cast_mul, Nat.cast_two]
  rcases totalRadius_zero_or_lower_bounds E with h₀ | ⟨hR, hH⟩
  · simp [h₀]
  · rw [Real.log_mul (x := 2 * E.H) (by positivity) (by positivity)]
    ring

private theorem centered_norm_sq_weighted_lower (hp : E.IsAdapted (intPairToRat p)) {R : ℕ} (hR : ∀ v, E.R v =
    R) (t : ℝ) {ln δ : Fin k → ℝ}
    (hδ : ∀ v, 0 ≤ δ v) (h : ∀ v, t - δ v ≤ ln v) :
    t * norm2 (E.eval2 (intPairToRat p)).centerByFirstMoment ^ 2 - 4 * k * R ^ 2 * ∑ v, δ v ≤ t * (norm2 (E.eval2
        (intPairToRat p)) ^ 2 - E.totalRadius ^ 2) +
      (E.totalRadius + (E.eval2 (intPairToRat p)).firstMoment) * ∑ v, (E.R v - (E.z v).firstMoment) * ln v := by
  have totalRadius : (E.totalRadius : ℝ) = k * R := by simp [LocalModels.Data2.totalRadius, hR]
  have inner : t * (E.totalRadius - (E.eval2 (intPairToRat p)).firstMoment) - 2 * R * ∑ v, δ v ≤ ∑ v, (E.R v - (E.z v).firstMoment) * ln v := by
    rw [IntegralEvaluation.eval_firstMoment_eq_sum E hp, LocalModels.Data2.totalRadius, Nat.cast_sum,
        ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    obtain ⟨low, high⟩ := abs_le.1 (IntegralEvaluation.abs_firstMoment_le (E.int v))
    have := mul_le_mul_of_nonneg_left (h v) (sub_nonneg.2 high)
    have := mul_le_mul_of_nonneg_right low (hδ v)
    rw [← hR v]
    linarith
  obtain ⟨low, high⟩ := abs_le.1 (IntegralEvaluation.abs_firstMoment_le (IntegralEvaluation.supportFiltration_eval_boundedBy E hp))
  have hMulInner := mul_le_mul_of_nonneg_left inner (neg_le_iff_add_nonneg'.1 low)
  have range := mul_le_mul_of_nonneg_right high
    (mul_nonneg R.cast_nonneg (Finset.sum_nonneg fun v (_ : v ∈ Finset.univ) => hδ v))
  rw [Filtration2.normOf_centerByFirstMoment_sq (show mass2 (A.M.Sub Unit) = 1 from A.mass)]
  rw [totalRadius] at hMulInner range ⊢
  linarith
end Branching

theorem eventually_evaluation_degree_bound : ∀ᶠ C in atTop, d.EvaluationDegreeBound C := by
  obtain ⟨C₁, hSecBound, h₁⟩ := (d.eventually_adjusted_section_bound.and (eventually_ge_atTop 0)).exists
  obtain ⟨C₂, star, h₂⟩ := (d.eventually_disjoint_prime_bound.and (eventually_ge_atTop 0)).exists
  filter_upwards [eventually_ge_atTop (8 * C₁ + C₂)] with C hC k E p hc hp
  have low := hSecBound.adjustedDegree_lower_at_twice_radius E (LocalPointData.triv A)
  have main := (star E p (LocalPointData.triv A) (fun _ => ∅) hc hp (fun _ _ _ => by simp) fun _ => by simp).1
  have height := mul_nonneg (Real.log_natCast_nonneg (max p.1.natAbs p.2.natAbs)) (sq_nonneg (norm2 (E.eval2 (intPairToRat p))))
  simp only [primeLogWeight, Finset.sum_empty, mul_zero, Finset.sum_const_zero, adjustedD_triv] at low main
  rw [← ht] at height
  rcases totalRadius_zero_or_lower_bounds E with h₀ | ⟨hR, hH⟩
  · simp only [h₀, Nat.cast_zero] at low main ⊢
    linarith
  have hLogTwoH : Real.log (2 * E.H) ≤ Real.log (2 * E.H * E.totalRadius) := Real.log_le_log (by positivity) (by nlinarith)
  have hLogRadiusLe : Real.log (2 * E.totalRadius) ≤ Real.log (2 * E.H * E.totalRadius) := Real.log_le_log (by positivity) (by nlinarith)
  have sq := sq_nonneg (E.totalRadius : ℝ)
  linarith [mul_le_mul_of_nonneg_left hLogTwoH (mul_nonneg h₁ sq), mul_le_mul_of_nonneg_left hLogRadiusLe (mul_nonneg h₁ sq),
    mul_le_mul_of_nonneg_left hLogRadiusLe (mul_nonneg h₂ sq),
    mul_le_mul_of_nonneg_right hC (mul_nonneg sq ((log_two_mul_nat_nonneg E.totalRadius).trans hLogRadiusLe))]

private theorem combined_errors_le_evaluationError {C C₁ C₂ : ℝ} (h₁ : 0 ≤ C₁) (h₂ : 0 ≤ C₂) (hC : 4 * C₁ + C₂ + 10 ≤ C) (k R H : ℕ) :
    4 * C₁ * ((k * R : ℕ) ^ 2 * Real.log (2 * H) + (k * R : ℕ) ^ 2 * Real.log (2 * (k * R : ℕ))) +
      C₂ * (k * R : ℕ) ^ 2 * Real.log (2 * (k * R : ℕ)) + 10 * (k ^ 3 * R ^ 2 * Real.log (2 * H)) ≤ evaluationError C k R H := by
  have hkSqLeCube : (k : ℝ) ^ 2 ≤ k ^ 3 := by
    rw [pow_succ _ 2, sq]
    exact_mod_cast Nat.mul_le_mul_right k (Nat.le_mul_self k)
  have X := mul_nonneg (sq_nonneg (R : ℝ)) (log_two_mul_nat_nonneg H)
  have Y := mul_nonneg (sq_nonneg ((k * R : ℕ) : ℝ)) (log_two_mul_nat_nonneg (k * R))
  have X' := mul_nonneg (pow_nonneg k.cast_nonneg 3) X
  rw [evaluationError, mul_assoc 2 (k : ℝ)]
  rw [Nat.cast_mul] at Y ⊢
  linarith [mul_le_mul_of_nonneg_right hC X', mul_le_mul_of_nonneg_right hC Y, mul_nonneg h₂ X',
    mul_le_mul_of_nonneg_right hkSqLeCube (mul_nonneg h₁ X)]

theorem eventually_local_evaluation_bounds : ∀ᶠ C in atTop, d.LocalEvaluationBounds C := by
  obtain ⟨C₁, hSecBound, h₁⟩ := (d.eventually_adjusted_section_bound.and (eventually_ge_atTop 0)).exists
  obtain ⟨C₂, star, h₂⟩ := (d.eventually_disjoint_prime_bound.and (eventually_ge_atTop 0)).exists
  filter_upwards [eventually_ge_atTop (4 * C₁ + C₂ + 10)] with C hC k E R p ν hR hc hp hν
  have totalRadius : E.totalRadius = k * R := by simp [LocalModels.Data2.totalRadius, hR]
  obtain ⟨𝔓, hd, share⟩ := exists_disjoint_eval_primes_with_log_bounds E hc hp
  obtain ⟨fin, inf⟩ := star E p ν 𝔓 hc hp hd fun v =>
    Finset.disjoint_left.2 fun ℓ hℓ hlMem => hν ℓ hlMem v ((share v).1 ℓ hℓ)
  have low := hSecBound.adjustedDegree_lower_at_twice_radius E ν
  have err := totalRadius ▸ combined_errors_le_evaluationError h₁ h₂ hC k R E.H
  have hLogTwoH := log_two_mul_nat_nonneg E.H
  have hProdLe : ∀ v, norm2 (E.z v).centerByFirstMoment * norm2 (E.eval2 (intPairToRat p)).centerByFirstMoment ≤ k * R ^ 2 := fun v => by
    have := mul_le_mul (IntegralEvaluation.norm_centerByFirstMoment_le_radius (E.int v)) (IntegralEvaluation.norm_centerByFirstMoment_le_radius
        (IntegralEvaluation.supportFiltration_eval_boundedBy E hp)) (normOf_nonneg _) (by positivity)
    rw [hR, totalRadius, Nat.cast_mul] at this
    linarith
  have hSumLe : ∑ v, ∑ ℓ ∈ 𝔓 v, A.localValuationPairing ℓ (E.u v p) (E.eval2 (intPairToRat p)) (E.z v) ≤
      ∑ v, A.globalValuationPairing (E.u v p) (E.eval2 (intPairToRat p)) (E.z v) + 2 * (k ^ 3 *
          R ^ 2 * Real.log (2 * E.H)) := by
    refine (Finset.sum_le_sum fun v _ => ((share v).2.2 _ _).trans (add_le_add_right
      (mul_le_mul_of_nonneg_left (hProdLe v) (by positivity)) _)).trans_eq ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have mid : ∀ ln deficit : Fin k → ℝ, (∀ v, 0 ≤ deficit v) →
      (∀ v, ht p - deficit v ≤ Real.log |(E.u v p : ℝ)| + ln v) →
      ht p * norm2 (E.eval2 (intPairToRat p)).centerByFirstMoment ^ 2 - 4 * k * R ^ 2 * ∑ v, deficit v - 8 * (k ^ 3 * R ^ 2 * Real.log (2 * E.H)) ≤
        ht p * (norm2 (E.eval2 (intPairToRat p)) ^ 2 - E.totalRadius ^ 2) + (E.totalRadius + (E.eval2 (intPairToRat p)).firstMoment) *
          (∑ v, (E.R v - (E.z v).firstMoment) * primeLogWeight (𝔓 v) (E.u v p) + ∑ v, (E.R v - (E.z v).firstMoment) * ln v) := by
    intro ln deficit pos h
    have := centered_norm_sq_weighted_lower E hp hR (ht p) (ln := fun v => primeLogWeight (𝔓 v) (E.u v p) + ln v)
      (δ := fun v => deficit v + k * (2 * Real.log (2 * E.H))) (fun v => add_nonneg (pos v) (by positivity))
      fun v => by linarith [(share v).2.1, h v]
    simp only [mul_add (E.R _ - _ : ℝ), Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at this
    linarith
  have hLogDiffLe : ∀ v, ht p - max (ht p - Real.log |(E.u v p : ℝ)|) 0 ≤ Real.log |(E.u v p : ℝ)| + 0 := fun v => by
    linarith [le_max_left (ht p - Real.log |(E.u v p : ℝ)|) 0]
  refine ⟨?_, fun v => ?_, fun v₀ hLiftOne h => ?_⟩
  · have := mid (fun _ => 0) _ (fun v => le_max_right _ 0) hLogDiffLe
    simp only [mul_zero, Finset.sum_const_zero, add_zero] at this
    linarith
  · have hValuationPairingLe := (le_abs_self _).trans (abs_valuationPairing_le
      (IntegralEvaluation.u_ne_zero_of_adapted E hp v) (E.eval2 (intPairToRat p)) (E.z v))
    have err := combined_errors_le_evaluationError (C := C) le_rfl le_rfl (by linarith) k R E.H
    have hkLeCube : (k : ℝ) ≤ k ^ 3 := by exact_mod_cast Nat.le_self_pow three_ne_zero k
    have X := mul_nonneg (sq_nonneg (R : ℝ)) hLogTwoH
    linarith [mul_le_mul_of_nonneg_right (log_abs_u_le_height_add E hc hp v)
        (mul_nonneg (normOf_nonneg (E.z v).centerByFirstMoment) (normOf_nonneg (E.eval2 (intPairToRat p)).centerByFirstMoment)),
      mul_le_mul_of_nonneg_left (hProdLe v) hLogTwoH, mul_le_mul_of_nonneg_right hkLeCube X,
      mul_nonneg (pow_nonneg k.cast_nonneg 3) X]
  ·
    have node : ht p = Real.log |(E.u v₀ p : ℝ)| + Real.log |((p.2 / p.1 : ℚ) : ℝ)| := by
      have u : E.u v₀ p = p.1 := by simp [IntegralSupportData.u, hLiftOne]
      have h₁ : (p.1 : ℝ) ≠ 0 := Int.cast_ne_zero.2 (u ▸ IntegralEvaluation.u_ne_zero_of_adapted E hp v₀)
      have h₂ : (p.2 : ℝ) ≠ 0 := Int.cast_ne_zero.2 (by omega)
      simp [u, IntegralEvaluation.height_eq_log_abs_snd h, Real.log_div h₂ h₁]
    have := mid (fun v => if v = v₀ then Real.log |((p.2 / p.1 : ℚ) : ℝ)| else 0)
      (fun v => if v ≠ v₀ then max (ht p - Real.log |(E.u v p : ℝ)|) 0 else 0) (fun v => by positivity) fun v => by
        by_cases e : v = v₀
        · simp [e, node]
        · simpa only [ne_eq, e, not_false_eq_true, ite_true, ite_false] using hLogDiffLe v
    have main := inf v₀ hLiftOne h
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, ← Finset.sum_filter] at this
    rw [show d.laurentVolumeCorrection (E.eval2 (intPairToRat p)) (E.z v₀) (k * R) R =
        d.laurentVolumeCorrection _ _ E.totalRadius (E.R v₀) by rw [totalRadius, hR]]
    linarith

end DegreeTheory
end AuxiliaryTheory
