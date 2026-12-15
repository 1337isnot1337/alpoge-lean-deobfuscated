/- Reading edition
Writes discriminant factors as node-difference products, bounds their logarithmic sizes
and prime decompositions, and combines these with endomorphism order estimates to
establish a split slope bound.
-/

module

public import P.Zeta.F.FiberDegreeBoundViaSecondFamily

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.WeightedStepFiberCompatibility.ApproximationBounds2

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.ArithmeticModel AuxiliaryTheory.LocalModels AuxiliaryTheory.PrimeCoordinates MetricCone

theorem discriminant_factor_eq_prod {A : ArithmeticModel} {k : ℕ} (F : Probabilistic.UniformNodeData A k) (v : Fin k) :
    F.nodePolyExceptEval v = ∏ w ∈ Finset.univ.erase v, (F.node v - F.node w) := by
  simp [Probabilistic.UniformNodeData.nodePolyExceptEval, Probabilistic.UniformNodeData.nodePolyExcept2, Polynomial.eval_prod]

theorem eval_ne_zero2 {A : ArithmeticModel} {k : ℕ} (F : Probabilistic.UniformNodeData A k) (v : Fin k) : F.nodePolyExceptEval v ≠ 0 := by
  rw [discriminant_factor_eq_prod]
  refine Finset.prod_ne_zero_iff.mpr fun w hw => sub_ne_zero.mpr fun h => ?_
  exact (Finset.ne_of_mem_erase hw) (F.inj h).symm

theorem lam_nonneg {A : ArithmeticModel} {k : ℕ} (F : Probabilistic.UniformNodeData A k) (v : Fin k) : 0 ≤ F.localNodeWeight v := by
  unfold Probabilistic.UniformNodeData.localNodeWeight
  apply Real.log_nonneg
  have h := eval_ne_zero2 F v
  have : (1 : ℤ) ≤ |F.nodePolyExceptEval v| := Int.one_le_abs h
  exact_mod_cast this

theorem log_abs_node_poly_except_eval_le {A : ArithmeticModel} {k : ℕ} (F : Probabilistic.UniformNodeData A k) (H : ℕ) (hH : 1 ≤ H)
    (hNodeAbsLe2 : ∀ v, |F.node v| ≤ H) (v : Fin k) : F.localNodeWeight v ≤ k * Real.log (2 * H) := by
  have hL : 0 ≤ Real.log (2 * H) := Real.log_nonneg (by
    have : (1 : ℝ) ≤ H := by exact_mod_cast hH
    linarith)
  unfold Probabilistic.UniformNodeData.localNodeWeight
  rw [discriminant_factor_eq_prod]
  push_cast
  rw [Finset.abs_prod, Real.log_prod]
  · calc ∑ w ∈ Finset.univ.erase v, Real.log |(F.node v : ℝ) - F.node w|
        ≤ ∑ w ∈ Finset.univ.erase v, Real.log (2 * H) := by
          refine Finset.sum_le_sum fun w hw => ?_
          have hNodeDiffNeZero : (F.node v : ℝ) - F.node w ≠ 0 := by
            have : F.node v - F.node w ≠ 0 := sub_ne_zero.mpr fun h =>
              (Finset.ne_of_mem_erase hw) (F.inj h).symm
            exact_mod_cast this
          apply Real.log_le_log (abs_pos.mpr hNodeDiffNeZero)
          have h1 : |(F.node v : ℝ)| ≤ H := by exact_mod_cast hNodeAbsLe2 v
          have h2 : |(F.node w : ℝ)| ≤ H := by exact_mod_cast hNodeAbsLe2 w
          calc |(F.node v : ℝ) - F.node w| ≤ |(F.node v : ℝ)| + |(F.node w : ℝ)| := abs_sub _ _
            _ ≤ 2 * H := by linarith
      _ = ((Finset.univ.erase v).card : ℝ) * Real.log (2 * H) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ k * Real.log (2 * H) := by
          apply mul_le_mul_of_nonneg_right _ hL
          have : (Finset.univ.erase v).card ≤ k := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
            omega
          exact_mod_cast this
  · intro w hw
    have : F.node v - F.node w ≠ 0 := sub_ne_zero.mpr fun h => (Finset.ne_of_mem_erase hw) (F.inj h).symm
    exact abs_ne_zero.mpr (by exact_mod_cast this)

theorem sum_log_balanced_le {A : ArithmeticModel} {k : ℕ} (F : Probabilistic.UniformNodeData A k) (H : ℕ) (hH : 1 ≤ H)
    (hNodeAbsLe2 : ∀ v, |F.node v| ≤ H) : ∑ v, F.localNodeWeight v ≤ k ^ 2 * Real.log (2 * H) := by
  calc ∑ v, F.localNodeWeight v ≤ ∑ _v : Fin k, (k : ℝ) * Real.log (2 * H) :=
        Finset.sum_le_sum fun v _ => log_abs_node_poly_except_eval_le F H hH hNodeAbsLe2 v
    _ = k ^ 2 * Real.log (2 * H) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

theorem prime_log_weight_nonneg {A : ArithmeticModel} {k : ℕ} (F : Probabilistic.UniformNodeData A k) (v : Fin k) (ℓ : Nat.Primes) :
    0 ≤ F.localLogNodeWeight v ℓ := by
  unfold Probabilistic.UniformNodeData.localLogNodeWeight
  exact mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)

theorem sum_prime_log_weights_eq {A : ArithmeticModel} {k : ℕ} (F : Probabilistic.UniformNodeData A k) (v : Fin k) :
    ∑ ℓ ∈ FourPointHeights.primeDivisors (F.nodePolyExceptEval v).natAbs, F.localLogNodeWeight v ℓ = F.localNodeWeight v := by
  set n := (F.nodePolyExceptEval v).natAbs with hn
  have habs : |(F.nodePolyExceptEval v : ℝ)| = (n : ℝ) := by rw [hn, Nat.cast_natAbs, Int.cast_abs]
  unfold Probabilistic.UniformNodeData.localNodeWeight
  rw [habs, Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]
  symm
  calc ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * Real.log p
      = ∑ p ∈ n.primeFactors.filter Nat.Prime, (n.factorization p : ℝ) * Real.log p := by
        rw [Finset.filter_true_of_mem fun p hp => Nat.prime_of_mem_primeFactors hp]
    _ = ∑ p ∈ (n.primeFactors.subtype Nat.Prime).map (Function.Embedding.subtype _),
          (n.factorization p : ℝ) * Real.log p := by rw [Finset.subtype_map]
    _ = ∑ ℓ ∈ n.primeFactors.subtype Nat.Prime, (n.factorization ℓ : ℝ) * Real.log ℓ :=
        Finset.sum_map _ _ _
    _ = _ := Finset.sum_congr rfl fun ℓ _ => by
        unfold Probabilistic.UniformNodeData.localLogNodeWeight
        rw [Nat.factorization_def _ ℓ.2]
        rfl

theorem endomorphism_orders_nonneg {k' : ℕ} {A : ArithmeticModel} (D' : LocalModels.Data2 A.M k') (ℓ : Nat.Primes) (x : ZMod ℓ) (q : ℕ) :
    0 ≤ ZeroEstimates.filtrationDefect ℓ D'.supportFiltration x q := by
  unfold ZeroEstimates.filtrationDefect
  exact MeasureTheory.integral_nonneg fun a => ZeroEstimates.local_defect_nonneg ℓ (D'.supportFiltration.deg a) x q

theorem exists_split_slope_bound : ∃ C : ℝ, ∀ (A : ArithmeticModel) (d : DegreeTheory A) (k : ℕ) (F : Probabilistic.UniformNodeData A k) (a H k' : ℕ)
    (D' : LocalModels.Data2 A.M k') (b : ℕ) (err hDist7 : ℝ),
    1 ≤ a → 1 ≤ H → (∀ v, |F.node v| ≤ H) → (∀ w v, F.u a w v ≠ 0) → 2 ≤ k' → 1 ≤ b → b ∣ 2 * F.radius8 →
    (∀ v, D'.IsAdapted (kernelVector (F.E.g v))) → 0 ≤ hDist7 → 0 ≤ err →
    (∀ v, dist (F.E.z v) (((k' : NNReal))⁻¹ • D'.supportFiltration.eval2 (kernelVector (F.E.g v))) ≤ hDist7) →
    (∀ (ℓ : Nat.Primes) (q : ℕ), ∑ v : ZMod ℓ, ZeroEstimates.filtrationDefect ℓ D'.supportFiltration v q ≤ err) →
    ∃ w : Fin k, d.D (F.E.eval2 (intPairToRat (F.point2 a w))) ≤
      ∑ v, d.D (F.E.z v) + Real.log a * F.gramDefect +
        12 * F.radius8 * k ^ 2 * Real.log (2 * H) * (2 * hDist7 + b) +
        4 * F.radius8 * k ^ 2 * Real.log (2 * H) * err / ((k' : ℝ) * b) +
        C * k * (2 * F.radius8 : ℕ) ^ 2 * Real.log (Real.exp 1 * k) +
        C * k ^ 2 * (2 * F.radius8 : ℕ) * Real.log (2 * a * H * k * (2 * F.radius8 : ℕ)) := by
  obtain ⟨C, hC⟩ := Probabilistic.UniformNodeData.fiber_degree_bound_pairing
  refine ⟨C, ?_⟩
  intro A d k F a H k' D' b err hDist7 ha hH hNodeAbsLe2 hu hk' hb hBAux hoff hZDist hSumLe hdist hValEq
  have hCInstance := hC A d k F a H k' D' b ha hH hNodeAbsLe2 hu hk' hb hBAux hoff
  have hKPos : (0 : ℝ) < k := by
    have := F.two_le
    exact_mod_cast (by omega : 0 < k)
  obtain ⟨w, -, hw⟩ := Finset.exists_le_of_sum_le (s := Finset.univ)
    (f := fun w => d.D (F.E.eval2 (intPairToRat (F.point2 a w))))
    (g := fun _ => (1 / k : ℝ) * ∑ w, d.D (F.E.eval2 (intPairToRat (F.point2 a w))))
    ⟨⟨0, by have := F.two_le; omega⟩, Finset.mem_univ _⟩
    (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
        mul_one_div_cancel hKPos.ne', one_mul])
  have hw' : d.D (F.E.eval2 (intPairToRat (F.point2 a w))) ≤ (1 / k : ℝ) * ∑ w, d.D (F.E.eval2 (intPairToRat (F.point2 a w))) := hw
  refine ⟨w, ?_⟩
  have hS := sum_log_balanced_le F H hH hNodeAbsLe2
  have hBNonneg : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have hA : 6 * ((2 * F.radius8 : ℕ) : ℝ) * ∑ v, F.localNodeWeight v *
      (2 * dist (F.E.z v) (((k' : NNReal))⁻¹ • D'.supportFiltration.eval2 (kernelVector (F.E.g v))) + b) ≤
      12 * F.radius8 * k ^ 2 * Real.log (2 * H) * (2 * hDist7 + b) := by
    have h1 : ∑ v, F.localNodeWeight v *
        (2 * dist (F.E.z v) (((k' : NNReal))⁻¹ • D'.supportFiltration.eval2 (kernelVector (F.E.g v))) + b) ≤
        (∑ v, F.localNodeWeight v) * (2 * hDist7 + b) := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun v _ =>
        mul_le_mul_of_nonneg_left (by linarith [hdist v]) (lam_nonneg F v)
    have h2 : (∑ v, F.localNodeWeight v) * (2 * hDist7 + b) ≤ (k ^ 2 * Real.log (2 * H)) * (2 * hDist7 + b) :=
      mul_le_mul_of_nonneg_right hS (by linarith)
    have hR : (0 : ℝ) ≤ 6 * ((2 * F.radius8 : ℕ) : ℝ) := by positivity
    calc _ ≤ 6 * ((2 * F.radius8 : ℕ) : ℝ) * ((k ^ 2 * Real.log (2 * H)) * (2 * hDist7 + b)) :=
          mul_le_mul_of_nonneg_left (h1.trans h2) hR
      _ = _ := by push_cast; ring
  have hB : 2 * ((2 * F.radius8 : ℕ) : ℝ) / ((k' : ℝ) * b) * ∑ v, ∑ ℓ ∈ FourPointHeights.primeDivisors (F.nodePolyExceptEval v).natAbs,
      F.localLogNodeWeight v ℓ * ZeroEstimates.filtrationDefect ℓ D'.supportFiltration (F.node v : ZMod ℓ) b ≤
      4 * F.radius8 * k ^ 2 * Real.log (2 * H) * err / ((k' : ℝ) * b) := by
    have h1 : ∀ v, ∑ ℓ ∈ FourPointHeights.primeDivisors (F.nodePolyExceptEval v).natAbs,
        F.localLogNodeWeight v ℓ * ZeroEstimates.filtrationDefect ℓ D'.supportFiltration (F.node v : ZMod ℓ) b ≤ F.localNodeWeight v * err := by
      intro v
      rw [← sum_prime_log_weights_eq F v, Finset.sum_mul]
      refine Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left ?_ (prime_log_weight_nonneg F v ℓ)
      exact le_trans (Finset.single_le_sum (f := fun x => ZeroEstimates.filtrationDefect ℓ D'.supportFiltration x b)
        (fun x _ => endomorphism_orders_nonneg D' ℓ x b) (Finset.mem_univ (F.node v : ZMod ℓ))) (hValEq ℓ b)
    have h2 : ∑ v, ∑ ℓ ∈ FourPointHeights.primeDivisors (F.nodePolyExceptEval v).natAbs,
        F.localLogNodeWeight v ℓ * ZeroEstimates.filtrationDefect ℓ D'.supportFiltration (F.node v : ZMod ℓ) b ≤ (k ^ 2 * Real.log (2 * H)) * err :=
      calc _ ≤ ∑ v, F.localNodeWeight v * err := Finset.sum_le_sum fun v _ => h1 v
        _ = (∑ v, F.localNodeWeight v) * err := (Finset.sum_mul _ _ _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_right hS hSumLe
    have hc : (0 : ℝ) ≤ 2 * ((2 * F.radius8 : ℕ) : ℝ) / ((k' : ℝ) * b) := by positivity
    calc _ ≤ 2 * ((2 * F.radius8 : ℕ) : ℝ) / ((k' : ℝ) * b) * ((k ^ 2 * Real.log (2 * H)) * err) :=
          mul_le_mul_of_nonneg_left h2 hc
      _ = _ := by push_cast; ring
  linarith [hCInstance, hw', hA, hB]

end ZetaTheory.WeightedStepFiberCompatibility.ApproximationBounds2
