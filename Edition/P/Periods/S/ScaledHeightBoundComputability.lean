/- Reading edition
Combines computability of bounded double sums, theta sampling estimates, and factorial and
height increments to establish computability of the final scaled bound.
-/

import P.Periods.C.ConcreteEstimateInterfaces
import P.Periods.C.ComputableThetaBoundComponents

namespace PeriodLatticeRealization.ConcreteEstimates.TranscendenceBasisAlgSize

open Finset Bound3 Computable2.tailComplementSum

open private computable_combinedSystemBound_of_dimension from P.Periods.R.RootsOfUnityHeightRescaling

variable {e C : ℕ → ℕ → ℕ} {α : Type} [Primcodable α] {g N d k t : α → ℕ}

theorem computable_double_sum_range_succ {f : α → ℕ → ℕ → ℕ} (ht : Computable t)
    (hf : Computable fun x : α × ℕ × ℕ => f x.1 x.2.1 x.2.2) :
    Computable fun x => ∑ g ∈ range (t x + 1), ∑ k ∈ range (t x + 1), f x g k :=
  show Computable fun x => ((List.range (t x + 1)).map fun g => ((List.range (t x + 1)).map (f x g)).sum).sum from
    list_nat_sum (map (computable_list_range4 (computable_succ ht)) (list_nat_sum (map (computable_list_range4 (computable_succ (ht.comp .fst)))
      (hf.comp ((Computable.fst.comp .fst).pair ((Computable.snd.comp .fst).pair .snd))))))

variable (he : Computable₂ e) (hC : Computable₂ C) (hg : Computable g) (hN : Computable N) (hd : Computable d)
include he hC hg hN hd

theorem computable_theta_sampling_sum : Computable fun x => thetaSamplingSumBound e C (g x) (N x) (d x) := by
  obtain ⟨r, hr, hComputeR⟩ : ∃ r, Computable r ∧ ∀ x, thetaSamplingHeightFactor (g x) (N x) (d x) = r x :=
    ⟨_, computable_sampling_height_factor hg hN hd, fun _ => rfl⟩
  obtain ⟨c, hc, hcSpec⟩ : ∃ c, Computable c ∧ ∀ x, thetaLogHeightComparisonBound (g x) (N x) = c x :=
    ⟨_, Computable₂.comp (f := thetaLogHeightComparisonBound) (HeightConstants.computable_log_height_comparison.comp computable_combinedSystemBound_of_dimension) hg hN,
      fun _ => rfl⟩
  obtain ⟨D, hD, hComputeD⟩ : ∃ D : α × ℕ → ℕ, Computable D ∧ ∀ x j, thetaSamplingDegree (e j) (g x) (N x) (r x) = D (x, j) :=
    ⟨_, computable_sampling_degree (hg.comp .fst) (hN.comp .fst) he .snd (hr.comp .fst), fun _ _ => rfl⟩
  obtain ⟨T, hT, eT⟩ : ∃ T : α × ℕ → ℕ, Computable T ∧ ∀ x j, bound (e j) (thetaHeightBoundInput (g x) (N x) (r x)) = T (x, j) :=
    ⟨_, (computable_corrected_bound he).comp .snd ((computable_height_bound_input hg hN hr).comp .fst), fun _ _ => rfl⟩
  obtain ⟨m, hm, em⟩ : ∃ m, Computable m ∧ ∀ x,
      thetaSectionDimBound (g x) (N x) ((List.range (d x + 1)).map fun j => D (x, j)).sum = m x :=
    ⟨_, computable_orbit_index_bound hg hN (list_nat_sum (map (computable_list_range4 (add hd (.const 1))) hD)), fun _ => rfl⟩
  obtain ⟨S, hS, hSumEq42⟩ : ∃ S : α × ℕ → ℕ, Computable S ∧ ∀ x j,
      ((List.range (T (x, j) + 1)).map (C j)).sum = S (x, j) :=
    ⟨_, list_nat_sum (map (h := fun x n => C x.2 n) (computable_list_range4 (add hT (.const 1)))
      (hC.comp (Computable.snd.comp .fst) .snd)), fun _ _ => rfl⟩
  simp only [thetaSamplingSumBound, hComputeR, hcSpec, hComputeD, eT, em, hSumEq42]
  fun_prop

theorem computable_auxiliary_height_sum : Computable fun x => auxiliaryHeightSum e C (g x) (N x) (d x) := by
  obtain ⟨r, hr, hComputeR⟩ : ∃ r, Computable r ∧ ∀ x, thetaSamplingHeightFactor (g x) (N x) (d x) = r x :=
    ⟨_, computable_sampling_height_factor hg hN hd, fun _ => rfl⟩
  obtain ⟨D, hD, hComputeD⟩ : ∃ D : α × ℕ → ℕ, Computable D ∧ ∀ x j, thetaSamplingDegree (e j) (g x) (N x) (r x) = D (x, j) :=
    ⟨_, computable_sampling_degree (hg.comp .fst) (hN.comp .fst) he .snd (hr.comp .fst), fun _ _ => rfl⟩
  obtain ⟨S, hS, hSumEq42⟩ : ∃ S, Computable S ∧ ∀ x, thetaSamplingSumBound e C (g x) (N x) (d x) = S x :=
    ⟨_, computable_theta_sampling_sum he hC hg hN hd, fun _ => rfl⟩
  obtain ⟨Z, hZComp, eZ⟩ : ∃ Z, Computable Z ∧ ∀ x, boundedListsTotalLength (3 ^ (1 + S x * 2 + 4 ^ g x * d x + d x)) = Z x :=
    ⟨_, computable_logNumeratorSupport.comp (by fun_prop), fun _ => rfl⟩
  simp only [auxiliaryHeightSum, hComputeR, hComputeD, hSumEq42, eZ]
  exact add (list_nat_sum (map (computable_list_range4 (add hd (.const 1))) hD)) (add (.const 1) hZComp)

omit he hC hN in
theorem computable_sampling_degree_parameter (hk : Computable k) : Computable fun x => factorialDegreeBound3 (g x) (k x) (d x) := by
  unfold factorialDegreeBound3 fixedClassDegreeFactorial reductionConstant
  fun_prop

attribute [local irreducible] Computable

omit hg hN in
theorem computable_even_factorial_bound (ht : Computable t) : Computable fun x => evenFactorialBound e C (d x) (t x) := by
  unfold evenFactorialBound
  refine mul (.const 2) (factorial2 (computable_double_sum_range_succ (f := fun x g k =>
    (auxiliaryHeightSum e C g (2 * reductionConstant g) (factorialDegreeBound3 g k (d x)) + 2) * (2 * reductionConstant g) ^ 2) ht ?_))
  have hN : Computable fun x : α × ℕ × ℕ => 2 * reductionConstant x.2.1 := by
    unfold reductionConstant
    fun_prop
  have hD := computable_sampling_degree_parameter (Computable.fst.comp .snd) (hd.comp .fst) (Computable.snd.comp .snd)
  have hT := computable_auxiliary_height_sum he hC (Computable.fst.comp .snd) hN hD
  exact mul (add hT (.const 2)) (pow hN (.const 2))

omit hg hN in
theorem computable_height_increment_bound (ht : Computable t) : Computable fun x => heightIncrementBound e C (d x) (t x) := by
  unfold heightIncrementBound
  refine computable_double_sum_range_succ (f := fun x g k => (fieldDegreeHeightOverhead (factorialDegreeBound3 g k (d x)) + 2 * 64 ^ g + 2) *
    (((16 * (2 * reductionConstant g * k) ^ 2) ^ g) ^ 2 + (4 ^ g * factorialDegreeBound3 g k (d x) + 2) *
      thetaLowerLengthBound e C g (2 * reductionConstant g) (factorialDegreeBound3 g k (d x))) *
    (factorialDegreeBound3 g k (d x) * (2 * reductionConstant g) ^ 2) + factorialDegreeBound3 g k (d x)) ht ?_
  have hN : Computable fun x : α × ℕ × ℕ => 2 * reductionConstant x.2.1 := by
    unfold reductionConstant
    fun_prop
  have hD := computable_sampling_degree_parameter (Computable.fst.comp .snd) (hd.comp .fst) (Computable.snd.comp .snd)
  obtain ⟨M, hM, hMSpec⟩ : ∃ M, Computable M ∧ ∀ x : α × ℕ × ℕ,
      thetaLowerLengthBound e C x.2.1 (2 * reductionConstant x.2.1) (factorialDegreeBound3 x.2.1 x.2.2 (d x.1)) = M x :=
    ⟨_, computable_lower_length_bound (Computable.fst.comp .snd) hN he hC hD, fun _ => rfl⟩
  obtain ⟨S, hS, hSumEq42⟩ : ∃ S, Computable S ∧ ∀ x : α × ℕ × ℕ,
      fieldDegreeHeightOverhead (factorialDegreeBound3 x.2.1 x.2.2 (d x.1)) = S x :=
    ⟨_, computable_field_degree_overhead.comp hD, fun _ => rfl⟩
  obtain ⟨L, hL, eL⟩ : ∃ L, Computable L ∧ ∀ x : α × ℕ × ℕ, factorialDegreeBound3 x.2.1 x.2.2 (d x.1) = L x := ⟨_, hD, fun _ => rfl⟩
  obtain ⟨V, hV, hVSpec⟩ : ∃ V, Computable V ∧ ∀ x : α × ℕ × ℕ, 2 * reductionConstant x.2.1 = V x := ⟨_, hN, fun _ => rfl⟩
  simp only [hMSpec, hSumEq42]
  simp only [eL, hVSpec]
  fun_prop

omit hg hN hd in
theorem computable_scaled_final_bound : Computable₂ (scaledFinalBound e C) := by
  have hT := computable_even_factorial_bound (α := (ℕ × ℕ) × ℕ × ℕ × ℕ) he hC (Computable.snd.comp .fst)
    (t := fun q => 8 * q.1.1 + q.2.1) (by fun_prop)
  have hL := computable_height_increment_bound (α := (ℕ × ℕ) × ℕ × ℕ × ℕ) he hC (Computable.snd.comp .fst)
    (t := fun q => 8 * q.1.1 + q.2.1) (by fun_prop)
  obtain ⟨T, hT, eT⟩ : ∃ T, Computable T ∧ ∀ q : (ℕ × ℕ) × ℕ × ℕ × ℕ, evenFactorialBound e C q.1.2 (8 * q.1.1 + q.2.1) = T q :=
    ⟨_, hT, fun _ => rfl⟩
  obtain ⟨L, hL, eL⟩ : ∃ L, Computable L ∧ ∀ q : (ℕ × ℕ) × ℕ × ℕ × ℕ, heightIncrementBound e C q.1.2 (8 * q.1.1 + q.2.1) = L q :=
    ⟨_, hL, fun _ => rfl⟩
  have step : Computable fun q : (ℕ × ℕ) × ℕ × ℕ × ℕ => heightRecursionStep e C q.1.2 (8 * q.1.1) q.2 := by
    simp only [heightRecursionStep, eT, eL, relationSquareBound, relationDegree2]
    fun_prop
  have it : Computable fun a : ℕ × ℕ => (heightRecursionStep e C a.2 (8 * a.1))^[8 * a.1 + 1] (1, 1, 1) :=
    iterate step (by fun_prop) (.const _)
  unfold Computable₂ scaledFinalBound iteratedHeightBound
  exact mul (mul (.const 128) (add .snd (.const 1))) (snd (snd it))

end PeriodLatticeRealization.ConcreteEstimates.TranscendenceBasisAlgSize
