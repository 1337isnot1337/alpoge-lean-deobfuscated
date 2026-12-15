/- Reading edition
Constructs lifts of level witness data with bounded integer steps and total degree,
controlling their reduction errors at most good primes.
-/

import P.Arithmetic.L.LevelInductionApproximationFramework

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.PrimeLifting
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

namespace levelWitnessLift

theorem sum_capped_binary_div_eq (k : ℕ) : ∑ v : Fin (k + 2), (exists_rounded_average v : ℝ) = 2 + k / 2 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp [exists_rounded_average, Fin.val_succ]
  ring

end levelWitnessLift

theorem approximate_weighted_points : levelWitnessLift := by
  intro K A d C n j s _ _ _ 𝒮 ε₁ ε₂ D₁ D₂ U hA hs hj hDBound hNondeg3
  have ok := hs.ok
  obtain ⟨C', rfl, hProduct3⟩ := ArithmeticCore.Scales.exists_rat_approx_add_reduction (C₀ := 10) hA le_rfl 1 (ArithmeticCore.Scales.affineLineGrading (by intro _ _; omega))
  have hProduct3 := ArithmeticCore.Scales.eventually_scale_iff.1 hProduct3 s ok
  have hw := ArithmeticCore.Scales.eventually_scale_iff.1 ArithmeticCore.Scales.eventually_unitIntervalModel s ok
  have hAuxBound := ArithmeticCore.Scales.eventually_scale_iff.1 (ArithmeticCore.Scales.eventually_mul_log_pow_le_lambda 8 1 (ArithmeticCore.Scales.le_T_of_le_million (by norm_num))
    (ArithmeticCore.Scales.affineLineGrading (by intro _ _; omega))) s ok
  obtain ⟨ht, hLe3, hLamJ⟩ := ArithmeticCore.Scales.eventually_scale_iff.1 ArithmeticCore.Scales.eventually_scale_pos s ok
  rw [pow_one] at hAuxBound
  have hlo : 0 ≤ lo (ArithmeticCore.Scales.etaOfScale s) s.lam := by linarith [hw.lower_scale_ge_fifteen_sixteenths]
  have e : (lowerScaleNN (ArithmeticCore.Scales.etaOfScale s) s.lam : ℝ) = lo (ArithmeticCore.Scales.etaOfScale s) s.lam := Real.coe_toNNReal _ hlo
  have hIndexJ : 1 ≤ s.J := by linarith
  obtain ⟨w, hw₀, -, hReductionBound⟩ := hProduct3 U.y₁ U.y₂ _ _ _ _ U.hRatOne U.hRatTwo (by linarith) (by linarith)
    (by nlinarith) (by nlinarith)
  set c := lowerScaleNN (ArithmeticCore.Scales.etaOfScale s) s.lam
  have hz := hw₀.smul hA c
  set R := ⌈(c : ℝ) * (ArithmeticCore.Scales.encoding_of_combined_input s + 1 + (ArithmeticCore.Scales.encoding_of_combined_input s + 1) + 1) + 2⌉₊
  have round : ∀ v : Fin (exists_balanced_address_split (ArithmeticCore.Scales.encoding_of_combined_input s) + 2), ∃ u, A.isFiniteBasic u ∧ IsDiscreteBounded u 1 R ∧
      d.D u ≤ exists_rounded_average v * (c * (D₁ + D₂ + s.lam ^ (3 * 1 + 2))) ∧ dist u (exists_rounded_average v • c • w) ≤ 2 ∧ |u.mean2| ≤ 2 := by
    intro v
    have hWitness : (exists_rounded_average v : ℝ) ≤ 1 := by unfold exists_rounded_average; split_ifs <;> norm_num
    obtain ⟨u, fin, clippedFloor, hD, controlled_approx_of_same_point, mean⟩ := (hz.smul hA (exists_rounded_average v)).discretize hA one_pos
      (R' := R) (by
        refine le_trans ?_ (Nat.le_ceil _)
        have : 0 ≤ (c : ℝ) * (ArithmeticCore.Scales.encoding_of_combined_input s + 1 + (ArithmeticCore.Scales.encoding_of_combined_input s + 1) + 1) := by positivity
        nlinarith [(exists_rounded_average v).2])
    exact ⟨u, fin, clippedFloor, hD, by simpa using controlled_approx_of_same_point, by simpa using mean⟩
  choose u fin clippedFloor hD controlled_approx_of_same_point mean using round
  have hIntegralZero : ∀ v, (exists_rounded_average v • U.g v • c • w).mean2 = 0 := fun v => by
    rw [Filtration2.degree_smul, (smul_preserves_law_moment _ _).2, hz.mean, mul_zero]
  have hApproxDist : ∀ v, dist (U.g v • u v) (exists_rounded_average v • U.g v • c • w) ≤ 2 := fun v => by
    rw [← smul_comm (U.g v) (exists_rounded_average v), _root_.dist_smul]
    exact controlled_approx_of_same_point v
  refine ⟨fun v => U.g v • c • w, fun v => U.g v • u v, R, norm2 (c • w), ?_, fun v => ⟨(fin v).modularAction _,
    grid_bounded_one_iff_integer_step.1 ((action_preserves_bounds_and_grid (U.g v)).2 (clippedFloor v)), by rw [(smul_preserves_law_moment _ _).2]; exact mean v, by rw [norm2, norm2, ← _root_.dist_smul (U.g v) (c • w) 0, action_zero], hApproxDist v,
    (dist_truncation_le (mass_sub_eq_one A) _ (hIntegralZero v)).1.trans (hApproxDist v)⟩, ?_, ?_⟩
  · have hc : (c : ℝ) ≤ s.lam := e ▸ hw.lo_le
    refine (Nat.ceil_lt_add_one (by positivity)).le.trans ?_
    nlinarith
  · calc ∑ v, d.D (U.g v • u v) = ∑ v, d.D (u v) := Finset.sum_congr rfl fun v _ => d.D_modularAction _ (fin v)
      _ ≤ ∑ v, (exists_rounded_average v : ℝ) * (c * (D₁ + D₂ + s.lam ^ (3 * 1 + 2))) := Finset.sum_le_sum fun v _ => hD v
      _ = _ := by
        rw [← Finset.sum_mul, levelWitnessLift.sum_capped_binary_div_eq, e, total_layout_size_le]
        push_cast
        ring
  · have hti : lo (ArithmeticCore.Scales.etaOfScale s) s.lam * s.invLambdaPow 1 ≤ 1 := by
      rw [Sc.invLambdaPow, pow_one, ← div_eq_mul_inv, div_le_one (by linarith)]
      exact hw.lo_le
    refine ((U.hTransport2.conj2 U.lift₂).conj2 hReductionBound).mono le_rfl fun p ⟨⟨h₁, h₂⟩, h₃⟩ v => ?_
    rw [reduce_smul_action]
    refine LevelStepLifting.shiftedStep_approx_rename (𝒮 p) hj ⟨zero_le_one, le_rfl⟩ U.hLocX U.hLocPair (fun E E' hE hEPrime => ?_) _ (U.hat p v).1
      (U.hat p v).2
    rw [LevelStepLifting.component2, ImportedHeightTransferSite.pushforward_smul, ImportedHeightTransferSite.pushforward_add, ArithmeticModel.reduce_smul, MetricCone.dist_smul_smul, e]
    have h₄ := (dist_triangle _ _ _).trans (add_le_add h₃ (dist_box_eq_of_compatible _ _ ((𝒮 p).shiftIncrement ((𝒮 p).T.interpolated j 1 E))
      ((𝒮 p).shiftIncrement ((𝒮 p).T.G j E'))))
    nlinarith [mul_le_mul_of_nonneg_left h₄ hlo, h₁ E hE, h₂ E' hEPrime]

end ArithmeticCore.E.PrimeLifting
