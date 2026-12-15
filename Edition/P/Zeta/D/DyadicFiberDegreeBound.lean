/- Reading edition
Sums logarithmic size costs over dyadic scales and combines this with recursive estimates
to bound the generic fiber degree by node degrees, squared norms, and a k·R·log(2kR)
error.
-/

module

public import P.Zeta.N.NodePolynomialJetCoordinateMaps
public import P.Zeta.U.UniformRadiusIntegralNodeData
public import P.Zeta.D.DyadicJetDegreeAndTailBounds
public import P.Zeta.U.UnitRadiusJetDegreeEstimate
public import P.Zeta.C.ConnectionPullbackDegreeBound
public import P.Auxiliary.I.IntegralStepDataRebounding
public import P.Auxiliary.S.SupportFiltrationGenericFiberEstimates

@[expose] public section

noncomputable section

namespace ZetaTheory.Probabilistic

open AuxiliaryTheory AuxiliaryTheory.ArithmeticModel AuxiliaryTheory.LocalModels Matrix Polynomial MetricCone

namespace NodeDegreeBounds

theorem sum_size_log_cost_dyadic_le {k ν : ℕ} (hk : 1 ≤ k) :
    ∑ s ∈ Finset.range ν, sizeLogCost (12 * k * 2 ^ s) ≤ 60 * k * (2 : ℝ) ^ ν * Real.log (2 * k * (2 : ℝ) ^ ν) := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hR : (1 : ℝ) ≤ (2 : ℝ) ^ ν := one_le_pow₀ (by norm_num)
  have hL : Real.log 2 ≤ Real.log (2 * k * (2 : ℝ) ^ ν) :=
    Real.log_le_log (by norm_num) (by nlinarith)
  have hLogTwelveLeFourLogTwo : Real.log 12 ≤ 4 * Real.log 2 := by
    rw [← Real.log_rpow (by norm_num)]
    exact Real.log_le_log (by norm_num) (by norm_num)
  have hDyadicTermBound : ∀ s ∈ Finset.range ν, sizeLogCost (12 * k * 2 ^ s) ≤
      12 * k * (2 : ℝ) ^ s * (5 * Real.log (2 * k * (2 : ℝ) ^ ν)) := by
    intro s hs
    have hs' : s < ν := Finset.mem_range.1 hs
    have h2s : (2 : ℝ) ^ s ≤ (2 : ℝ) ^ ν := pow_le_pow_right₀ (by norm_num) hs'.le
    unfold sizeLogCost
    push_cast
    have hle : Real.log (2 * (12 * k * 2 ^ s)) ≤ 5 * Real.log (2 * k * (2 : ℝ) ^ ν) := by
      have e : (2 : ℝ) * (12 * k * 2 ^ s) = 12 * (2 * k * 2 ^ s) := by ring
      rw [e, Real.log_mul (by norm_num) (by positivity)]
      have : Real.log (2 * k * 2 ^ s) ≤ Real.log (2 * k * (2 : ℝ) ^ ν) :=
        Real.log_le_log (by positivity) (by nlinarith)
      linarith
    have h0 : (0 : ℝ) ≤ 12 * k * 2 ^ s := by positivity
    exact mul_le_mul_of_nonneg_left hle h0
  calc ∑ s ∈ Finset.range ν, sizeLogCost (12 * k * 2 ^ s)
      ≤ ∑ s ∈ Finset.range ν, 12 * k * (2 : ℝ) ^ s * (5 * Real.log (2 * k * (2 : ℝ) ^ ν)) :=
        Finset.sum_le_sum hDyadicTermBound
    _ = 60 * k * (∑ s ∈ Finset.range ν, (2 : ℝ) ^ s) * Real.log (2 * k * (2 : ℝ) ^ ν) := by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun s _ => by ring
    _ ≤ 60 * k * (2 : ℝ) ^ ν * Real.log (2 * k * (2 : ℝ) ^ ν) := by
        have hSumTwoPowLe : ∑ s ∈ Finset.range ν, (2 : ℝ) ^ s ≤ (2 : ℝ) ^ ν := by
          have := geom_sum_eq (x := (2 : ℝ)) (by norm_num) ν
          rw [this]; norm_num
        have hLogDyadicNonneg : 0 ≤ Real.log (2 * k * (2 : ℝ) ^ ν) := le_trans (Real.log_nonneg (by norm_num)) hL
        have : (0 : ℝ) ≤ 60 * k := by positivity
        gcongr

theorem size_log_cost_le {k R : ℕ} (hk : 1 ≤ k) (hR : 1 ≤ R) : sizeLogCost (6 * k) ≤ 24 * k * R * Real.log (2 * k * R) := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hL : Real.log 2 ≤ Real.log (2 * k * R) := Real.log_le_log (by norm_num) (by nlinarith)
  have hLogSixLeThreeLogTwo : Real.log 6 ≤ 3 * Real.log 2 := by
    rw [← Real.log_rpow (by norm_num)]
    exact Real.log_le_log (by norm_num) (by norm_num)
  unfold sizeLogCost
  push_cast
  have e : (2 : ℝ) * (6 * k) = 6 * (2 * k) := by ring
  rw [e, Real.log_mul (by norm_num) (by positivity)]
  have h1 : Real.log (2 * k) ≤ Real.log (2 * k * R) := Real.log_le_log (by positivity) (by nlinarith)
  have h2 : 0 ≤ Real.log (2 * k * R) := le_trans (Real.log_nonneg (by norm_num)) hL
  have h3 : Real.log 6 + Real.log (2 * k) ≤ 4 * Real.log (2 * k * R) := by linarith
  have h4 : 6 * (k : ℝ) * (Real.log 6 + Real.log (2 * k)) ≤ 6 * k * (4 * Real.log (2 * k * R)) :=
    mul_le_mul_of_nonneg_left h3 (by positivity)
  have h5 : 24 * (k : ℝ) * Real.log (2 * k * R) ≤ 24 * k * R * Real.log (2 * k * R) := by
    have : (0 : ℝ) ≤ 24 * k * Real.log (2 * k * R) := by positivity
    nlinarith
  linarith

theorem degree_fiber_bound_dyadic : ∃ C : ℝ, ∀ (A : ArithmeticModel) (d : DegreeTheory A) (k : ℕ) (E : IntegralSupportData A k) (node : Fin k → ℤ) (H R ν : ℕ),
    1 ≤ k → Function.Injective node → 1 ≤ H → (∀ v, |node v| ≤ H) → (∀ v, E.mappedLift v = shear6 (node v)) →
    (∀ v, E.R v = R) → R = 2 ^ ν →
      d.D (E.eval2 (1, 0)) ≤ ∑ v, d.D (E.z v) + C * k * Real.log (2 * H) * ∑ v, norm2 (E.z v) ^ 2 +
        C * k * R * Real.log (2 * k * R) := by
  obtain ⟨degreeConst, hDegreeConstNonneg, hD⟩ := adjustedDegree_double_le
  obtain ⟨boundConst, hBoundConstNonneg, hB⟩ := adjustedDegree_one_le
  obtain ⟨finalConst, hF⟩ := degree_fiber_le_neg_pull_deg
  refine ⟨61 * degreeConst + 25 * boundConst + |finalConst|, fun A d k E node H R ν hk hinj hH hn hLiftEq22 hInputBound5 hNu => ?_⟩
  subst hNu
  have hz : ∀ v, IsIntegerStep (E.z v) (2 ^ ν) := fun v => by
    have h := E.int v
    rwa [hInputBound5 v] at h
  have hfin : ∀ v, A.isFiniteBasic (E.z v) := E.fin
  have hLogTwoHNonneg3 : (0 : ℝ) ≤ Real.log (2 * H) :=
    Real.log_nonneg (by have h1 : (1 : ℝ) ≤ H := (by exact_mod_cast hH); linarith)
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hDyadicDegreeBound : ∀ t, pullDegreeDefect node d (2 ^ t) (stackedShiftedSteps E.z (2 ^ t)) ≤ pullDegreeDefect node d 1 (stackedShiftedSteps E.z 1) +
      ∑ s ∈ Finset.range t, (degreeConst * k * ((2 ^ s : ℕ) : ℝ) * Real.log (2 * H) *
        ∑ v, ∑ i ∈ Finset.Ioc (2 ^ s : ℕ) (2 * 2 ^ s),
          (FiniteRankModel.size2 ((E.z v).step (i : ℝ)) + 1 - FiniteRankModel.size2 ((E.z v).step (1 - (i : ℝ)))) +
        degreeConst * sizeLogCost (12 * k * 2 ^ s)) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Finset.sum_range_succ]
      have h := hD A d k node H (2 ^ t) E.z hinj hH hn Nat.one_le_two_pow hfin
      have e : (2 : ℕ) ^ (t + 1) = 2 * 2 ^ t := pow_succ' 2 t
      rw [e]
      linarith [h, ih]
  have hdy : ∑ s ∈ Finset.range ν, ((2 ^ s : ℕ) : ℝ) * ∑ v, ∑ i ∈ Finset.Ioc (2 ^ s : ℕ) (2 * 2 ^ s),
      (FiniteRankModel.size2 ((E.z v).step (i : ℝ)) + 1 - FiniteRankModel.size2 ((E.z v).step (1 - (i : ℝ)))) ≤
      ∑ v, norm2 (E.z v) ^ 2 := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun v _ => ?_
    have h := dyadic_step_dim_sum_le_norm_from_zero_sq (hz v) ν
    have e : ∀ t : ℕ, (2 : ℕ) ^ (t + 1) = 2 * 2 ^ t := fun t => pow_succ' 2 t
    simp only [e] at h
    simp_rw [← Finset.mul_sum]
    push_cast
    exact h
  have hsplit : ∑ s ∈ Finset.range ν, (degreeConst * k * ((2 ^ s : ℕ) : ℝ) * Real.log (2 * H) *
        ∑ v, ∑ i ∈ Finset.Ioc (2 ^ s : ℕ) (2 * 2 ^ s),
          (FiniteRankModel.size2 ((E.z v).step (i : ℝ)) + 1 - FiniteRankModel.size2 ((E.z v).step (1 - (i : ℝ)))) +
        degreeConst * sizeLogCost (12 * k * 2 ^ s)) =
      degreeConst * k * Real.log (2 * H) * ∑ s ∈ Finset.range ν, ((2 ^ s : ℕ) : ℝ) * ∑ v, ∑ i ∈ Finset.Ioc (2 ^ s : ℕ) (2 * 2 ^ s),
          (FiniteRankModel.size2 ((E.z v).step (i : ℝ)) + 1 - FiniteRankModel.size2 ((E.z v).step (1 - (i : ℝ)))) +
        degreeConst * ∑ s ∈ Finset.range ν, sizeLogCost (12 * k * 2 ^ s) := by
    rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun s _ => by ring
  have hDegreeTermNonneg : (0 : ℝ) ≤ degreeConst * k * Real.log (2 * H) := by positivity
  have hA := mul_le_mul_of_nonneg_left hdy hDegreeTermNonneg
  have hM := mul_le_mul_of_nonneg_left (sum_size_log_cost_dyadic_le (ν := ν) hk) hDegreeConstNonneg
  have hbase := hB A d k node H (2 ^ ν) E.z hinj hH hn hfin hz
  have hMulBound11 := mul_le_mul_of_nonneg_left (size_log_cost_le hk (Nat.one_le_two_pow (n := ν))) hBoundConstNonneg
  have hFinalDyadicBound := hF A d k E node (2 ^ ν) hk hinj hLiftEq22 hInputBound5 Nat.one_le_two_pow
  have hDegreeAux := deg_step_stack_eq_neg_sum d E hInputBound5
  have hDyadicDegreeEq : pullDegreeDefect node d (2 ^ ν) (stackedShiftedSteps E.z (2 ^ ν)) =
      d.deg (stackedShiftedSteps E.z (2 ^ ν)) - d.deg (pull node (2 ^ ν) (stackedShiftedSteps E.z (2 ^ ν))) := rfl
  have hst := hDyadicDegreeBound ν
  rw [hsplit] at hst
  have hS : (0 : ℝ) ≤ ∑ v, norm2 (E.z v) ^ 2 := Finset.sum_nonneg fun v _ => sq_nonneg _
  have hE : (0 : ℝ) ≤ k * ((2 ^ ν : ℕ) : ℝ) * Real.log (2 * k * ((2 ^ ν : ℕ) : ℝ)) := by
    have : (1 : ℝ) ≤ ((2 ^ ν : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_two_pow
    have : (0 : ℝ) ≤ Real.log (2 * k * ((2 ^ ν : ℕ) : ℝ)) := Real.log_nonneg (by nlinarith)
    positivity
  have hFinalTermBound : finalConst * k * ((2 ^ ν : ℕ) : ℝ) * Real.log (2 * k * ((2 ^ ν : ℕ) : ℝ)) ≤
      |finalConst| * (k * ((2 ^ ν : ℕ) : ℝ) * Real.log (2 * k * ((2 ^ ν : ℕ) : ℝ))) := by
    rw [show finalConst * k * ((2 ^ ν : ℕ) : ℝ) * Real.log (2 * k * ((2 ^ ν : ℕ) : ℝ)) =
      finalConst * (k * ((2 ^ ν : ℕ) : ℝ) * Real.log (2 * k * ((2 ^ ν : ℕ) : ℝ))) by ring]
    exact mul_le_mul_of_nonneg_right (le_abs_self finalConst) hE
  have hT : (0 : ℝ) ≤ k * Real.log (2 * H) * ∑ v, norm2 (E.z v) ^ 2 := by positivity
  push_cast at hFinalDyadicBound hA hM hbase hMulBound11 hst hFinalTermBound hE ⊢
  nlinarith [hFinalDyadicBound, hA, hM, hbase, hMulBound11, hst, hFinalTermBound, hE, hT, hDegreeAux, hDyadicDegreeEq, abs_nonneg finalConst]

theorem degree_fiber_bound : ∃ C : ℝ, ∀ (A : ArithmeticModel) (d : DegreeTheory A) (k : ℕ) (E : IntegralSupportData A k) (node : Fin k → ℤ) (H R : ℕ),
    1 ≤ k → Function.Injective node → 1 ≤ H → (∀ v, |node v| ≤ H) → (∀ v, E.mappedLift v = shear6 (node v)) →
    (∀ v, E.R v = R) → 1 ≤ R →
      d.D (E.eval2 (1, 0)) ≤ ∑ v, d.D (E.z v) + C * k * Real.log (2 * H) * ∑ v, norm2 (E.z v) ^ 2 +
        C * k * R * Real.log (2 * k * R) := by
  obtain ⟨C, hC⟩ := degree_fiber_bound_dyadic
  refine ⟨4 * |C|, fun A d k E node H R hk hinj hH hn hLiftEq22 hInputBound5 hR => ?_⟩
  have hR1 : R ≤ 2 ^ (Nat.log 2 R + 1) := (Nat.lt_pow_succ_log_self (by norm_num) R).le
  have hNextTwoPowLeTwoR : 2 ^ (Nat.log 2 R + 1) ≤ 2 * R := by
    have := Nat.pow_log_le_self 2 (by omega : R ≠ 0)
    rw [pow_succ']
    omega
  have hint : ∀ v, IsIntegerStep (E.z v) (2 ^ (Nat.log 2 R + 1)) := fun v => by
    have h := E.int v
    rw [hInputBound5 v] at h
    exact h.mono hR1
  let E' : IntegralSupportData A k := ⟨LocalModels.BoundedSubmoduleSystem.withBounds E.toData2 (fun _ => 2 ^ (Nat.log 2 R + 1)) hint, E.mappedLift, E.cast,
    E.one, E.fin, E.H, E.bound⟩
  have h := hC A d k E' node H (2 ^ (Nat.log 2 R + 1)) (Nat.log 2 R + 1) hk hinj hH hn hLiftEq22 (fun _ => rfl) rfl
  have hoff : E.IsAdapted (1, 0) := by
    refine ⟨by simp, fun v => ?_⟩
    simp [LocalModels.Data2.ratio_scalar_descends, E.cast v, hLiftEq22 v, shear6, intMatrixCast]
  have hGenericFiberEq : E.eval2 (1, 0) = E'.eval2 (1, 0) := by
    rw [← E.toData2.supportFiltration_eval_of_adapted hoff, ← LocalModels.BoundedSubmoduleSystem.eval_with_bounds E.toData2 (fun _ => 2 ^ (Nat.log 2 R + 1)) hint (1, 0)]
    exact E'.toData2.supportFiltration_eval_of_adapted hoff
  have h' : d.D (E.eval2 (1, 0)) ≤ ∑ v, d.D (E.z v) + C * k * Real.log (2 * H) * ∑ v, norm2 (E.z v) ^ 2 +
      C * k * ((2 ^ (Nat.log 2 R + 1) : ℕ) : ℝ) * Real.log (2 * k * ((2 ^ (Nat.log 2 R + 1) : ℕ) : ℝ)) := by
    rw [hGenericFiberEq]
    exact h
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hOneLeRReal : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hp1 : (R : ℝ) ≤ ((2 ^ (Nat.log 2 R + 1) : ℕ) : ℝ) := by exact_mod_cast hR1
  have hp2 : ((2 ^ (Nat.log 2 R + 1) : ℕ) : ℝ) ≤ 2 * R := by exact_mod_cast hNextTwoPowLeTwoR
  have hLogTwoHNonneg3 : (0 : ℝ) ≤ Real.log (2 * H) :=
    Real.log_nonneg (by have h1 : (1 : ℝ) ≤ H := (by exact_mod_cast hH); linarith)
  have hS : (0 : ℝ) ≤ ∑ v, norm2 (E.z v) ^ 2 := Finset.sum_nonneg fun v _ => sq_nonneg _
  have hLogTwoLeLogProduct : Real.log 2 ≤ Real.log (2 * k * R) := Real.log_le_log (by norm_num) (by nlinarith)
  have hLogNextPowBound : Real.log (2 * k * ((2 ^ (Nat.log 2 R + 1) : ℕ) : ℝ)) ≤ 2 * Real.log (2 * k * R) := by
    have e1 : Real.log (2 * k * ((2 ^ (Nat.log 2 R + 1) : ℕ) : ℝ)) ≤ Real.log (2 * (2 * k * R)) :=
      Real.log_le_log (by positivity) (by nlinarith)
    rw [Real.log_mul (x := 2) (y := 2 * (k : ℝ) * R) (by norm_num) (by positivity)] at e1
    linarith
  have hLogNextPowNonneg : 0 ≤ Real.log (2 * k * ((2 ^ (Nat.log 2 R + 1) : ℕ) : ℝ)) :=
    Real.log_nonneg (by nlinarith)
  have a1 : C * k * Real.log (2 * H) * ∑ v, norm2 (E.z v) ^ 2 ≤
      4 * |C| * k * Real.log (2 * H) * ∑ v, norm2 (E.z v) ^ 2 := by
    have hX : (0 : ℝ) ≤ k * Real.log (2 * H) * ∑ v, norm2 (E.z v) ^ 2 := by positivity
    have hc : C ≤ 4 * |C| := by linarith [le_abs_self C, abs_nonneg C]
    have := mul_le_mul_of_nonneg_right hc hX
    linarith
  have a2 : C * k * ((2 ^ (Nat.log 2 R + 1) : ℕ) : ℝ) * Real.log (2 * k * ((2 ^ (Nat.log 2 R + 1) : ℕ) : ℝ)) ≤
      4 * |C| * k * R * Real.log (2 * k * R) := by
    have hDyadicProductNonneg : (0 : ℝ) ≤ k * ((2 ^ (Nat.log 2 R + 1) : ℕ) : ℝ) *
        Real.log (2 * k * ((2 ^ (Nat.log 2 R + 1) : ℕ) : ℝ)) := by positivity
    have hY : k * ((2 ^ (Nat.log 2 R + 1) : ℕ) : ℝ) * Real.log (2 * k * ((2 ^ (Nat.log 2 R + 1) : ℕ) : ℝ)) ≤
        k * (2 * R) * (2 * Real.log (2 * k * R)) := by
      apply mul_le_mul (mul_le_mul_of_nonneg_left hp2 (by positivity)) hLogNextPowBound hLogNextPowNonneg (by positivity)
    have hCMulLeAbsCMul := mul_le_mul_of_nonneg_right (le_abs_self C) hDyadicProductNonneg
    have hAbsCMulBound := mul_le_mul_of_nonneg_left hY (abs_nonneg C)
    nlinarith [hCMulLeAbsCMul, hAbsCMulBound]
  linarith [h', a1, a2]

end NodeDegreeBounds

end ZetaTheory.Probabilistic
