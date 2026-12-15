/- Reading edition
Proves an explicit nonnegativity and comparison inequality for an auxiliary sampling
budget, used to bound N·θ by a square-root entropy term plus
10⁶N²(T+1)/ε·log(100N(T+1)/ε²).
-/

module
public import P.AuxiliaryBounds.R.RationalApproximationOfBoxSums
public import P.AuxiliaryBounds.R.RationalPathApproximationBounds
public import P.AuxiliaryBounds.I.IndependentPartitionMixtures
public import P.Auxiliary.C.CenteredFiltrationDistanceSplitting

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open scoped NNReal BigOperators
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

theorem aux_budget_nonneg_and_le {N T ε : ℝ} (hN : 1 ≤ N) (hT : 0 ≤ T) (hε : 0 < ε) (hkAux4 : ε ≤ 1) :
    0 ≤ N * (2000 * (√T + 1 + 1)) + N * 2000 * (N * (10 * (√T + 1) ^ 2 / ε + 2)) *
        Real.log (2 * (N * (10 * (√T + 1) ^ 2 / ε + 2)) / ε) ∧
      2 * (N * (2000 * (√T + 1 + 1)) + N * 2000 * (N * (10 * (√T + 1) ^ 2 / ε + 2)) *
        Real.log (2 * (N * (10 * (√T + 1) ^ 2 / ε + 2)) / ε)) ≤
      10 ^ 6 * N ^ 2 * (T + 1) / ε * Real.log (100 * N * (T + 1) / ε ^ 2) := by
  have hSqrtNonneg12 : 0 ≤ √T := Real.sqrt_nonneg T
  have hSqrtSq3 : √T ^ 2 = T := Real.sq_sqrt hT
  set Λ : ℝ := Real.log (100 * N * (T + 1) / ε ^ 2) with hΛ
  set R : ℝ := 10 * (√T + 1) ^ 2 / ε with hR
  have hOneLeTPlusOne : 1 ≤ T + 1 := by linarith
  have hEpsSqPos : 0 < ε ^ 2 := by positivity
  have hε2 : ε ^ 2 ≤ 1 := by nlinarith
  have hOneLeNTPlusOne : 1 ≤ N * (T + 1) := one_le_mul_of_one_le_of_one_le hN hOneLeTPlusOne
  have hHundredLeRatio : 100 ≤ 100 * N * (T + 1) / ε ^ 2 := by
    rw [le_div_iff₀ hEpsSqPos]
    nlinarith
  have hOneLeLambda : 1 ≤ Λ := by
    have h := Real.exp_one_lt_d9
    have : Real.exp 1 ≤ 100 * N * (T + 1) / ε ^ 2 := by linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Λ := Real.log_le_log (Real.exp_pos 1) this
  have hSqrtTPlusOneSqLe : (√T + 1) ^ 2 ≤ 2 * (T + 1) := by nlinarith [sq_nonneg (√T - 1)]
  have hR1 : 1 ≤ R := by
    rw [hR, le_div_iff₀ hε]
    nlinarith
  have hRLe : R ≤ 20 * (T + 1) / ε := by
    rw [hR]
    apply div_le_div_of_nonneg_right _ hε.le
    linarith
  have hTwoLeRatio : (2 : ℝ) ≤ 2 * (T + 1) / ε := by
    rw [le_div_iff₀ hε]
    nlinarith
  have hNPos : (0 : ℝ) < N := by linarith
  have hRPlusTwoLe : R + 2 ≤ 22 * (T + 1) / ε := by
    have : 22 * (T + 1) / ε = 20 * (T + 1) / ε + 2 * (T + 1) / ε := by ring
    linarith
  have hNRPlusTwoLe : N * (R + 2) ≤ 22 * N * (T + 1) / ε := by
    calc N * (R + 2) ≤ N * (22 * (T + 1) / ε) := mul_le_mul_of_nonneg_left hRPlusTwoLe hNPos.le
      _ = 22 * N * (T + 1) / ε := by ring
  have hNRPlusTwoPos : 0 < N * (R + 2) := mul_pos hNPos (by linarith)
  have hS1 : (1 : ℝ) ≤ 2 * (N * (R + 2)) / ε := by
    rw [le_div_iff₀ hε]
    nlinarith
  have hLogNonneg : 0 ≤ Real.log (2 * (N * (R + 2)) / ε) := Real.log_nonneg hS1
  have hLogLeLambda : Real.log (2 * (N * (R + 2)) / ε) ≤ Λ := by
    apply Real.log_le_log (by linarith)
    calc 2 * (N * (R + 2)) / ε ≤ 2 * (22 * N * (T + 1) / ε) / ε := by
          apply div_le_div_of_nonneg_right _ hε.le
          linarith
      _ = 44 * N * (T + 1) / ε ^ 2 := by
          field_simp
          ring
      _ ≤ 100 * N * (T + 1) / ε ^ 2 := by
          apply div_le_div_of_nonneg_right _ hEpsSqPos.le
          nlinarith
  have hMainTermNonneg : 0 ≤ N ^ 2 * (T + 1) / ε * Λ := mul_nonneg (by positivity) (by linarith)
  have hLogTermLe : N * 2000 * (N * (R + 2)) * Real.log (2 * (N * (R + 2)) / ε) ≤
      44000 * (N ^ 2 * (T + 1) / ε * Λ) := by
    calc N * 2000 * (N * (R + 2)) * Real.log (2 * (N * (R + 2)) / ε) ≤
          N * 2000 * (22 * N * (T + 1) / ε) * Λ := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hNRPlusTwoLe (by positivity)) hLogLeLambda hLogNonneg (by positivity)
      _ = 44000 * (N ^ 2 * (T + 1) / ε * Λ) := by ring
  have hK0 : 0 ≤ N * 2000 * (N * (R + 2)) * Real.log (2 * (N * (R + 2)) / ε) :=
    mul_nonneg (mul_nonneg (by positivity) hNRPlusTwoPos.le) hLogNonneg
  have hSqrtTLeTPlusOne : √T ≤ T + 1 := by nlinarith [sq_nonneg (√T - 1)]
  have hNTPlusOneLe : N * (T + 1) ≤ N ^ 2 * (T + 1) / ε * Λ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hε]
    have h4 : N * (T + 1) * ε ≤ N * (T + 1) := by nlinarith
    have hOneLeNLambda : 1 ≤ N * Λ := one_le_mul_of_one_le_of_one_le hN hOneLeLambda
    have h5 : N * (T + 1) ≤ N ^ 2 * (T + 1) * Λ := by
      calc N * (T + 1) = N * (T + 1) * 1 := by ring
        _ ≤ N * (T + 1) * (N * Λ) := mul_le_mul_of_nonneg_left hOneLeNLambda (mul_nonneg (by linarith) (by linarith))
        _ = N ^ 2 * (T + 1) * Λ := by ring
    linarith
  have h3 : N * √T ≤ N * (T + 1) := mul_le_mul_of_nonneg_left hSqrtTLeTPlusOne hNPos.le
  have hSqrtTermLe : N * (2000 * (√T + 1 + 1)) ≤ 6000 * (N ^ 2 * (T + 1) / ε * Λ) := by nlinarith
  have hSqrtTermNonneg : 0 ≤ N * (2000 * (√T + 1 + 1)) := by positivity
  constructor
  · linarith
  · have : 10 ^ 6 * N ^ 2 * (T + 1) / ε * Λ = 10 ^ 6 * (N ^ 2 * (T + 1) / ε * Λ) := by ring
    rw [this]
    linarith

theorem card_mul_partition_pairing_le (w : Setup2) {ℓ : Nat.Primes} (n : w.A.X ℓ) (hn : (w.A.pl ℓ).volume3 n = 0) {N : ℕ} {Γ : Type}
    [Fintype Γ] (Y : Fin N → SampleDomain → Γ) (hY : Uniform2 fun ω j => Y j ω) {θ T ε : ℝ} (hT : 0 ≤ T)
    (hcard : Real.log (Fintype.card Γ) ≤ T) (hε : 0 < ε) (hkAux4 : ε ≤ 1)
    (hθ : ∀ j, θ ≤ (w.A.pl ℓ).b (partitionValue w.A.toEquivariantModel (Y j)) n) :
    N * θ ≤ (√(N * T) + 10 * N * ε) * dist n ImportedChain.o +
      10 ^ 6 * (N : ℝ) ^ 2 * (T + 1) / ε * Real.log (100 * N * (T + 1) / ε ^ 2) := by
  classical
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  obtain ⟨hUNondeg, hIndependence⟩ := nondegenerate_family_iff.mp hY
  have hLocY : ∀ j, Loc (Y j) := fun j => (hUNondeg j).1
  have hHYEqLogCard : ∀ j, H (Y j) = Real.log (Fintype.card Γ) := fun j => (hUNondeg j).H
  have hEntropyEq : H (fun ω j => Y j ω) = N * Real.log (Fintype.card Γ) := by
    rw [hY.H, Fintype.card_fun, Fintype.card_fin]
    push_cast
    rw [Real.log_pow]
  have hSqrtNonneg12 : 0 ≤ √T := Real.sqrt_nonneg T
  have hSqrtSq3 : √T ^ 2 = T := Real.sq_sqrt hT
  set T₀ : ℝ := √T + 1 with hT₀
  set R : ℝ := 10 * T₀ ^ 2 / ε with hRDef
  set B₀ : ℝ := 2000 * (T₀ + 1) with hB₀
  have hOneLeT0 : 1 ≤ T₀ := by linarith
  have hR1 : 1 ≤ R := by
    rw [hRDef, le_div_iff₀ hε]
    nlinarith
  have hA : ∀ j ∈ (Finset.univ : Finset (Fin N)), w.PathApproximation (partitionValue w.A.toEquivariantModel (Y j)) R B₀ ε := by
    intro j _
    refine pathApprox_partitionElement w (hLocY j) hOneLeT0 hε hkAux4 ?_
    rw [hHYEqLogCard j]
    nlinarith
  have hp0 : ∀ j ∈ (Finset.univ : Finset (Fin N)), (partitionValue w.A.toEquivariantModel (Y j)).mean2 = 0 :=
    fun j _ => (w.A.toEquivariantModel.degree_norm_embed (partitionPath_isAdapted (hLocY j))).1
  obtain ⟨v, hvAux, hvSpec, hvCond⟩ := exists_rat_approx_finset_box_sum w (Finset.univ : Finset (Fin N)) (N := N) (by simp)
    (fun j => partitionValue w.A.toEquivariantModel (Y j)) hp0 (fun _ => B₀) (fun _ => ε) hA hε hkAux4 hR1 rfl rfl
  let ν : ArithmeticModel.LocalPointData w.A :=
    { supp := {ℓ}
      n := Function.update (fun pointPairs => (w.A.pl pointPairs).nu2 0) ℓ n
      volume3 := by
        intro pointPairs
        by_cases h : pointPairs = ℓ
        · subst h
          simpa using hn
        · rw [Function.update_of_ne h]
          exact ((w.A.pl pointPairs).center_properties 0 0).2.1 }
  have hbs : ∀ y, weightedSum8 ν y = Real.log ℓ * (w.A.pl ℓ).b y n := by
    intro y
    simp [weightedSum8, ν]
  have hNuEqLogDist : supportWeight ν = Real.log ℓ * dist n ImportedChain.o := by
    simp [supportWeight, ν]
  have hDSubLogB : w.d.adjustedD ν v = w.d.D v - Real.log ℓ * (w.A.pl ℓ).b v n := by
    simp [DegreeTheory.adjustedD, ν]
  have h1 := hvCond ν
  rw [hDSubLogB, hNuEqLogDist] at h1
  simp only [hbs] at h1
  have hD := w.d.D_nonneg hvAux.fin
  have hBoxSumYEq : coneSum (Finset.univ : Finset (Fin N)) (fun j => partitionValue w.A.toEquivariantModel (Y j)) =
      partitionValue w.A.toEquivariantModel (fun ω j => Y j ω) := by
    rw [← mix_rows_one_eq_partition_element w.A.toEquivariantModel hIndependence hLocY]
    unfold mixRows
    simp
  have hnb : norm2 (coneSum (Finset.univ : Finset (Fin N)) (fun j => partitionValue w.A.toEquivariantModel (Y j))) ≤ √(N * T) := by
    rw [hBoxSumYEq]
    have h2 := normFromZero_partitionElement_sq (W := w.A.toEquivariantModel) hY.1
    rw [hEntropyEq] at h2
    rw [← Real.sqrt_sq (normOf_nonneg _), h2]
    apply Real.sqrt_le_sqrt
    exact mul_le_mul_of_nonneg_left hcard (by positivity)
  have hEpsSumEq : (∑ i ∈ (Finset.univ : Finset (Fin N)), (fun _ => ε) i) + 4 * N * ε = 5 * N * ε := by
    simp
    ring
  rw [hEpsSumEq] at h1 hvSpec
  have hdn : 0 ≤ dist n ImportedChain.o := dist_nonneg
  have hbv : (w.A.pl ℓ).b v n ≤ (√(N * T) + 5 * N * ε) * dist n ImportedChain.o := by
    have hv1 : norm2 v ≤ dist v (coneSum (Finset.univ : Finset (Fin N)) (fun j => partitionValue w.A.toEquivariantModel (Y j))) +
        norm2 (coneSum (Finset.univ : Finset (Fin N)) (fun j => partitionValue w.A.toEquivariantModel (Y j))) := by
      simp only [MetricCone.norm2]
      exact dist_triangle _ _ _
    calc (w.A.pl ℓ).b v n ≤ |(w.A.pl ℓ).b v n| := le_abs_self _
      _ ≤ norm2 v.center2 * dist n ImportedChain.o := (w.A.pl ℓ).abs_busemann_le v n
      _ ≤ norm2 v * dist n ImportedChain.o := mul_le_mul_of_nonneg_right (Filtration2.norm_truncation_le (mass_sub_eq_one w.A) v) hdn
      _ ≤ (√(N * T) + 5 * N * ε) * dist n ImportedChain.o := by
        apply mul_le_mul_of_nonneg_right _ hdn
        linarith
  have hθs : N * θ ≤ ∑ j : Fin N, (w.A.pl ℓ).b (partitionValue w.A.toEquivariantModel (Y j)) n := by
    have := Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin N))) => hθ j)
    simpa using this
  have hTwoLeEll : (2 : ℝ) ≤ (ℓ : ℕ) := by exact_mod_cast ℓ.2.two_le
  have hL2 : Real.log 2 ≤ Real.log ℓ := Real.log_le_log (by norm_num) hTwoLeEll
  have hHalfLtLogTwo : (1 / 2 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hLogEllPos : 0 < Real.log ℓ := by linarith
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at h1
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
  set K : ℝ := N * 2000 * (N * (R + 2)) * Real.log (2 * (N * (R + 2)) / ε) with hK
  set sumB : ℝ := ∑ j : Fin N, (w.A.pl ℓ).b (partitionValue w.A.toEquivariantModel (Y j)) n with hSLeB
  have hNB : (N : ℝ) * B₀ = 2000 * (N * (T₀ + 1)) := by
    rw [hB₀]
    ring
  have hS' : ∑ j : Fin N, Real.log ℓ * (w.A.pl ℓ).b (partitionValue w.A.toEquivariantModel (Y j)) n = Real.log ℓ * sumB := by
    rw [hSLeB, Finset.mul_sum]
  have hLogMulBv := mul_le_mul_of_nonneg_left hbv hLogEllPos.le
  have hLogMulTheta := mul_le_mul_of_nonneg_left hθs hLogEllPos.le
  have key : Real.log ℓ * (N * θ) ≤ (N * B₀ + K) +
      Real.log ℓ * ((√(N * T) + 10 * N * ε) * dist n ImportedChain.o) := by
    calc Real.log ℓ * (N * θ) ≤ Real.log ℓ * sumB := hLogMulTheta
      _ ≤ N * B₀ + K + 5 * N * ε * (Real.log ℓ * dist n ImportedChain.o) + Real.log ℓ * (w.A.pl ℓ).b v n := by
        linarith
      _ ≤ N * B₀ + K + 5 * N * ε * (Real.log ℓ * dist n ImportedChain.o) +
          Real.log ℓ * ((√(N * T) + 5 * N * ε) * dist n ImportedChain.o) := by
        linarith
      _ = (N * B₀ + K) + Real.log ℓ * ((√(N * T) + 10 * N * ε) * dist n ImportedChain.o) := by
        ring
  have hX : N * θ - (√(N * T) + 10 * N * ε) * dist n ImportedChain.o ≤ (N * B₀ + K) / Real.log ℓ := by
    rw [le_div_iff₀ hLogEllPos]
    nlinarith
  have hc := aux_budget_nonneg_and_le hN1 hT hε hkAux4
  have h0 : 0 ≤ N * B₀ + K := by
    rw [hK, hB₀, hRDef, hT₀]
    exact hc.1
  have hPi : 2 * (N * B₀ + K) ≤ 10 ^ 6 * (N : ℝ) ^ 2 * (T + 1) / ε * Real.log (100 * N * (T + 1) / ε ^ 2) := by
    rw [hK, hB₀, hRDef, hT₀]
    exact hc.2
  have hDivLogEllLe : (N * B₀ + K) / Real.log ℓ ≤ 2 * (N * B₀ + K) := by
    rw [div_le_iff₀ hLogEllPos]
    calc N * B₀ + K = (N * B₀ + K) * 1 := by ring
      _ ≤ (N * B₀ + K) * (2 * Real.log ℓ) := mul_le_mul_of_nonneg_left (by linarith) h0
      _ = 2 * (N * B₀ + K) * Real.log ℓ := by ring
  linarith

end ZeroEstimates
