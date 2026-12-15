/- Reading edition
Combines prime-wise cone distance estimates, disagreement bounds for digit encodings, and
a triangle bound through the origin to establish a weighted approximation of a rational
point at a given radius.
-/

module
public import P.AuxiliaryBounds.C.ConePointAlgebraicIdentities
public import P.AuxiliaryBounds.C.ConeSumMomentsAndDistances
public import P.AuxiliaryBounds.T.TruncationLogarithmicBounds
import P.AuxiliaryBounds.P.PrimeWeightingMostPrimesApi
import P.AuxiliaryBounds.T.ThreePointChartDataAtSix
import P.PrimeCoordinates.C.ClosedSubconeAndFixedProjectionEstimates
import P.PrimeCoordinates.P.ProbabilityDeterminationAndIndependence
import P.Auxiliary.G.GeneratedSubobjectsAndReduction
import P.Auxiliary.B.BoxSumAndMonotoneReparametrization

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem dist_le_normFromZero_add {X : Type} [MetricSpace X] [MetricCone X] (u v : X) : dist u v ≤ norm2 u + norm2 v := by
  have h1 : norm2 u = dist u 0 := rfl
  have h2 : norm2 v = dist v 0 := rfl
  rw [h1, h2, dist_comm v 0]
  exact dist_triangle u 0 v

theorem disagreement_le_add_of_bounds {m : ℕ} [NeZero m] {τ₁ τ₂ : ℝ} {E E' : σ → SampleDomain → ZMod m} {V : σ → SampleDomain → ℤ}
    (hE : Bounds5 τ₁ E V) (hRenamed : Bounds5 τ₂ E' V) (α : σ) : prob (fun o => E α o ≠ E' α o) ≤ τ₁ + τ₂ := by
  have h := TowerApproximation.prob_or_le_add (hE.2 α) (hRenamed.2 α)
  refine le_trans (TowerApproximation.prob_mono fun o ho => ?_) h
  by_contra hc
  push_neg at hc
  exact ho (hc.1.trans hc.2.symm)

theorem Setup2.hasWeightedApprox_of_pointwise (w : Setup2) {ω : PrimeWeights2} {S G : ℝ} (hreg : GrowthScale ω S G) {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {V : σ → SampleDomain → ℤ} (ht : ShiftChainCondition ω S n a V) {y : w.A.M.F} {R B : ℝ}
    (hy : IsRat w.d y R B) {ν : ℝ} (hν : 1 ≤ ν) (hNuLeSSq : ν ≤ S ^ 2)
    (hNormLeNu : ∀ P ∈ ω.S, ∀ E : σ → SampleDomain → ZMod ((P : ℕ) ^ n), (Uniform2 fun o α => E α o) → norm2 (w.coneSum2 P n (a P) E) ≤ ν)
    (E : (P : Nat.Primes) → σ → SampleDomain → ZMod ((P : ℕ) ^ n)) (hE : ∀ P ∈ ω.S, Bounds5 (4 * tau2 S) (E P) V)
    {g : Nat.Primes → ℝ} (hg : ∀ P, 0 ≤ g P) {e : ℝ} (he : e ≤ S + 1) (hSumLe23 : ∑ P ∈ ω.S, ω.w P * g P ≤ e)
    (hApproxForMost : ω.ForMostGoodPrimes (S⁻¹ ^ 9) fun P => dist (w.A.restrictValue P y) (w.coneSum2 P n (a P) (E P)) ≤ g P + S⁻¹ ^ 2) :
    w.HasWeightedApproxAtRadius ω S n a V (20 * ν * Real.sqrt (1 + Real.log (ν * S)) + (e * (1 + 1 / S) + 1 / S)) B (e + 1 / S) := by
  classical
  obtain ⟨hS, -, -, -⟩ := hreg
  have hS0 : 0 < S := by linarith
  obtain ⟨-, hcard, htP⟩ := ht
  have h7 : ∀ P ∈ ω.S, 7 ≤ (P : ℕ) := ω.primeGe
  have hSqrtTermNonneg : 0 ≤ 20 * ν * Real.sqrt (1 + Real.log (ν * S)) := by positivity
  have hSqrtTermLePoly : 20 * ν * Real.sqrt (1 + Real.log (ν * S)) ≤ S ^ 3 - 2 * S ^ 2 := twenty_nu_sqrt_log_le hS hν hNuLeSSq
  have htail : ∀ P ∈ ω.S, ∀ E' : σ → SampleDomain → ZMod ((P : ℕ) ^ n), (Uniform2 fun o α => E' α o) →
      dist (w.coneSum2 P n (a P) E') ((w.coneSum2 P n (a P) E').truncate2 (20 * ν * Real.sqrt (1 + Real.log (ν * S))).toNNReal) ≤
        1 / (3 * S) := fun P hP E' hRenamed =>
    dist_truncate_le2 (fun k => w.cone_sum_even_moment_bound P (h7 P hP) (htP P hP).1 hRenamed k) hS hν hNuLeSSq (hNormLeNu P hP E' hRenamed)
  generalize hAEq5 : 20 * ν * Real.sqrt (1 + Real.log (ν * S)) = A at hSqrtTermNonneg hSqrtTermLePoly htail ⊢
  have ha0 : ((A.toNNReal : ℝ≥0) : ℝ) = A := Real.coe_toNNReal _ hSqrtTermNonneg
  have he0 : 0 ≤ e := le_trans (Finset.sum_nonneg fun P _ => mul_nonneg (ω.nonneg P) (hg P)) hSumLe23
  have hInvSPos : 0 < S⁻¹ := inv_pos.2 hS0
  have hInvSLe : S⁻¹ ≤ 1 / 100 := by
    rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hS
  have hsS : S⁻¹ * S = 1 := inv_mul_cancel₀ hS0.ne'
  have hOneDivS : 1 / S = S⁻¹ := one_div S
  have hOneDivThreeS : 1 / (3 * S) = S⁻¹ / 3 := by rw [one_div, mul_inv]; ring
  have hForallPrimeE2 : ∀ P ∈ ω.S, ∀ E' : σ → SampleDomain → ZMod ((P : ℕ) ^ n), (Uniform2 fun o α => E' α o) →
      (w.coneSum2 P n (a P) E').mean2 = 0 := fun P hP E' hRenamed => w.cone_sum_first_moment_zero P (h7 P hP) (htP P hP).1 hRenamed
  have hForallPrimeE : ∀ P ∈ ω.S, ∀ E' : σ → SampleDomain → ZMod ((P : ℕ) ^ n), (Uniform2 fun o α => E' α o) →
      dist ((w.A.restrictValue P y).truncate2 A.toNNReal) (w.coneSum2 P n (a P) E') ≤
        dist (w.A.restrictValue P y) (w.coneSum2 P n (a P) E') + 1 / (3 * S) := by
    intro P hP E' hRenamed
    have h1 : dist ((w.A.restrictValue P y).truncate2 A.toNNReal) ((w.coneSum2 P n (a P) E').truncate2 A.toNNReal) ≤
        dist (w.A.restrictValue P y) (w.coneSum2 P n (a P) E') := by
      simpa using (Filtration2.lipschitz_truncate A.toNNReal).dist_le_mul (w.A.restrictValue P y) (w.coneSum2 P n (a P) E')
    have h2 := htail P hP E' hRenamed
    rw [dist_comm] at h2
    linarith [dist_triangle ((w.A.restrictValue P y).truncate2 A.toNNReal) ((w.coneSum2 P n (a P) E').truncate2 A.toNNReal)
      (w.coneSum2 P n (a P) E')]
  have hInvSPowNineLe : S⁻¹ ^ 9 ≤ S⁻¹ / 2 := by
    have hInvSPowEightLe : S⁻¹ ^ 8 ≤ 1 / 2 :=
      le_trans (pow_le_of_le_one hInvSPos.le (by linarith) (by norm_num)) (by linarith)
    calc S⁻¹ ^ 9 = S⁻¹ ^ 8 * S⁻¹ := pow_succ _ _
      _ ≤ 1 / 2 * S⁻¹ := by gcongr
      _ = S⁻¹ / 2 := by ring
  have hε : S⁻¹ ^ 9 < 1 := by linarith
  obtain ⟨P0, hP0, hP0Spec, hg0⟩ := PrimeWeights2.ForMostGoodPrimes.exists_good_prime_weight_le ω hApproxForMost hε g hg hSumLe23
  have hGP0Le : g P0 ≤ e * (1 + 1 / S) := by
    refine hg0.trans ?_
    rw [div_le_iff₀ (by linarith), hOneDivS]
    have hEMulInvSPowLe : e * S⁻¹ ^ 9 ≤ e * (S⁻¹ / 2) := mul_le_mul_of_nonneg_left hInvSPowNineLe he0
    have hEInvSMulPowLe : e * S⁻¹ * S⁻¹ ^ 9 ≤ e * S⁻¹ * (1 / 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg he0 hInvSPos.le)
    have : e * (1 + S⁻¹) * (1 - S⁻¹ ^ 9) = e + e * S⁻¹ - e * S⁻¹ ^ 9 - e * S⁻¹ * S⁻¹ ^ 9 := by ring
    rw [this]; linarith
  have hAbsTruncBound : |(y.truncate2 A.toNNReal).mean2| ≤ e * (1 + 1 / S) + 1 / S := by
    have hEP0Nondeg : Uniform2 fun o α => E P0 α o := (hE P0 hP0).1
    have h1 := (AuxiliaryTheory.PrimeCoordinates.dist_truncation_le (ForwardStep.mass_eq_one _) ((w.A.restrictValue P0 y).truncate2 A.toNNReal)
      (hForallPrimeE2 P0 hP0 (E P0) hEP0Nondeg)).2
    have hm : ((w.A.restrictValue P0 y).truncate2 A.toNNReal).mean2 = (y.truncate2 A.toNNReal).mean2 := by
      rw [← ArithmeticModel.reduce_truncate, (degree_reduce P0 _).1]
    rw [hm] at h1
    have h2 := hForallPrimeE P0 hP0 (E P0) hEP0Nondeg
    have hInvSSqAddLe : S⁻¹ ^ 2 + 1 / (3 * S) ≤ 1 / S := by rw [hOneDivThreeS, hOneDivS]; nlinarith
    linarith [hP0Spec]
  have hyr : IsRat w.d (y.truncate2 A.toNNReal).center2 (A + (e * (1 + 1 / S) + 1 / S)) B := by
    refine (IsRat.truncate2 w.additionLawsExistIff hy A.toNNReal).mono ?_ le_rfl
    rw [ha0]; linarith [hAbsTruncBound]
  have hSumLeSCube : A + (e * (1 + 1 / S) + 1 / S) ≤ S ^ 3 := by
    have h1 : e * (1 + 1 / S) ≤ (S + 1) * (1 + 1 / 100) :=
      mul_le_mul he (by rw [hOneDivS]; linarith) (by positivity) (by linarith)
    have h2 : 1 / S ≤ 1 / 100 := by rw [hOneDivS]; exact hInvSLe
    nlinarith
  set Q : Nat.Primes → Prop := fun P => dist (w.A.restrictValue P y) (w.coneSum2 P n (a P) (E P)) ≤ g P + S⁻¹ ^ 2 with hQDef
  set c0 : ℝ := S⁻¹ ^ 2 + S⁻¹ ^ 4 + 1 / (3 * S) with hc0
  have hC0Nonneg : 0 ≤ c0 := by positivity
  have hShiftSumNonneg : 0 ≤ A + (e * (1 + 1 / S) + 1 / S) + ν := by positivity
  refine ⟨(y.truncate2 A.toNNReal).center2, fun P => g P + c0 + (if ¬ Q P then A + (e * (1 + 1 / S) + 1 / S) + ν else 0),
    hyr, ?_, ?_, ?_⟩
  · intro P
    dsimp only
    split_ifs <;> linarith [hg P]
  · dsimp only
    have hw : ∀ P, ω.w P * (g P + c0 + (if ¬ Q P then A + (e * (1 + 1 / S) + 1 / S) + ν else 0)) =
        ω.w P * g P + ω.w P * c0 + (if ¬ Q P then ω.w P * (A + (e * (1 + 1 / S) + 1 / S) + ν) else 0) := by
      intro P; split_ifs <;> ring
    rw [Finset.sum_congr rfl (fun P _ => hw P), Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
      ω.weightSum3, ← Finset.sum_filter, ← Finset.sum_mul]
    have hBadWeightLe : ∑ P ∈ ω.S.filter (fun P => ¬ Q P), ω.w P ≤ S⁻¹ ^ 9 := by
      have h := hApproxForMost
      unfold PrimeWeights2.ForMostGoodPrimes at h
      convert h using 3
    have hBadWeightNonneg : 0 ≤ ∑ P ∈ ω.S.filter (fun P => ¬ Q P), ω.w P := Finset.sum_nonneg fun P _ => ω.nonneg P
    have hb : (∑ P ∈ ω.S.filter (fun P => ¬ Q P), ω.w P) * (A + (e * (1 + 1 / S) + 1 / S) + ν) ≤
        S⁻¹ ^ 9 * (2 * S ^ 3) := by
      have : A + (e * (1 + 1 / S) + 1 / S) + ν ≤ 2 * S ^ 3 := by nlinarith
      exact mul_le_mul hBadWeightLe this hShiftSumNonneg (by positivity)
    have hInvSPowMulEq : S⁻¹ ^ 9 * (2 * S ^ 3) = 2 * S⁻¹ ^ 6 := by
      rw [show S⁻¹ ^ 9 * (2 * S ^ 3) = 2 * S⁻¹ ^ 6 * (S⁻¹ * S) ^ 3 by ring, hsS]; ring
    have hfin : c0 + 2 * S⁻¹ ^ 6 ≤ 1 / S := by
      rw [hc0, hOneDivThreeS, hOneDivS]
      have hInvSSqLe : S⁻¹ ^ 2 ≤ S⁻¹ / 100 := by nlinarith
      have hInvSPowFourLe : S⁻¹ ^ 4 ≤ S⁻¹ / 100 := by
        have : S⁻¹ ^ 4 ≤ S⁻¹ ^ 2 := pow_le_pow_of_le_one hInvSPos.le (by linarith) (by norm_num)
        linarith
      have hInvSPowSixLe : S⁻¹ ^ 6 ≤ S⁻¹ / 100 := by
        have : S⁻¹ ^ 6 ≤ S⁻¹ ^ 2 := pow_le_pow_of_le_one hInvSPos.le (by linarith) (by norm_num)
        linarith
      linarith
    linarith
  · intro P hP E' hRenamed
    dsimp only
    have hReduceTruncCentered : w.A.restrictValue P (y.truncate2 A.toNNReal).center2 = ((w.A.restrictValue P y).truncate2 A.toNNReal).center2 := by
      rw [Lift.reduce_centered, ArithmeticModel.reduce_truncate]
    rw [hReduceTruncCentered]
    have hEPrimeNondeg : Uniform2 fun o α => E' α o := hRenamed.1
    by_cases hq : Q P
    · have h1 := (AuxiliaryTheory.PrimeCoordinates.dist_truncation_le (ForwardStep.mass_eq_one _) ((w.A.restrictValue P y).truncate2 A.toNNReal)
        (hForallPrimeE2 P hP E' hEPrimeNondeg)).1
      have h2 := hForallPrimeE P hP E' hEPrimeNondeg
      have hFiveTauNonneg : 0 ≤ 5 * tau2 S := by unfold tau2; positivity
      have hτ1 : 5 * tau2 S ≤ 1 := by
        unfold tau2
        have : S⁻¹ ^ 20 ≤ S⁻¹ := pow_le_of_le_one hInvSPos.le (by linarith) (by norm_num)
        linarith
      have hd := w.dist_conePoint_le_of_prob_ne P (htP P hP).1 (ϱ := S) (fun α m μ => (htP P hP).2.1 α m μ) (hE P hP).1 hEPrimeNondeg
        hFiveTauNonneg hτ1 (fun α => by have := disagreement_le_add_of_bounds (hE P hP) hRenamed α; linarith)
      have hNLogPNonneg : 0 ≤ (n : ℝ) * Real.log P := mul_nonneg (Nat.cast_nonneg _)
        (Real.log_nonneg (by exact_mod_cast (P.2.one_lt.le)))
      have hk := scaled_entropy_error_le_inv_pow hS hFiveTauNonneg le_rfl hNLogPNonneg (htP P hP).2.2.1
      have hκ : 0 ≤ hKBound6 (5 * tau2 S) (n * Real.log P) := Real.sqrt_nonneg _
      have h3 : dist (w.coneSum2 P n (a P) (E P)) (w.coneSum2 P n (a P) E') ≤ S⁻¹ ^ 4 := by
        calc dist (w.coneSum2 P n (a P) (E P)) (w.coneSum2 P n (a P) E')
            ≤ 4 * S * Fintype.card σ * hKBound6 (5 * tau2 S) (n * Real.log P) := hd
          _ ≤ 4 * S * S * hKBound6 (5 * tau2 S) (n * Real.log P) := by gcongr
          _ ≤ S⁻¹ ^ 4 := hk
      have h4 := dist_triangle (w.A.restrictValue P y) (w.coneSum2 P n (a P) (E P)) (w.coneSum2 P n (a P) E')
      have hq' : dist (w.A.restrictValue P y) (w.coneSum2 P n (a P) (E P)) ≤ g P + S⁻¹ ^ 2 := hq
      simp only [hq, not_true_eq_false, if_false, add_zero]
      rw [hc0]
      linarith
    · have hn1 : norm2 (((w.A.restrictValue P y).truncate2 A.toNNReal).center2) ≤ A + (e * (1 + 1 / S) + 1 / S) := by
        rw [← hReduceTruncCentered, (degree_reduce P _).2]
        exact (hyr.range.norm_le_of_boundedBy (mass_sub_eq_one w.A)).1
      have hn2 := hNormLeNu P hP E' hEPrimeNondeg
      have h5 := dist_le_normFromZero_add (((w.A.restrictValue P y).truncate2 A.toNNReal).center2) (w.coneSum2 P n (a P) E')
      simp only [hq, not_false_eq_true, if_true]
      linarith [hg P]

end ZeroEstimates
