/- Reading edition
States the rational version of the shifted approximant construction, giving rational
elements with explicit numeric height bounds whose reductions at most good primes
approximate u shifted by two path images.
-/

module
public import P.AuxiliaryBounds.F.FiltrationInterleavingAndDiscretization
public import P.AuxiliaryBounds.W.WeightedRationalApproximationConditions
import P.AuxiliaryBounds.R.RationalStepApproximation
import P.AuxiliaryBounds.R.RationalNearPartitions

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

namespace AdmissibleFamily

theorem const_mul_pow_le_pow {S C : ℝ} (hS : 100 ≤ S) {k m : ℕ} (hkm2 : k ≤ m) (hC : C ≤ 100 ^ (m - k)) :
    C * S ^ k ≤ S ^ m := by
  have hS0 : 0 ≤ S := by linarith
  calc C * S ^ k ≤ 100 ^ (m - k) * S ^ k := mul_le_mul_of_nonneg_right hC (pow_nonneg hS0 k)
    _ ≤ S ^ (m - k) * S ^ k := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hS _) (pow_nonneg hS0 k)
    _ = S ^ m := by rw [← pow_add, Nat.sub_add_cancel hkm2]

end AdmissibleFamily

open AdmissibleFamily

theorem Setup2.exists_rat_shift_approx (w : Setup2) {ω : PrimeWeights2} {S G : ℝ} (hreg : GrowthScale ω S G) {k : ℕ} (hk : (k : ℝ) ≤ G)
    {σ : ℝ} (hσ : 1 ≤ σ) (hSigmaLe3 : σ ≤ S) (π π' : Fin k → PartitionPath CoordSlot) (hπ : ∀ v, (π v).IsFinitelyAdapted ∧ (π' v).IsFinitelyAdapted)
    (hn : ∀ v, norm2 (w.A.F (π v)) ≤ σ ∧ norm2 (w.A.F (π' v)) ≤ σ) {u : w.A.M.F} {R B : ℝ} (hu : IsRat w.d u R B)
    (hR : R ≤ S ^ 3) (hB : B ≤ G) :
    ∃ y : Fin k → w.A.M.F,
      (∀ v, IsRat w.d (y v) (R + (40 * σ * (1 + Real.log (σ * G ^ 2)) + 4))
          (B + 4000 * (σ + 1) + 4 * 10 ^ 4 * (R + (40 * σ * (1 + Real.log (σ * G ^ 2)) + 4) + 1) * Real.log G) ∧
        IsInterleaved (40 * σ * (1 + Real.log (σ * G ^ 2)) + 3) (y v) u) ∧
      ω.ForMostGoodPrimes (2 * k * G⁻¹ ^ 2) fun P => ∀ v,
        dist (w.A.restrictValue P (y v)) ((w.A.restrictValue P u ⊞₂ (w.A.res P).F (π v)) ⊞₂ (w.A.res P).F (π' v)) ≤ 4 * G⁻¹ ^ 2 := by
  obtain ⟨hS, hRegFirst, hRegSecond, hΛ⟩ := hreg
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hS0 : (0 : ℝ) < S := by linarith
  have hOneLeG : (1 : ℝ) ≤ G := le_trans (one_le_pow₀ hS1) hRegFirst
  have hGPos : (0 : ℝ) < G := by linarith
  have hGLeSq : G ≤ G ^ 2 := le_self_pow₀ hOneLeG (by norm_num)
  have hLogGNonneg : 0 ≤ Real.log G := Real.log_nonneg hOneLeG
  have hLogSLeS : Real.log S ≤ S := (Real.log_le_sub_one_of_pos hS0).trans (by linarith)
  have hSigmaPos : (0 : ℝ) < σ := by linarith
  have hScaledSSixLeG : 10 ^ 7 * S ^ 6 ≤ G := (const_mul_pow_le_pow (C := 10 ^ 7) hS (k := 6) (m := 50) (by norm_num)
    (by norm_num)).trans hRegFirst
  have hS2 : (1 : ℝ) ≤ S ^ 2 := one_le_pow₀ hS1
  have hSSqLeCube : S ^ 2 ≤ S ^ 3 := pow_le_pow_right₀ hS1 (by norm_num)
  have hSCubeLeFourth : S ^ 3 ≤ S ^ 4 := pow_le_pow_right₀ hS1 (by norm_num)
  have hSFourthLeSixth : S ^ 4 ≤ S ^ 6 := pow_le_pow_right₀ hS1 (by norm_num)
  have hSLeSq : S ≤ S ^ 2 := le_self_pow₀ hS1 (by norm_num)
  set δ : ℝ := G⁻¹ ^ 2 with hDeltaDef
  have hDeltaPos : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := pow_le_one₀ (inv_nonneg.2 hGPos.le) (inv_le_one_of_one_le₀ hOneLeG)
  have hInvGSqLeDelta : 1 / G ^ 2 ≤ δ := by rw [hDeltaDef, inv_pow, one_div]
  have hS6Nonneg : 0 ≤ S ^ 6 := by positivity
  have hHundredLeGSq : 100 ≤ G ^ 2 := by nlinarith [hScaledSSixLeG, hGLeSq]
  have hGSqPowTenLeLambda : (G ^ 2) ^ 10 ≤ ω.Λ := by
    rw [← pow_mul]
    exact (pow_le_pow_right₀ hOneLeG (by norm_num)).trans hΛ
  set L : ℝ := Real.log (σ * G ^ 2) with hL
  have hLogEq : Real.log (σ / δ) = L := by rw [hDeltaDef, inv_pow, div_inv_eq_mul]
  have hOneLeSigmaGSq : 1 ≤ σ * G ^ 2 := one_le_mul_of_one_le_of_one_le hσ (one_le_pow₀ hOneLeG)
  have hLNonneg : 0 ≤ L := Real.log_nonneg hOneLeSigmaGSq
  have hLLe : L ≤ 3 * S := by
    rw [hL, Real.log_mul hSigmaPos.ne' (by positivity), Real.log_pow]
    have : Real.log σ ≤ Real.log S := Real.log_le_log hSigmaPos hSigmaLe3
    push_cast
    linarith
  set r : ℝ := 20 * σ * (1 + L) with hr
  have hr0 : 0 ≤ r := by positivity
  have hrS : r ≤ 80 * S ^ 2 := by
    have hm : σ * (1 + L) ≤ S * (1 + 3 * S) := mul_le_mul hSigmaLe3 (by linarith) (by linarith) hS0.le
    have he : r = 20 * (σ * (1 + L)) := by rw [hr]; ring
    have hExpandSProduct : S * (1 + 3 * S) = S + 3 * S ^ 2 := by ring
    linarith
  have hLogGSqEq : Real.log (G ^ 2) = 2 * Real.log G := by rw [Real.log_pow]; push_cast; ring
  choose p hp using fun v => exists_rat_near_adapted w.additionLawsExistIff (hπ v).1 hσ hDeltaPos hδ1 (hn v).1
  choose p' hp' using fun v => exists_rat_near_adapted w.additionLawsExistIff (hπ v).2 hσ hDeltaPos hδ1 (hn v).2
  simp only [hLogEq] at hp hp'
  have hRLeGSq : R ≤ G ^ 2 := by linarith
  have hrLeGSq : r ≤ G ^ 2 := by linarith
  have hBLeGSq : B ≤ G ^ 2 := hB.trans hGLeSq
  have hGLarge : 2000 * (σ + 1) ≤ G := by linarith
  have hGSqLarge : 2000 * (σ + 1) ≤ G ^ 2 := by linarith
  choose w₁ hw₁ using fun v =>
    exists_rat_sum_approx w.additionLawsExistIff ω hHundredLeGSq hInvGSqLeDelta hδ1 hRLeGSq hrLeGSq hBLeGSq hGSqLarge hGSqPowTenLeLambda hu (hp v).1
  have hR₁ : R + r + δ ≤ G ^ 2 := by linarith
  have hB₁ : B + 2000 * (σ + 1) + 10 ^ 4 * (R + r + 1) * Real.log (G ^ 2) ≤ G ^ 2 := by
    rw [hLogGSqEq]
    have h1 : 10 ^ 4 * (R + r + 1) * (2 * Real.log G) ≤ 10 ^ 4 * (82 * S ^ 6) * (2 * S) := by
      apply mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    have h2 : 10 ^ 4 * (82 * S ^ 6) * (2 * S) ≤ 2 * 10 ^ 6 * S ^ 7 := by
      have : 10 ^ 4 * (82 * S ^ 6) * (2 * S) = 1640000 * S ^ 7 := by ring
      have : 0 ≤ S ^ 7 := by positivity
      linarith
    have h3 : 2 * 10 ^ 6 * S ^ 7 ≤ G := (const_mul_pow_le_pow (C := 2 * 10 ^ 6) hS (k := 7) (m := 50) (by norm_num)
      (by norm_num)).trans hRegFirst
    have hThreeGLeGSq : 3 * G ≤ G ^ 2 := by nlinarith
    linarith
  choose w₂ hw₂ using fun v =>
    exists_rat_sum_approx w.additionLawsExistIff ω hHundredLeGSq hInvGSqLeDelta hδ1 hR₁ hrLeGSq hB₁ hGSqLarge hGSqPowTenLeLambda (hw₁ v).1 (hp' v).1
  refine ⟨w₂, fun v => ⟨(hw₂ v).1.mono ?_ ?_, ((hw₂ v).2.2.1.trans (hw₁ v).2.2.1).mono ?_⟩, ?_⟩
  · linarith
  · rw [hLogGSqEq]
    have e : B + 4000 * (σ + 1) + 4 * 10 ^ 4 * (R + (40 * σ * (1 + L) + 4) + 1) * Real.log G -
        (B + 2000 * (σ + 1) + 10 ^ 4 * (R + r + 1) * (2 * Real.log G) + 2000 * (σ + 1) +
          10 ^ 4 * (R + r + δ + r + 1) * (2 * Real.log G)) = 2 * 10 ^ 4 * (Real.log G * (r + 8 - δ)) := by
      rw [hr]; ring
    have := mul_nonneg hLogGNonneg (show 0 ≤ r + 8 - δ by linarith)
    linarith
  · linarith
  · have hChoice : ∀ v, ω.ForMostGoodPrimes (δ + δ) fun P =>
        (dist (w.A.restrictValue P (w₂ v)) (w.A.restrictValue P (w₁ v) ⊞₂ w.A.restrictValue P (p' v)) ≤ δ ∧
          dist (w₁ v) (p' v) ≤ dist (w.A.restrictValue P (w₁ v)) (w.A.restrictValue P (p' v)) + δ) ∧
        (dist (w.A.restrictValue P (w₁ v)) (w.A.restrictValue P u ⊞₂ w.A.restrictValue P (p v)) ≤ δ ∧
          dist u (p v) ≤ dist (w.A.restrictValue P u) (w.A.restrictValue P (p v)) + δ) :=
      fun v => PrimeWeights2.ForMostGoodPrimes.conj2 ω (hw₂ v).2.2.2 (hw₁ v).2.2.2
    have hMostPrimesAllVertices := PrimeWeights2.forMostGoodPrimes_finset_conj ω Finset.univ (fun _ => δ + δ) _ fun v _ => hChoice v
    refine PrimeWeights2.ForMostGoodPrimes.mono ω hMostPrimesAllVertices ?_ fun P _ hQ v => ?_
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact le_of_eq (by rw [hDeltaDef]; ring)
    · obtain ⟨⟨h₂, -⟩, ⟨h₁, -⟩⟩ := hQ v (Finset.mem_univ v)
      have hpP := (hp v).2.2 P
      have hPSpec := (hp' v).2.2 P
      have hmid : dist (w.A.restrictValue P u ⊞₂ w.A.restrictValue P (p v)) (w.A.restrictValue P u ⊞₂ (w.A.res P).F (π v)) ≤ δ := by
        have := MetricCone.dist_box_eq_of_compatible (w.A.restrictValue P u) (w.A.restrictValue P (p v)) (w.A.restrictValue P u) ((w.A.res P).F (π v))
        rw [dist_self, zero_add] at this
        exact this.trans hpP
      calc dist (w.A.restrictValue P (w₂ v)) ((w.A.restrictValue P u ⊞₂ (w.A.res P).F (π v)) ⊞₂ (w.A.res P).F (π' v))
          ≤ dist (w.A.restrictValue P (w₂ v)) (w.A.restrictValue P (w₁ v) ⊞₂ w.A.restrictValue P (p' v)) +
              dist (w.A.restrictValue P (w₁ v) ⊞₂ w.A.restrictValue P (p' v))
                ((w.A.restrictValue P u ⊞₂ (w.A.res P).F (π v)) ⊞₂ (w.A.res P).F (π' v)) := dist_triangle _ _ _
        _ ≤ δ + (dist (w.A.restrictValue P (w₁ v)) (w.A.restrictValue P u ⊞₂ (w.A.res P).F (π v)) +
              dist (w.A.restrictValue P (p' v)) ((w.A.res P).F (π' v))) := add_le_add h₂ (MetricCone.dist_box_eq_of_compatible _ _ _ _)
        _ ≤ δ + ((δ + δ) + δ) := by
            gcongr
            exact (dist_triangle _ _ _).trans (add_le_add h₁ hmid)
        _ = 4 * G⁻¹ ^ 2 := by rw [hDeltaDef]; ring

end ZeroEstimates
