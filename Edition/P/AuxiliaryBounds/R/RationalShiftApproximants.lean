/- Reading edition
For regular parameters, constructs a family of rational elements whose height and size
bounds are controlled and whose reductions at most good primes approximate shifts of u by
two path images.
-/

module
public import P.AuxiliaryBounds.D.DiscreteInterleavedApproximation
public import P.AuxiliaryBounds.N.NumberFieldWeightedApproximationConditions
import P.AuxiliaryBounds.F.FieldRationalStepApproximation
import P.AuxiliaryBounds.F.FieldRationalNearPartitions

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace RationalShiftApprox

theorem mul_pow_le_pow_of_le_pow_sub2 {S C : ℝ} (hS : 100 ≤ S) {k m : ℕ} (hkm2 : k ≤ m) (hC : C ≤ 100 ^ (m - k)) :
    C * S ^ k ≤ S ^ m := by
  have hS0 : 0 ≤ S := by linarith
  calc C * S ^ k ≤ 100 ^ (m - k) * S ^ k := mul_le_mul_of_nonneg_right hC (pow_nonneg hS0 k)
    _ ≤ S ^ (m - k) * S ^ k := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hS _) (pow_nonneg hS0 k)
    _ = S ^ m := by rw [← pow_add, Nat.sub_add_cancel hkm2]

end RationalShiftApprox

open RationalShiftApprox

theorem Setup2.exists_rat_shift_approx (w : Setup2 L) {ω : PrimeWeights2} {S G : ℝ} (hreg : w.GrowthScale ω S G) {k : ℕ}
    (hk : (k : ℝ) ≤ G) {σ : ℝ} (hσ : 1 ≤ σ) (hSigmaLe3 : σ ≤ S) (π π' : Fin k → PartitionPath CoordSlot)
    (hπ : ∀ v, (π v).IsFinitelyAdapted ∧ (π' v).IsFinitelyAdapted) (hn : ∀ v, norm2 (w.W.F (π v)) ≤ σ ∧ norm2 (w.W.F (π' v)) ≤ σ)
    {u : w.W.M.F} {R B : ℝ} (hu : w.IsRat u R B) (hR : R ≤ S ^ 3) (hB : B ≤ G) :
    ∃ y : Fin k → w.W.M.F,
      (∀ v, w.IsRat (y v) (R + (40 * σ * (1 + Real.log (σ * G ^ 2)) + 4))
          (B + 2 * w.supportedSet * (σ + 1) + 40 * w.supportedSet * (R + (40 * σ * (1 + Real.log (σ * G ^ 2)) + 4) + 1) *
            Real.log G) ∧
        IsInterleaved (40 * σ * (1 + Real.log (σ * G ^ 2)) + 3) (y v) u) ∧
      ω.ForMostGoodPrimes (2 * k * G⁻¹ ^ 2) fun P => ∀ v,
        dist (w.reduce2 P (y v)) ((w.reduce2 P u ⊞₂ (w.A.res P).F (π v)) ⊞₂ (w.A.res P).F (π' v)) ≤ 4 * G⁻¹ ^ 2 := by
  obtain ⟨⟨hS, hSLeG, hLogLe, hΛ⟩, hω, hTen⟩ := hreg
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hS0 : (0 : ℝ) < S := by linarith
  have hCLeS : w.supportedSet ≤ S := by
    rcases le_or_gt w.supportedSet 1 with h | h
    · linarith
    · exact (le_self_pow₀ h.le (by norm_num : (10 : ℕ) ≠ 0)).trans hTen
  have hc0 : 0 ≤ w.supportedSet := by linarith [w.reduction8.hundred]
  have hOneLeG : (1 : ℝ) ≤ G := le_trans (one_le_pow₀ hS1) hSLeG
  have hGPos : (0 : ℝ) < G := by linarith
  have hGLeSq : G ≤ G ^ 2 := le_self_pow₀ hOneLeG (by norm_num)
  have hLogGNonneg : 0 ≤ Real.log G := Real.log_nonneg hOneLeG
  have hLogSLeS : Real.log S ≤ S := (Real.log_le_sub_one_of_pos hS0).trans (by linarith)
  have hSigmaPos : (0 : ℝ) < σ := by linarith
  have hScaledSSixLeG : 10 ^ 7 * S ^ 6 ≤ G := (mul_pow_le_pow_of_le_pow_sub2 (C := 10 ^ 7) hS (k := 6) (m := 50) (by norm_num)
    (by norm_num)).trans hSLeG
  have hS2 : (1 : ℝ) ≤ S ^ 2 := one_le_pow₀ hS1
  have hSSqLeCube : S ^ 2 ≤ S ^ 3 := pow_le_pow_right₀ hS1 (by norm_num)
  have hSCubeLeFourth : S ^ 3 ≤ S ^ 4 := pow_le_pow_right₀ hS1 (by norm_num)
  have hSFourthLeSixth : S ^ 4 ≤ S ^ 6 := pow_le_pow_right₀ hS1 (by norm_num)
  have hSLeSq : S ≤ S ^ 2 := le_self_pow₀ hS1 (by norm_num)
  set δ : ℝ := G⁻¹ ^ 2 with hDeltaDef
  have hDeltaPos : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := pow_le_one₀ (inv_nonneg.2 hGPos.le) (inv_le_one_of_one_le₀ hOneLeG)
  have hInvGSqLeDelta : 1 / G ^ 2 ≤ δ := by rw [hDeltaDef, inv_pow, one_div]
  have hHundredLeGSq : 100 ≤ G ^ 2 := by nlinarith [hScaledSSixLeG, hGLeSq]
  have hGSqPowTenLeLambda : (G ^ 2) ^ 10 ≤ ω.Λ := by
    rw [← pow_mul]
    exact (pow_le_pow_right₀ hOneLeG (by norm_num)).trans hΛ
  set logSigmaGSq : ℝ := Real.log (σ * G ^ 2) with hLAux2
  have hLogSigmaDivDeltaEq : Real.log (σ / δ) = logSigmaGSq := by rw [hDeltaDef, inv_pow, div_inv_eq_mul]
  have hOneLeSigmaGSq : 1 ≤ σ * G ^ 2 := one_le_mul_of_one_le_of_one_le hσ (one_le_pow₀ hOneLeG)
  have hLogSigmaGSqNonneg : 0 ≤ logSigmaGSq := Real.log_nonneg hOneLeSigmaGSq
  have hLogSigmaGSqLeThreeS : logSigmaGSq ≤ 3 * S := by
    rw [hLAux2, Real.log_mul hSigmaPos.ne' (by positivity), Real.log_pow]
    have : Real.log σ ≤ Real.log S := Real.log_le_log hSigmaPos hSigmaLe3
    push_cast
    linarith
  set r : ℝ := 20 * σ * (1 + logSigmaGSq) with hr
  have hr0 : 0 ≤ r := by positivity
  have hrS : r ≤ 80 * S ^ 2 := by
    have hm : σ * (1 + logSigmaGSq) ≤ S * (1 + 3 * S) := mul_le_mul hSigmaLe3 (by linarith) (by linarith) hS0.le
    have he : r = 20 * (σ * (1 + logSigmaGSq)) := by rw [hr]; ring
    have hExpandSProduct : S * (1 + 3 * S) = S + 3 * S ^ 2 := by ring
    linarith
  have hLogGSqEq : Real.log (G ^ 2) = 2 * Real.log G := by rw [Real.log_pow]; push_cast; ring
  choose p hp using fun v => exists_rat_near_adapted w (hπ v).1 hσ hDeltaPos hδ1 (hn v).1
  choose p' hp' using fun v => exists_rat_near_adapted w (hπ v).2 hσ hDeltaPos hδ1 (hn v).2
  simp only [hLogSigmaDivDeltaEq] at hp hp'
  have hRLeGSq : R ≤ G ^ 2 := by linarith
  have hrLeGSq : r ≤ G ^ 2 := by linarith
  have hBLeGSq : B ≤ G ^ 2 := hB.trans hGLeSq
  have hCMulSigmaSuccLeG : w.supportedSet * (σ + 1) ≤ G := by
    have h1 : w.supportedSet * (σ + 1) ≤ S * (σ + 1) := mul_le_mul_of_nonneg_right hCLeS (by linarith)
    have h2 : S * (σ + 1) ≤ 2 * S ^ 2 := by nlinarith
    linarith
  have hCMulSigmaSuccLeGSq : w.supportedSet * (σ + 1) ≤ G ^ 2 := hCMulSigmaSuccLeG.trans hGLeSq
  have hCLeGSq : w.supportedSet ≤ G ^ 2 := by linarith
  choose w₁ hw₁ using fun v =>
    exists_rat_box_approx_and_dist_le w ω hω hHundredLeGSq hCLeGSq hInvGSqLeDelta hδ1 hRLeGSq hrLeGSq hBLeGSq hCMulSigmaSuccLeGSq hGSqPowTenLeLambda hu (hp v).1
  have hR₁ : R + r + δ ≤ G ^ 2 := by linarith
  have hB₁ : B + w.supportedSet * (σ + 1) + 10 * w.supportedSet * (R + r + 1) * Real.log (G ^ 2) ≤ G ^ 2 := by
    rw [hLogGSqEq]
    have hCMulLogGNonneg : 0 ≤ w.supportedSet * Real.log G := mul_nonneg hc0 hLogGNonneg
    have h0 : w.supportedSet * Real.log G ≤ S * S := mul_le_mul hCLeS hLogLe hLogGNonneg hS0.le
    have h1 : w.supportedSet * Real.log G * (R + r + 1) ≤ w.supportedSet * Real.log G * (82 * S ^ 6) :=
      mul_le_mul_of_nonneg_left (by linarith) hCMulLogGNonneg
    have hScaledCLogGLe : w.supportedSet * Real.log G * (82 * S ^ 6) ≤ S * S * (82 * S ^ 6) :=
      mul_le_mul_of_nonneg_right h0 (by positivity)
    have h2 : 20 * (S * S * (82 * S ^ 6)) ≤ G := by
      have e : 20 * (S * S * (82 * S ^ 6)) = 1640 * S ^ 8 := by ring
      rw [e]
      exact (mul_pow_le_pow_of_le_pow_sub2 (C := 1640) hS (k := 8) (m := 50) (by norm_num) (by norm_num)).trans hSLeG
    have e : 10 * w.supportedSet * (R + r + 1) * (2 * Real.log G) = 20 * (w.supportedSet * Real.log G * (R + r + 1)) := by ring
    have hThreeGLeGSq : 3 * G ≤ G ^ 2 := by nlinarith
    linarith
  choose w₂ hw₂ using fun v =>
    exists_rat_box_approx_and_dist_le w ω hω hHundredLeGSq hCLeGSq hInvGSqLeDelta hδ1 hR₁ hrLeGSq hB₁ hCMulSigmaSuccLeGSq hGSqPowTenLeLambda (hw₁ v).1 (hp' v).1
  refine ⟨w₂, fun v => ⟨(hw₂ v).1.mono ?_ ?_, ((hw₂ v).2.2.1.trans (hw₁ v).2.2.1).mono ?_⟩, ?_⟩
  · linarith
  · rw [hLogGSqEq]
    have e : B + 2 * w.supportedSet * (σ + 1) + 40 * w.supportedSet * (R + (40 * σ * (1 + logSigmaGSq) + 4) + 1) * Real.log G -
        (B + w.supportedSet * (σ + 1) + 10 * w.supportedSet * (R + r + 1) * (2 * Real.log G) + w.supportedSet * (σ + 1) +
          10 * w.supportedSet * (R + r + δ + r + 1) * (2 * Real.log G)) =
          20 * (w.supportedSet * Real.log G * (r + 8 - δ)) := by
      rw [hr]; ring
    have := mul_nonneg (mul_nonneg hc0 hLogGNonneg) (show 0 ≤ r + 8 - δ by linarith)
    linarith
  · linarith
  · have hMostPrimesPerVertex : ∀ v, ω.ForMostGoodPrimes (δ + δ) fun P =>
        (dist (w.reduce2 P (w₂ v)) (w.reduce2 P (w₁ v) ⊞₂ w.reduce2 P (p' v)) ≤ δ ∧
          dist (w₁ v) (p' v) ≤ dist (w.reduce2 P (w₁ v)) (w.reduce2 P (p' v)) + δ) ∧
        (dist (w.reduce2 P (w₁ v)) (w.reduce2 P u ⊞₂ w.reduce2 P (p v)) ≤ δ ∧
          dist u (p v) ≤ dist (w.reduce2 P u) (w.reduce2 P (p v)) + δ) :=
      fun v => PrimeWeights2.ForMostGoodPrimes.conj2 ω (hw₂ v).2.2.2 (hw₁ v).2.2.2
    have hMostPrimesAllVertices := PrimeWeights2.forMostGoodPrimes_finset_conj ω Finset.univ (fun _ => δ + δ) _ fun v _ => hMostPrimesPerVertex v
    refine PrimeWeights2.ForMostGoodPrimes.mono ω hMostPrimesAllVertices ?_ fun P hPMem hQ v => ?_
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact le_of_eq (by rw [hDeltaDef]; ring)
    · obtain ⟨⟨h₂, -⟩, ⟨h₁, -⟩⟩ := hQ v (Finset.mem_univ v)
      have hPIn2 : P ∈ w.SubFamily := hω (Finset.mem_coe.2 hPMem)
      have hpP := (hp v).2.2 P hPIn2
      have hPrimeApprox := (hp' v).2.2 P hPIn2
      have hmid : dist (w.reduce2 P u ⊞₂ w.reduce2 P (p v)) (w.reduce2 P u ⊞₂ (w.A.res P).F (π v)) ≤ δ := by
        have := MetricCone.dist_box_eq_of_compatible (w.reduce2 P u) (w.reduce2 P (p v)) (w.reduce2 P u) ((w.A.res P).F (π v))
        rw [dist_self, zero_add] at this
        exact this.trans hpP
      calc dist (w.reduce2 P (w₂ v)) ((w.reduce2 P u ⊞₂ (w.A.res P).F (π v)) ⊞₂ (w.A.res P).F (π' v))
          ≤ dist (w.reduce2 P (w₂ v)) (w.reduce2 P (w₁ v) ⊞₂ w.reduce2 P (p' v)) +
              dist (w.reduce2 P (w₁ v) ⊞₂ w.reduce2 P (p' v))
                ((w.reduce2 P u ⊞₂ (w.A.res P).F (π v)) ⊞₂ (w.A.res P).F (π' v)) := dist_triangle _ _ _
        _ ≤ δ + (dist (w.reduce2 P (w₁ v)) (w.reduce2 P u ⊞₂ (w.A.res P).F (π v)) +
              dist (w.reduce2 P (p' v)) ((w.A.res P).F (π' v))) := add_le_add h₂ (MetricCone.dist_box_eq_of_compatible _ _ _ _)
        _ ≤ δ + ((δ + δ) + δ) := by
            gcongr
            exact (dist_triangle _ _ _).trans (add_le_add h₁ hmid)
        _ = 4 * G⁻¹ ^ 2 := by rw [hDeltaDef]; ring

end ZeroEstimates.Field.Quantitative2
