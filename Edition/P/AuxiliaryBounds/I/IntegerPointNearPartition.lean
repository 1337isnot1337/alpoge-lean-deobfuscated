/- Reading edition
For a variable with entropy at most σ², produces a finite integer-step point of bounded
degree within distance 3 of the t-scaled partition element, globally and at every prime
reduction.
-/

module

public import P.AuxiliaryBounds.R.RationalNearPartitions
public import P.AuxiliaryBounds.F.FiltrationInterleavingAndDiscretization
public import P.AuxiliaryBounds.I.IntegerStepRescaling

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone LocalModels

variable {A : ArithmeticModel} {d : DegreeTheory A}

theorem exists_integer_point_near_scaled_partition (hA : d.DegreeEstimates 2000) {Γ : Type} {Z : SampleDomain → Γ} (hDataZ : Loc Z) {σ t : ℝ} (hσ : 1 ≤ σ)
    (hH : AuxiliaryTheory.PrimeCoordinates.H Z ≤ σ ^ 2) (ht : 1 ≤ t) {R₀ : ℕ}
    (hR₀ : t * 20 * σ * (1 + Real.log (σ * t)) + 3 ≤ R₀) :
    ∃ y : A.M.F, A.isFiniteBasic y ∧ IsIntegerStep y R₀ ∧ d.D y ≤ 2000 * (t * σ + t + 1) ∧
      dist y (t.toNNReal • partitionValue A.toEquivariantModel Z) ≤ 3 ∧
      ∀ P : Nat.Primes, dist (A.restrictValue P y) (t.toNNReal • partitionValue (A.res P) Z) ≤ 3 := by
  have hTPos : (0 : ℝ) < t := by linarith
  have hδ : (0 : ℝ) < 1 / t := by positivity
  have hδ₁ : 1 / t ≤ 1 := by rw [div_le_one hTPos]; exact ht
  obtain ⟨y₀, hy₀, hd₀, hP₀⟩ := exists_rat_near_partition (A := A) hA hDataZ hσ hδ hδ₁ hH
  obtain ⟨z, N, hf, hN, hNLeMul, -, hD, hZSpec⟩ := exists_integer_step_approx hA hy₀ ht
  have hSigmaDivInv : σ / (1 / t) = σ * t := by field_simp
  rw [hSigmaDivInv] at hNLeMul
  have hNLeRZero : N ≤ R₀ := by
    have : (N : ℝ) ≤ R₀ := by nlinarith
    exact_mod_cast this
  have hCoeTToNNReal : (t.toNNReal : ℝ) = t := Real.coe_toNNReal _ hTPos.le
  have hTMulInv : t * (1 / t) = 1 := by field_simp
  have hScaledDistLeOne : dist (t.toNNReal • y₀) (t.toNNReal • partitionValue A.toEquivariantModel Z) ≤ 1 := by
    rw [MetricCone.dist_smul_smul, hCoeTToNNReal]
    calc t * dist y₀ (partitionValue A.toEquivariantModel Z) ≤ t * (1 / t) := mul_le_mul_of_nonneg_left hd₀ hTPos.le
      _ = 1 := hTMulInv
  refine ⟨z, hf, hN.mono hNLeRZero, ?_, ?_, fun P => ?_⟩
  · nlinarith
  · calc dist z (t.toNNReal • partitionValue A.toEquivariantModel Z)
          ≤ dist z (t.toNNReal • y₀) + dist (t.toNNReal • y₀) (t.toNNReal • partitionValue A.toEquivariantModel Z) :=
            dist_triangle _ _ _
      _ ≤ 2 + 1 := add_le_add hZSpec hScaledDistLeOne
      _ = 3 := by norm_num
  · have h1 : dist (A.restrictValue P z) (A.restrictValue P (t.toNNReal • y₀)) ≤ 2 := by
      have := (ArithmeticModel.lipschitz_reduce P).dist_le_mul z (t.toNNReal • y₀)
      simp only [NNReal.coe_one, one_mul] at this
      linarith
    have h2 : dist (A.restrictValue P (t.toNNReal • y₀)) (t.toNNReal • partitionValue (A.res P) Z) ≤ 1 := by
      rw [ArithmeticModel.reduce_smul, MetricCone.dist_smul_smul, hCoeTToNNReal]
      calc t * dist (A.restrictValue P y₀) (partitionValue (A.res P) Z) ≤ t * (1 / t) := mul_le_mul_of_nonneg_left (hP₀ P) hTPos.le
        _ = 1 := hTMulInv
    calc dist (A.restrictValue P z) (t.toNNReal • partitionValue (A.res P) Z)
          ≤ dist (A.restrictValue P z) (A.restrictValue P (t.toNNReal • y₀)) +
            dist (A.restrictValue P (t.toNNReal • y₀)) (t.toNNReal • partitionValue (A.res P) Z) := dist_triangle _ _ _
      _ ≤ 2 + 1 := add_le_add h1 h2
      _ = 3 := by norm_num

end ZeroEstimates
