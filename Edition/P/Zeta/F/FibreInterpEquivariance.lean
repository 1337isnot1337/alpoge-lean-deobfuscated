/- Reading edition
Shows that nonnegative scalar multiplication preserves decreasing profiles and establishes
equivariance for scaled prime-level profile sums and their fiber interpolations over
finite node images.
-/

module
public import P.Zeta.P.ProjectiveNodeInterpolation
public import P.Zeta.N.NodeShellAndFramedSumBounds
public import P.PrimeCoordinates.P.ProjectiveInterpolationClosedCones

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SieveParams.FibreInterpEquivariance

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.GradedFlag Classical

variable {w : ZeroEstimates.Setup2} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ}

theorem is_decreasing_profile_smul {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : ZeroEstimates.IsDecreasingProfile n a) (t : ℝ≥0) : ZeroEstimates.IsDecreasingProfile n (t • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hanti, hz⟩ := ha
  refine ⟨fun j => (hm j).const_smul t, ⟨t * B, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hB j μ) (by positivity)
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hanti j μ) (by positivity)
  · funext μ; simp [hz j hj]

theorem eqv_smul_profile_sum (P : Nat.Primes) (n : ℕ) (a' : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0) (ha : ∀ α, IsDecreasingProfile n (a' α))
    (c : ℝ≥0) (v : IntegralProjectivePoint) :
    Eqv fun E : SampleDomain → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ n) => c • nodeFrameSum (w := w) P n (fun φ l => a' (φ, l)) E v := by
  intro γ E hE
  dsimp only
  rw [smul_comm γ c]
  congr 1
  by_cases h7 : 7 ≤ (P : ℕ)
  · exact NodeShellEquivariance.smul_framedNodeSum P n h7 (fun φ l => a' (φ, l)) (fun φ i => ha (φ, i)) v hE γ
  · unfold nodeFrameSum
    simp only [h7, ↓reduceDIte]
    exact AuxiliaryTheory.PrimeCoordinates.action_zero γ

theorem eqv_smul_fibre_interp (P : Nat.Primes) (n : ℕ) {k : ℕ} (ν : Fin k → ℤ) (nd : Fin k → IntegralProjectivePoint) (t : ℝ≥0)
    (c ρ₀ : Fin k → ℝ≥0) (g : Fin k → Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0) (hst : ∀ i α, IsDecreasingProfile n (g i α))
    (C : ℝ≥0) (pt : ℤ × ℤ) :
    Eqv fun E : SampleDomain → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ n) =>
      C • fibreInterp (P : ℕ) (Finset.univ.image fun i => IntegralProjectivePoint.weightLevelSet (P : ℕ) (some (ν i))) (nodeInterpValues (w := w) P n ν nd t c ρ₀ g E)
        (projectivePoint2 (P : ℕ) pt) := by
  intro γ E hE
  dsimp only
  rw [smul_comm γ C, smul_projective_op]
  congr 2
  funext u
  unfold nodeInterpValues
  split_ifs with h
  · exact eqv_smul_profile_sum P n (fun α => (((r - (α.2 : ℕ) : ℕ) : ℝ≥0) + ρ₀ h.choose) • g h.choose α)
      (fun α => is_decreasing_profile_smul (hst _ α) _) (t * c h.choose) (nd h.choose) γ E hE
  · exact AuxiliaryTheory.PrimeCoordinates.action_zero γ

end ZetaTheory.SieveParams.FibreInterpEquivariance
