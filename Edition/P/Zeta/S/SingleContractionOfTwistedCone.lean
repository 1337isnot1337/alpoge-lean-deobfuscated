/- Reading edition
Bounds the distance between a contracted, unit-twisted and shifted cone point and the
untwisted shifted cone point by 2ϱη1 + 2η3 + 4η2 under nondegeneracy and stabilizer
closeness.
-/

module

public import P.Zeta.S.SignedDigitContraction
public import P.ZeroEstimates.M.MultiCoordinateLayeredConeProperties
public import P.Zeta.C.ConeAdditionWithFixedPoints
public import P.Auxiliary.F.FiltrationPairingAndOpposites

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.GridApproximation

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W}

theorem dist_contract_twisted_cone_le (S : Scheme2 D) {n : ℕ} {σ Γ Γ' : Type} [Fintype σ] [DecidableEq σ] [Fintype Γ]
    [Fintype Γ'] {A : σ → ℕ → ℝ → ℝ≥0} (hA : ∀ α, ZeroEstimates.IsDecreasingProfile n (A α)) {ϱ : ℝ≥0}
    (hGammaLe10 : ∀ α, ∀ μ ∈ admissibleWindow p, A α 0 μ ≤ ϱ) {B : SignedDigitExpansion} {G : SampleDomain → Γ} (hG : B.Is G) {G' : SampleDomain → Γ'} {η₁ η₂ η₃ : ℝ}
    (h₁ : dist (partitionValue W G) (partitionValue W G') ≤ η₁) {F : SampleDomain → σ → ZMod (p ^ n)} (hU : Uniform2 (pair2 F G')) {y : W.M.F}
    (hy : ∃ y₁ : W.M.F, Invariant2 G' y₁ ∧ dist y y₁ ≤ η₃) (hNearFixed3 : ∃ y₀ : W.M.F, B.On2 y₀ ∧ dist y y₀ ≤ η₂)
    (hNearAdapted : ∃ z₀ : W.M.F, B.IsAdapted W z₀ ∧ dist (ZeroEstimates.Cone.coneSum2 S n A F) z₀ ≤ η₂) (u : σ → (ZMod (p ^ n))ˣ)
    (φ : σ → Γ' → ZMod (p ^ n)) :
    dist (addScaledSignedDigits W B ϱ (y ⊞₂ ZeroEstimates.Cone.coneSum2 S n A fun ω α => (u α : ZMod (p ^ n)) * F ω α + φ α (G' ω)))
      (y ⊞₂ ZeroEstimates.Cone.coneSum2 S n A F) ≤ 2 * ϱ * η₁ + 2 * η₃ + 4 * η₂ := by
  obtain ⟨y₁, hy₁, hyOneSpec2⟩ := hy
  obtain ⟨y₀, hy₀, hyZeroSpec⟩ := hNearFixed3
  obtain ⟨z₀, hz₀, hzZeroSpec2⟩ := hNearAdapted
  have hConeProp := twisted_cone_add_eq S hA hGammaLe10 hU hy₁ u φ
  generalize ZeroEstimates.Cone.coneSum2 S n A (fun ω α => (u α : ZMod (p ^ n)) * F ω α + φ α (G' ω)) = v at hConeProp ⊢
  generalize ZeroEstimates.Cone.coneSum2 S n A F = m at hConeProp hzZeroSpec2 ⊢
  have ho := (SignedDigitExpansion.of_equiv2 (W := W) B).smul ϱ
  have hFixSum : addScaledSignedDigits W B ϱ (y₀ ⊞₂ z₀) = y₀ ⊞₂ z₀ :=
    ho.box_opposite_cancel (ho.compatible_box ((SignedDigitExpansion.of_equiv2 B).compatible_smul_pair (SignedDigitExpansion.cancelsOnSteps_of_on hy₀) ϱ)
      ((SignedDigitExpansion.of_equiv2 B).compatible_smul_pair (SignedDigitExpansion.cancelsOnSteps_of_adapted hz₀) ϱ))
  have hNonexpansive : ∀ a b : W.M.F, dist (addScaledSignedDigits W B ϱ a) (addScaledSignedDigits W B ϱ b) ≤ dist a b := fun a b => by
    unfold addScaledSignedDigits
    refine (MetricCone.dist_box_eq_of_compatible _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    refine (MetricCone.dist_box_eq_of_compatible _ _ _ _).trans ?_
    rw [dist_self, add_zero]
  have htop : B.top W = partitionValue W G := hG.top
  have hswap : dist (ϱ • partitionValue W G) (ϱ • partitionValue W G') ≤ ϱ * η₁ := by
    rw [MetricCone.dist_smul_smul]
    exact mul_le_mul_of_nonneg_left h₁ ϱ.coe_nonneg
  have d1 : dist (addScaledSignedDigits W B ϱ (y ⊞₂ v)) ((y₁ ⊞₂ m ⊞₂ ϱ • partitionValue W G') ⊞₂ ϱ • B.neg2 W) ≤ η₃ + ϱ * η₁ := by
    rw [← hConeProp]
    unfold addScaledSignedDigits
    rw [htop]
    refine (MetricCone.dist_box_eq_of_compatible _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    refine (MetricCone.dist_box_eq_of_compatible _ _ _ _).trans (add_le_add ?_ hswap)
    refine (MetricCone.dist_box_eq_of_compatible _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    exact hyOneSpec2
  have d2 : dist ((y₁ ⊞₂ m ⊞₂ ϱ • partitionValue W G') ⊞₂ ϱ • B.neg2 W) (addScaledSignedDigits W B ϱ (y ⊞₂ m)) ≤ η₃ + ϱ * η₁ := by
    unfold addScaledSignedDigits
    rw [htop]
    refine (MetricCone.dist_box_eq_of_compatible _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    refine (MetricCone.dist_box_eq_of_compatible _ _ _ _).trans (add_le_add ?_ (by rw [dist_comm]; exact hswap))
    refine (MetricCone.dist_box_eq_of_compatible _ _ _ _).trans ?_
    rw [dist_self, add_zero, dist_comm]
    exact hyOneSpec2
  have d3 : dist (addScaledSignedDigits W B ϱ (y ⊞₂ m)) (y ⊞₂ m) ≤ 4 * η₂ := by
    have h1 : dist (y ⊞₂ m) (y₀ ⊞₂ z₀) ≤ 2 * η₂ := (MetricCone.dist_box_eq_of_compatible _ _ _ _).trans (by linarith)
    calc dist (addScaledSignedDigits W B ϱ (y ⊞₂ m)) (y ⊞₂ m)
        ≤ dist (addScaledSignedDigits W B ϱ (y ⊞₂ m)) (addScaledSignedDigits W B ϱ (y₀ ⊞₂ z₀)) + dist (y₀ ⊞₂ z₀) (y ⊞₂ m) := by
          rw [hFixSum]
          exact dist_triangle _ _ _
      _ ≤ 2 * η₂ + 2 * η₂ := add_le_add ((hNonexpansive _ _).trans h1) (by rw [dist_comm]; exact h1)
      _ = 4 * η₂ := by ring
  have h4 := dist_triangle4 (addScaledSignedDigits W B ϱ (y ⊞₂ v)) ((y₁ ⊞₂ m ⊞₂ ϱ • partitionValue W G') ⊞₂ ϱ • B.neg2 W)
    (addScaledSignedDigits W B ϱ (y ⊞₂ m)) (y ⊞₂ m)
  linarith

end ZetaTheory.GridApproximation
