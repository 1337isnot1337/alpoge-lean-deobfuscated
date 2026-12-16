/- Reading edition
Proves primeBlockLiftExistence from ApproxProductUniform, transfers it across
nonzero linear updates and matrices surjective mod P^n outside a prime budget, and
reduces the added error to 1/J under large-scale bounds, t^2 ≤ z α, and card σ ≤ J.
-/

import P.ExplicitBounds.P.PrimeBlockTowerApproximation
import P.ExplicitBounds.H.HeightAndPrimeLawsBundle
import P.ExplicitBounds.C.CouplingLawsBundle

open scoped NNReal BigOperators

noncomputable section

namespace ArithBounds.TowerApproximation2

open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone

private lemma pow_le_exp_of_log_le {P : ℕ} (hP : 0 < P) (n : ℕ) {l : ℝ} (h : Real.log P ≤ l) :
    (P : ℝ) ^ n ≤ Real.exp (n * l) := by
  rw [← Real.exp_log (Nat.cast_pos.2 hP), ← Real.exp_nat_mul]
  gcongr

def modApproxOfProductUniform : Prop :=
  ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (S : PrimeFrameData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → IntRandomVariable) (z : σ → ℝ) (π : ℝ),
    ApproxProductUniform Z z π → primeBlockLiftExistence S Z (π + ∑ α, 2 * Real.exp (n * S.logPrimeUpperBound - z α)) 0

theorem mod_approx_of_product_uniform : modApproxOfProductUniform := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hBoxModRed, hExistsModApprox, -⟩ := coupling_laws_hold
  intro A d n S σ _ _ Z z π hDataZ
  refine ⟨∅, by simp, fun P hP _ => ?_⟩
  have hq : ∀ α : σ, 1 ≤ (fun _ => (P : ℕ) ^ n) α := fun _ => Nat.one_le_pow _ _ P.2.pos
  obtain ⟨E, hE⟩ := hExistsModApprox _ Z _ hDataZ.1 (hBoxModRed Z z π hDataZ _ hq)
  refine ⟨E, hE.1, hE.2.trans ?_⟩
  gcongr with α
  split_ifs
  · positivity
  · rw [Real.exp_sub, ← mul_div_assoc]
    gcongr
    push_cast
    exact pow_le_exp_of_log_le P.2.pos n (S.primeBounds P hP).2

def modApproxLinearUpdate : Prop :=
  ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (S : PrimeFrameData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → IntRandomVariable) (p m : ℝ) (α γ : σ) (β χ : ℤ) (T : ℝ),
    primeBlockLiftExistence S Z p m → α ≠ γ → β ≠ 0 → |(β : ℝ)| ≤ Real.exp T →
        primeBlockLiftExistence S (updateLinearCombination Z α γ β χ) p (m + 2 * T)

theorem mod_approx_linear_update : modApproxLinearUpdate := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hRowOp, -⟩ := coupling_laws_hold
  obtain ⟨-, -, -, -, -, -, -, hPartitionMono, hAnd, -, -, -, -, hUnitPartition, -⟩ := height_prime_laws_hold
  intro A d n S σ _ _ Z p m α γ β χ T hDataZ hαγ hβ hT
  refine hPartitionMono S _ _ _ _ (hAnd S _ _ _ _ hDataZ (hUnitPartition S β T hβ hT)) le_rfl ?_
  rintro P - ⟨⟨E, hE⟩, -, hu⟩
  exact ⟨_, hRowOp _ Z E p α γ β χ hE hαγ hu⟩

def modApproxMatrixImage : Prop :=
  ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (S : PrimeFrameData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      {τ : Type} [Fintype τ] [DecidableEq τ] (Z : σ → IntRandomVariable) (p m m' : ℝ) (M : Matrix τ σ ℤ),
    primeBlockLiftExistence S Z p m →
        S.HoldsOutsideExceptions m'
        (fun P => Function.Surjective (M.map (Int.cast : ℤ → ZMod ((P : ℕ) ^ n))).mulVec) →
    primeBlockLiftExistence S (fun β ω => ∑ α, M β α * Z α ω) p (m + m')

theorem mod_approx_matrix_image : modApproxMatrixImage := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hPushHom, -⟩ := coupling_laws_hold
  obtain ⟨-, -, -, -, -, -, -, hPartitionMono, hAnd, -⟩ := height_prime_laws_hold
  intro A d n S σ _ _ τ _ _ Z p m m' M hDataZ hM
  refine hPartitionMono S _ _ _ _ (hAnd S _ _ _ _ hDataZ hM) le_rfl ?_
  rintro P - ⟨⟨E, hE⟩, hs⟩
  let Φ := (M.map (Int.cast : ℤ → ZMod ((P : ℕ) ^ n))).mulVecLin.toAddMonoidHom
  refine ⟨_, hPushHom _ Z E p _ Φ hE hs fun ω => ?_⟩
  funext β
  simp [Φ, Matrix.mulVec, dotProduct]

private lemma sum_exp_errors_le_inv {σ : Type} [Fintype σ] {n : ℕ} {J t : ℝ} {z : σ → ℝ}
    (hJGe20 : 20 ≤ J) (hLogBound28 : Real.log J ≤ t) (ht : 11 * (n : ℝ) + 20 ≤ t) (hz : ∀ α, t ^ 2 ≤ z α)
    (hcard : (Fintype.card σ : ℝ) ≤ J) :
    ∑ α, 2 * Real.exp (n * (11 * t) - z α) ≤ J⁻¹ := by
  have hJPos : 0 < J := by linarith
  have hLogJNonneg : 0 ≤ Real.log J := Real.log_nonneg (by linarith)
  have hExpBound (α : σ) : 2 * Real.exp (n * (11 * t) - z α) ≤ 2 * (J ^ 3)⁻¹ := by
    rw [← Real.exp_log (pow_pos hJPos 3), ← Real.exp_neg]
    gcongr
    rw [Real.log_pow]
    push_cast
    nlinarith [hz α, mul_nonneg (hLogJNonneg.trans hLogBound28) (by linarith : (0 : ℝ) ≤ t - 11 * n - 20)]
  calc ∑ α, 2 * Real.exp (n * (11 * t) - z α)
      ≤ Fintype.card σ * (2 * (J ^ 3)⁻¹) := by
        have h := Finset.sum_le_card_nsmul Finset.univ _ _ fun α _ => hExpBound α
        rwa [Finset.card_univ, nsmul_eq_mul] at h
    _ ≤ J * (2 * (J ^ 3)⁻¹) := by gcongr
    _ = 2 / J * J⁻¹ := by field_simp
    _ ≤ J⁻¹ := mul_le_of_le_one_left (by positivity) ((div_le_one hJPos).2 (by linarith))

def scaleModApproxExistence : Prop :=
  ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (S : PrimeFrameData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (b C : ℕ) (J t : ℝ) (Z : σ → IntRandomVariable) (z : σ → ℝ) (π : ℝ),
    PrimeFrameScaleBounds S b J t → LargeScaleConditions n b C S.degreeEstimateConstant J t → ApproxProductUniform Z z π → (∀ α, t
        ^ 2 ≤ z α) → (Fintype.card σ : ℝ) ≤ J →
    primeBlockLiftExistence S Z (π + J⁻¹) 0

theorem scale_mod_approx_existence : scaleModApproxExistence := by
  intro A d n S σ _ _ b C J t Z z π hS hC hDataZ hz hcard
  have hsum := sum_exp_errors_le_inv hC.hJLarge hC.hLogJLeT hC.htLarge.2.1 hz hcard
  rw [← hS.logPrimeUpperBound] at hsum
  obtain ⟨B, hB, hE⟩ := mod_approx_of_product_uniform S Z z π hDataZ
  refine ⟨B, hB, fun P hP hPGood => ?_⟩
  obtain ⟨E, hE⟩ := hE P hP hPGood
  exact ⟨E, hE.1, hE.2.trans (by linarith)⟩

end ArithBounds.TowerApproximation2
