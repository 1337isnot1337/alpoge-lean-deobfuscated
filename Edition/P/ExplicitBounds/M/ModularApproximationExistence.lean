/- Reading edition
Derives nondegenerate modular approximations from approximate product uniformity,
transfers them through coordinate updates and surjective matrices, and bounds the
additional error under spacing hypotheses.
-/

import P.ExplicitBounds.P.PrimeBlockTowerApproximation
import P.ExplicitBounds.H.HeightAndPrimeLawsBundle
import P.ExplicitBounds.C.CouplingLawsBundle

open scoped NNReal BigOperators

noncomputable section

namespace ArithBounds.TowerApproximation2

open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone

private lemma pow_le_exp_of_log_le {P : ℕ} (hP : 0 < P) (n : ℕ) {l : ℝ} (h : Real.log P ≤ l) :
    (P : ℝ) ^ n ≤ Real.exp (n * l) := by
  rw [← Real.exp_log (Nat.cast_pos.2 hP), ← Real.exp_nat_mul]
  gcongr

def modApproxOfProductUniform : Prop :=
  ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (S : PrimeFrameData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → IntRandomVariable) (z : σ → ℝ) (π : ℝ),
    ApproxProductUniform Z z π → primeBlockLiftExistence S Z (π + ∑ α, 2 * Real.exp (n * S.width2 - z α)) 0

theorem mod_approx_of_product_uniform : modApproxOfProductUniform := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hFirstStep, hDeriv3, -⟩ := coupling_laws_hold
  intro A d n S σ _ _ Z z π hDataZ
  refine ⟨∅, by simp, fun P hP _ => ?_⟩
  have hq : ∀ α : σ, 1 ≤ (fun _ => (P : ℕ) ^ n) α := fun _ => Nat.one_le_pow _ _ P.2.pos
  obtain ⟨E, hE⟩ := hDeriv3 _ Z _ hDataZ.1 (hFirstStep Z z π hDataZ _ hq)
  refine ⟨E, hE.1, hE.2.trans ?_⟩
  gcongr with α
  split_ifs
  · positivity
  · rw [Real.exp_sub, ← mul_div_assoc]
    gcongr
    push_cast
    exact pow_le_exp_of_log_le P.2.pos n (S.hSecond P hP).2

def modApproxLinearUpdate : Prop :=
  ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (S : PrimeFrameData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → IntRandomVariable) (p m : ℝ) (α γ : σ) (β χ : ℤ) (T : ℝ),
    primeBlockLiftExistence S Z p m → α ≠ γ → β ≠ 0 → |(β : ℝ)| ≤ Real.exp T →
        primeBlockLiftExistence S (updateLinearCombination Z α γ β χ) p (m + 2 * T)

theorem mod_approx_linear_update : modApproxLinearUpdate := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hInput2, -⟩ := coupling_laws_hold
  obtain ⟨-, -, -, -, -, -, -, hMono, hAnd, -, -, -, -, hLast, -⟩ := height_prime_laws_hold
  intro A d n S σ _ _ Z p m α γ β χ T hDataZ hαγ hβ hT
  refine hMono S _ _ _ _ (hAnd S _ _ _ _ hDataZ (hLast S β T hβ hT)) le_rfl ?_
  rintro P - ⟨⟨E, hE⟩, -, hu⟩
  exact ⟨_, hInput2 _ Z E p α γ β χ hE hαγ hu⟩

def modApproxMatrixImage : Prop :=
  ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (S : PrimeFrameData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      {τ : Type} [Fintype τ] [DecidableEq τ] (Z : σ → IntRandomVariable) (p m m' : ℝ) (M : Matrix τ σ ℤ),
    primeBlockLiftExistence S Z p m →
        S.PrimeBlockPartition m'
        (fun P => Function.Surjective (M.map (Int.cast : ℤ → ZMod ((P : ℕ) ^ n))).mulVec) →
    primeBlockLiftExistence S (fun β ω => ∑ α, M β α * Z α ω) p (m + m')

theorem mod_approx_matrix_image : modApproxMatrixImage := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hHomog, -⟩ := coupling_laws_hold
  obtain ⟨-, -, -, -, -, -, -, hMono, hAnd, -⟩ := height_prime_laws_hold
  intro A d n S σ _ _ τ _ _ Z p m m' M hDataZ hM
  refine hMono S _ _ _ _ (hAnd S _ _ _ _ hDataZ hM) le_rfl ?_
  rintro P - ⟨⟨E, hE⟩, hs⟩
  let Φ := (M.map (Int.cast : ℤ → ZMod ((P : ℕ) ^ n))).mulVecLin.toAddMonoidHom
  refine ⟨_, hHomog _ Z E p _ Φ hE hs fun ω => ?_⟩
  funext β
  simp [Φ, Matrix.mulVec, dotProduct]

private lemma sum_exp_errors_le_inv {σ : Type} [Fintype σ] {n : ℕ} {J t : ℝ} {z : σ → ℝ}
    (hIndexJ : 20 ≤ J) (hlog : Real.log J ≤ t) (ht : 11 * (n : ℝ) + 20 ≤ t) (hz : ∀ α, t ^ 2 ≤ z α)
    (hcard : (Fintype.card σ : ℝ) ≤ J) :
    ∑ α, 2 * Real.exp (n * (11 * t) - z α) ≤ J⁻¹ := by
  have hJNonneg : 0 < J := by linarith
  have hLogNormBound2 : 0 ≤ Real.log J := Real.log_nonneg (by linarith)
  have hPointwise (α : σ) : 2 * Real.exp (n * (11 * t) - z α) ≤ 2 * (J ^ 3)⁻¹ := by
    rw [← Real.exp_log (pow_pos hJNonneg 3), ← Real.exp_neg]
    gcongr
    rw [Real.log_pow]
    push_cast
    nlinarith [hz α, mul_nonneg (hLogNormBound2.trans hlog) (by linarith : (0 : ℝ) ≤ t - 11 * n - 20)]
  calc ∑ α, 2 * Real.exp (n * (11 * t) - z α)
      ≤ Fintype.card σ * (2 * (J ^ 3)⁻¹) := by
        have h := Finset.sum_le_card_nsmul Finset.univ _ _ fun α _ => hPointwise α
        rwa [Finset.card_univ, nsmul_eq_mul] at h
    _ ≤ J * (2 * (J ^ 3)⁻¹) := by gcongr
    _ = 2 / J * J⁻¹ := by field_simp
    _ ≤ J⁻¹ := mul_le_of_le_one_left (by positivity) ((div_le_one hJNonneg).2 (by linarith))

def scaleModApproxExistence : Prop :=
  ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (S : PrimeFrameData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (b C : ℕ) (J t : ℝ) (Z : σ → IntRandomVariable) (z : σ → ℝ) (π : ℝ),
    PrimeFrameScaleBounds S b J t → LargeScaleConditions n b C S.scaleParameter2 J t → ApproxProductUniform Z z π → (∀ α, t
        ^ 2 ≤ z α) → (Fintype.card σ : ℝ) ≤ J →
    primeBlockLiftExistence S Z (π + J⁻¹) 0

theorem scale_mod_approx_existence : scaleModApproxExistence := by
  intro A d n S σ _ _ b C J t Z z π hS hGrowth3 hDataZ hz hcard
  have hsum := sum_exp_errors_le_inv hGrowth3.hJLarge hGrowth3.log_two_le hGrowth3.htLarge.2.1 hz hcard
  rw [← hS.width2] at hsum
  obtain ⟨B, hB, hE⟩ := mod_approx_of_product_uniform S Z z π hDataZ
  refine ⟨B, hB, fun P hP hBControl => ?_⟩
  obtain ⟨E, hE⟩ := hE P hP hBControl
  exact ⟨E, hE.1, hE.2.trans (by linarith)⟩

end ArithBounds.TowerApproximation2
