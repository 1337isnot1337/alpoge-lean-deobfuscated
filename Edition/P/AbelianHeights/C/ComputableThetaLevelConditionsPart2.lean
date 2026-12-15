/- Reading edition
Defines regularity conditions on theta presentations at level M and a computable modulus
4(h+1), proving that every multiple of this modulus satisfies all level conditions when g
≥ 2.
-/

module
public import P.AbelianHeights.C.ComputableAdmissibleThetaLevelBoundPart2

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

variable {g M : ℕ}

def isRegularThetaPair (P : NormalThetaPresentation g M) (σ₀ : ThetaCharacteristic g 2 → ThetaCharacteristic g M)
    (n₂ : (ThetaCharacteristic g 2 → ThetaCharacteristic g M) → ℤ) : Prop :=
  IsParityLift σ₀ ∧ (∀ σ, n₂ σ ≠ 0 → IsParityLift σ) ∧ (selectedThetaProduct M σ₀).1 ≠ 0 ∧
    thetaProductLinearCombination M n₂ ≠ 0 ∧ ∀ x₁ x₂ : P.ring,
      (x₁ : FunctionField3 g) = algebraMap (SiegelChartAlgebra g) (FunctionField3 g) (selectedThetaProduct M σ₀).1 →
      (x₂ : FunctionField3 g) = algebraMap (SiegelChartAlgebra g) (FunctionField3 g) (thetaProductLinearCombination M n₂) →
      IsSMulRegular (P.ring ⧸ Ideal.span {x₁}) (Ideal.Quotient.mk (Ideal.span {x₁}) x₂)

def levelConditionsHold (g M : ℕ) : Prop := 2 ≤ g ∧ 0 < M ∧ 4 ∣ M ∧ thetaJacobianModuleFinite g M ∧ thetaJacobianTrdegBound g M ∧
  thetaJacobianHomogeneousDecomposition g M ∧ thetaJacobianIndependenceTransfer g M ∧ ThetaProductRadicalMembership g M ∧
    ∀ P : NormalThetaPresentation g M, ∃ σ₀ n₂, isRegularThetaPair P σ₀ n₂

def levelModulus2 (g : ℕ) : ℕ := 4 * (dual_height_jump g + 1)

theorem levelModulus_computable : Computable levelModulus2 :=
  (Primrec.nat_mul.to_comp.comp (Computable.const 4)
    (Primrec.nat_add.to_comp.comp computable_dual_height_jump (Computable.const 1))).of_eq fun g =>
      (levelModulus2.eq_1 g).symm

theorem levelConditions_of_large {g M : ℕ} (hg : 2 ≤ g) (hM : 0 < M) (h4 : 4 ∣ M) (hle : dual_height_jump g ≤ M) :
    levelConditionsHold g M := by
  have hL := admissible_of_dual_height_jump_le hM h4 hle
  have hF : ∀ g' ≤ g, thetaJacobianProperties g' M := fun g' hg' => frame_data_of_level_hyp (hL.mono hg')
  obtain ⟨hfin, hFCond, hgr, -, hFProp⟩ := hF g le_rfl
  have hLF := radical_membership_of_admissible_level hL hF
  refine ⟨hg, hM, h4, hfin, hFCond, hgr, hFProp, hLF, fun P => ?_⟩
  obtain ⟨σ₀, n₂, h⟩ := P.exists_regular_pair_of_height_ge_two Growth4.exists_regular_in_span_of_height_two hLF
    (NormalThetaPresentation.prime_height_ge_two_of_admissible Growth4.height_two_of_integral_extension hg hL hF P)
  exact ⟨σ₀, n₂, h⟩

theorem levelConditions_of_dvd :
    ∀ g, 2 ≤ g → 0 < levelModulus2 g ∧ ∀ M, 0 < M → levelModulus2 g ∣ M → levelConditionsHold g M := by
  intro g hg
  refine ⟨by unfold levelModulus2; omega, fun M hM hdvd => ?_⟩
  have h4 : 4 ∣ M := (Dvd.intro _ rfl).trans hdvd
  have hle : dual_height_jump g ≤ M := by
    have := Nat.le_of_dvd hM hdvd
    unfold levelModulus2 at this
    omega
  exact levelConditions_of_large hg hM h4 hle

end ArithmeticCore.AbelianHeights2
