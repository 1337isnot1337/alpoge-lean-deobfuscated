/- Reading edition
Establishes simultaneous path approximations for two partition elements and a scaled graph
input with explicit radius, height and error bounds from composite modulus data.
-/

module
public import P.AuxiliaryBounds.P.PrimeComponentConstruction
public import P.AuxiliaryBounds.P.PathApproximationScalingBounds

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroEstimates.Field.Quantitative2.CompositeModulusPathBounds
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field ZeroEstimates.Field.Quantitative2
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : Setup2 L} {c c₁ k : ℕ} {κ : Type} [Fintype κ]
  [DecidableEq κ] {targetModulus : κ → ℕ} [∀ α, NeZero (targetModulus α)] {commonModulus : ℕ} [NeZero commonModulus]

theorem exists_eventually_reindex_sequence (D : CompositeModulusData w c c₁ k κ targetModulus commonModulus) (hc₁ : 100 ≤ c₁) (hk : 20 * c₁ + 2 ≤ k)
    {X : κ × Fin D.N → SampleDomain → ResidueVector w.D commonModulus} (hX : Uniform2 fun o i => X i o) :
    ∃ B₁ B₂ : ℝ, 0 ≤ B₁ ∧ B₁ ≤ (D.N * D.innerScale.T) ^ (c₁ + 2) ∧ 0 ≤ B₂ ∧ B₂ ≤ (D.N * D.innerScale.T) ^ (c₁ + 2) ∧
      w.PathApproximation (partitionValue w.W fun o i => highResidues (targetModulus i.1) (D.v' i.1) (X i o)) (D.innerScale.T ^ (c₁ + 110)) B₁
        (D.innerScale.T ^ 20)⁻¹ ∧
      w.PathApproximation (partitionValue w.W fun o i => lowOuterResidues w.m0 (D.M i.1) D.v₁ (targetModulus i.1) (X i o)) (D.innerScale.T ^ (c₁ + 110)) B₁
        (D.innerScale.T ^ 20)⁻¹ ∧
      w.PathApproximation ((⌈D.innerScale.T ^ 10⌉₊ : ℝ).toNNReal • D.jointPartitionElement X) (D.innerScale.T ^ (c₁ + 110)) B₂ (D.innerScale.T ^ 20)⁻¹ := by
  set T := D.sc.T with hTDef
  set S := D.innerScale.T with hS4
  have hTwoLeT : (2 : ℝ) ≤ T := le_trans (by exact_mod_cast D.q₀.2.two_le) D.hLogQBound5
  have hOneLeT : (1 : ℝ) ≤ T := by linarith
  have hST : S = T ^ k := D.hInnerScale.2.2.2.2.1
  have hTwoLeK : 2 ≤ k := by omega
  have hTS : T ^ 2 ≤ S := hST ▸ pow_le_pow_right₀ hOneLeT hTwoLeK
  have hTLeS : T ≤ S := le_trans (le_self_pow₀ hOneLeT (by norm_num)) hTS
  have hSixtyFourLeS : (64 : ℝ) ≤ S := by
    rw [hST]
    calc (64 : ℝ) = 2 ^ 6 := by norm_num
      _ ≤ T ^ 6 := pow_le_pow_left₀ (by norm_num) hTwoLeT 6
      _ ≤ T ^ k := pow_le_pow_right₀ hOneLeT (by omega)
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hS0 : (0 : ℝ) < S := by linarith
  have hN1 : (1 : ℝ) ≤ D.N := by exact_mod_cast D.hNPos8
  have hNLeS : (D.N : ℝ) ≤ S := by
    have h1 : D.sc'.T ^ c₁ = T ^ (20 * c₁) := by rw [D.inner'.2.2.2.2.1, ← pow_mul]
    have h2 : T ^ (20 * c₁) + 1 ≤ T ^ (20 * c₁ + 1) := by
      have h3 : (1 : ℝ) ≤ T ^ (20 * c₁) := one_le_pow₀ hOneLeT
      rw [pow_succ]; nlinarith
    calc (D.N : ℝ) ≤ D.sc'.T ^ c₁ + 1 := D.count_le_pow_add_one
      _ = T ^ (20 * c₁) + 1 := by rw [h1]
      _ ≤ T ^ (20 * c₁ + 1) := h2
      _ ≤ S := hST ▸ pow_le_pow_right₀ hOneLeT (by omega)
  have hParamLeS : w.supportedSet ≤ S := by
    have hParamPowTenLeT : w.supportedSet ^ 10 ≤ T := D.compat13.2.2.2
    by_cases h : 1 ≤ w.supportedSet
    · exact le_trans (le_trans (le_self_pow₀ h (by norm_num)) hParamPowTenLeT) hTLeS
    · push_neg at h; linarith
  have hZNonneg : 0 ≤ D.z := by
    have hq : (1 : ℝ) ≤ commonModulus := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne commonModulus)
    have := Real.log_nonneg hq
    exact le_trans (mul_nonneg (Nat.cast_nonneg _) this) D.hCardMulLogQLeZ
  have hHXLeSq : H (fun o i => X i o) ≤ S ^ 2 := by
    rw [hX.H]
    simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, ZMod.card, Nat.cast_pow, Real.log_pow,
      Nat.cast_mul]
    have hκ : (Fintype.card κ : ℝ) ≤ T := D.card_le
    calc ((Fintype.card κ : ℝ) * D.N) * ((Fintype.card w.D : ℝ) * Real.log commonModulus)
        ≤ ((Fintype.card κ : ℝ) * D.N) * D.z := mul_le_mul_of_nonneg_left D.hCardMulLogQLeZ (by positivity)
      _ ≤ (T * S) * T := by
          apply mul_le_mul (mul_le_mul hκ hNLeS (by positivity) (by linarith)) D.hZLeT5 hZNonneg (by positivity)
      _ = T ^ 2 * S := by ring
      _ ≤ S * S := mul_le_mul_of_nonneg_right hTS hS0.le
      _ = S ^ 2 := by ring
  have hLocX : Loc (fun o i => X i o) := hX.1
  have hTransformedXDetermined : determinedBy (fun o (i : κ × Fin D.N) => highResidues (targetModulus i.1) (D.v' i.1) (X i o)) (fun o i => X i o) := by
    intro o o' h; funext i
    have hi : X i o = X i o' := congrFun h i
    simp only [hi]
  have hScaledXDetermined : determinedBy (fun o (i : κ × Fin D.N) => lowOuterResidues w.m0 (D.M i.1) D.v₁ (targetModulus i.1) (X i o))
      (fun o i => X i o) := by
    intro o o' h; funext i
    have hi : X i o = X i o' := congrFun h i
    simp only [hi]
  have hDerivedXDetermined : determinedBy (fun o i => D.modularPair X i o) (fun o i => X i o) := by
    intro o o' h; funext i
    have hi : X i o = X i o' := congrFun h i
    simp only [CompositeModulusData.modularPair, CompositeModulusData.coarseLift, CompositeModulusData.fineDigits, Setup2.galoisIntegerLift, hi]
  set e : ℝ := (S ^ 20)⁻¹ with heDef2
  have he0 : 0 < e := by positivity
  have he1 : e ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hS1)
  have hrange : 10 * S ^ 2 / e ≤ S ^ (c₁ + 110) := by
    rw [heDef2, div_inv_eq_mul]
    calc 10 * S ^ 2 * S ^ 20 ≤ S * S ^ 2 * S ^ 20 := by gcongr; linarith
      _ = S ^ 23 := by ring
      _ ≤ S ^ (c₁ + 110) := pow_le_pow_right₀ hS1 (by omega)
  have hParamMulSuccLeCube : w.supportedSet * (S + 1) ≤ S ^ 3 := by
    calc w.supportedSet * (S + 1) ≤ S * (S + 1) := mul_le_mul_of_nonneg_right hParamLeS (by linarith)
      _ ≤ S ^ 3 := by nlinarith
  have hOneLeNS : 1 ≤ (D.N : ℝ) * S := one_le_mul_of_one_le_of_one_le hN1 hS1
  have hPowSLePowNS : ∀ m : ℕ, m ≤ c₁ + 2 → S ^ m ≤ (D.N * S) ^ (c₁ + 2) := fun m hm =>
    le_trans (pow_le_pow_right₀ hS1 hm) (pow_le_pow_left₀ hS0.le (le_mul_of_one_le_left hS0.le hN1) _)
  set ρ : ℕ := ⌈S ^ 10⌉₊ with hRhoDef2
  have hOneLeRho : (1 : ℝ) ≤ ρ := by
    have : 0 < ρ := Nat.ceil_pos.mpr (by positivity)
    exact_mod_cast this
  have hRhoUpper : (ρ : ℝ) ≤ 2 * S ^ 10 := by
    have h1 := (Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ S ^ 10)).le
    have h2 : (1 : ℝ) ≤ S ^ 10 := one_le_pow₀ hS1
    linarith
  have hRhoPos : (0 : ℝ) < ρ := by linarith
  have hr : (((ρ : ℝ).toNNReal : ℝ≥0) : ℝ) = ρ := Real.coe_toNNReal _ (Nat.cast_nonneg _)
  refine ⟨S ^ 3, ρ * S ^ 3, by positivity, hPowSLePowNS 3 (by omega), by positivity, ?_, ?_, ?_, ?_⟩
  · calc (ρ : ℝ) * S ^ 3 ≤ 2 * S ^ 10 * S ^ 3 := by gcongr
      _ ≤ S * S ^ 10 * S ^ 3 := by gcongr; linarith
      _ = S ^ 14 := by ring
      _ ≤ _ := hPowSLePowNS 14 (by omega)
  · have hA := pathApprox_partitionElement w (Loc.of_determined hLocX hTransformedXDetermined) hS1 he0 he1 ((entropy_le_of_measurable hLocX hTransformedXDetermined).trans hHXLeSq)
    exact Setup2.PathApproximation.mono w hA hrange hParamMulSuccLeCube le_rfl
  · have hA := pathApprox_partitionElement w (Loc.of_determined hLocX hScaledXDetermined) hS1 he0 he1 ((entropy_le_of_measurable hLocX hScaledXDetermined).trans hHXLeSq)
    exact Setup2.PathApproximation.mono w hA hrange hParamMulSuccLeCube le_rfl
  · have hDivRhoPos : 0 < e / ρ := div_pos he0 hRhoPos
    have hDivRhoLeOne : e / ρ ≤ 1 := (div_le_one hRhoPos).mpr (he1.trans hOneLeRho)
    have hA := Setup2.PathApproximation.smul w
      (pathApprox_partitionElement w (Loc.of_determined hLocX hDerivedXDetermined) hS1 hDivRhoPos hDivRhoLeOne ((entropy_le_of_measurable hLocX hDerivedXDetermined).trans hHXLeSq)) ((ρ : ℝ).toNNReal)
    rw [hr] at hA
    refine Setup2.PathApproximation.mono w hA ?_ ?_ ?_
    · have e1 : (ρ : ℝ) * (10 * S ^ 2 / (e / ρ)) = 10 * (ρ : ℝ) ^ 2 * S ^ 2 * S ^ 20 := by
        rw [heDef2]; field_simp
      rw [e1]
      calc 10 * (ρ : ℝ) ^ 2 * S ^ 2 * S ^ 20 ≤ 10 * (2 * S ^ 10) ^ 2 * S ^ 2 * S ^ 20 := by gcongr
        _ = 40 * S ^ 42 := by ring
        _ ≤ S * S ^ 42 := by gcongr; linarith
        _ = S ^ 43 := by ring
        _ ≤ S ^ (c₁ + 110) := pow_le_pow_right₀ hS1 (by omega)
    · exact mul_le_mul_of_nonneg_left hParamMulSuccLeCube hRhoPos.le
    · exact le_of_eq (by field_simp)

end ZeroEstimates.Field.Quantitative2.CompositeModulusPathBounds
