/- Reading edition
Given moduli q1 and q' separated by large polynomial factors, constructs an intermediate
integer N with prescribed lower and upper growth relations to both, using constants
depending on ε1, κ and r.
-/

module

public import P.Zeta.B.BandProfileApproximationStructures
public import P.Zeta.S.ScaleParameterHypotheses
public import P.Zeta.P.ProfileFamilyScaleConditions
public import P.Zeta.B.BandApproximantAssembly
public import P.Zeta.S.ShiftedProfileStageDefinitions
public import P.Zeta.M.MainApproximationStatement

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.DefectVanishesOn.BandUpperComparison

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.MatrixExpBound ZetaTheory.Filter ZetaTheory.BlockIndex3

open Classical

theorem exists_intermediate_modulus (AuxResidueFamily windowProfileFamily2 : ℕ) : ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∃ c₀ : ℕ, ∀ C : ℝ, C₀ ≤ C → ∀ c : ℕ, c₀ ≤ c →
    ∀ (T ε₁ : ℝ) (κ r q₁ q' : ℕ), 100 ≤ T → 0 < ε₁ → ε₁ ≤ 1 / 10 → 1 ≤ r → 1 ≤ κ → 1 ≤ q₁ →
    (q₁ : ℝ) * C ^ (2 * r) * ((κ * r : ℕ) : ℝ) ^ (2 * C) * T ^ (2 * c) ≤ q' → (C / ε₁) ^ (2 * r) * T ^ c ≤ q₁ →
    ∃ N : ℕ, 1 ≤ N ∧ (N : ℝ) ≤ q' ∧ ((AuxResidueFamily : ℝ) / ε₁) ^ (2 * r) * ((κ : ℝ) * r) ^ AuxResidueFamily * T ^ windowProfileFamily2 ≤ N ∧
      (N : ℝ) * (AuxResidueFamily : ℝ) ^ r * ((κ : ℝ) * r) ^ AuxResidueFamily * T ^ 4 ≤ q' ∧
      (q₁ : ℝ) * (AuxResidueFamily : ℝ) ^ r * ((κ : ℝ) * r) ^ AuxResidueFamily * T ^ windowProfileFamily2 ≤ N ∧ ((AuxResidueFamily : ℝ) / ε₁) ^ r * T ^ windowProfileFamily2 ≤ q₁ := by
  refine ⟨(AuxResidueFamily : ℝ) + 1, by have : (0 : ℝ) ≤ AuxResidueFamily := Nat.cast_nonneg _; linarith, windowProfileFamily2 + 5, ?_⟩
  intro C hC c hc T ε₁ κ r q₁ q' hT hε hε' hr hκ hq₁ hq' hQSpec
  have hConstNonneg : (0 : ℝ) ≤ AuxResidueFamily := Nat.cast_nonneg _
  have hOneLeT : (1 : ℝ) ≤ T := by linarith
  have hOneLeC : (1 : ℝ) ≤ C := by linarith
  have hConstLeC : (AuxResidueFamily : ℝ) ≤ C := by linarith
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = max (AuxResidueFamily : ℝ) 1 := ⟨_, rfl⟩
  have hD1 : (1 : ℝ) ≤ D := hD ▸ le_max_right _ _
  have hDLeC : D ≤ C := hD ▸ max_le hConstLeC hOneLeC
  have hLeD : (AuxResidueFamily : ℝ) ≤ D := hD ▸ le_max_left _ _
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = (κ : ℝ) * r := ⟨_, rfl⟩
  have hOneLeKappaReal : (1 : ℝ) ≤ κ := by exact_mod_cast hκ
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hA1 : (1 : ℝ) ≤ A := hA ▸ one_le_mul_of_one_le_of_one_le hOneLeKappaReal hr1
  have hOneLeQOneReal : (1 : ℝ) ≤ q₁ := by exact_mod_cast hq₁
  rw [Nat.cast_mul, ← hA] at hq'
  rw [← hA]
  have hOneLeCDivEps : (1 : ℝ) ≤ C / ε₁ := by rw [le_div_iff₀ hε]; linarith
  have hOneLeTPowC : (1 : ℝ) ≤ T ^ c := one_le_pow₀ hOneLeT
  have hTPowLe9 : T ^ windowProfileFamily2 ≤ T ^ c := pow_le_pow_right₀ hOneLeT (by omega)
  have hRatioPowLe : ((AuxResidueFamily : ℝ) / ε₁) ^ r ≤ (C / ε₁) ^ (2 * r) :=
    (pow_le_pow_left₀ (div_nonneg hConstNonneg hε.le) (div_le_div_of_nonneg_right hConstLeC hε.le) r).trans
      (pow_le_pow_right₀ hOneLeCDivEps (by omega))
  have hRatioPowLeQOne : ((AuxResidueFamily : ℝ) / ε₁) ^ (2 * r) ≤ q₁ :=
    calc ((AuxResidueFamily : ℝ) / ε₁) ^ (2 * r) ≤ (C / ε₁) ^ (2 * r) :=
          pow_le_pow_left₀ (div_nonneg hConstNonneg hε.le) (div_le_div_of_nonneg_right hConstLeC hε.le) _
      _ ≤ (C / ε₁) ^ (2 * r) * T ^ c := le_mul_of_one_le_right (by positivity) hOneLeTPowC
      _ ≤ q₁ := hQSpec
  have hOneLeDPowR : (1 : ℝ) ≤ D ^ r := one_le_pow₀ hD1
  have hOneLeAPow : (1 : ℝ) ≤ A ^ AuxResidueFamily := one_le_pow₀ hA1
  have hOneLeTPow9 : (1 : ℝ) ≤ T ^ windowProfileFamily2 := one_le_pow₀ hOneLeT
  have hOneLeTFourth : (1 : ℝ) ≤ T ^ 4 := one_le_pow₀ hOneLeT
  have hPowLeD : (AuxResidueFamily : ℝ) ^ r ≤ D ^ r := pow_le_pow_left₀ hConstNonneg hLeD r
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = (q₁ : ℝ) * D ^ r * A ^ AuxResidueFamily * T ^ windowProfileFamily2 := ⟨_, rfl⟩
  have hX1 : (1 : ℝ) ≤ X := hX ▸ one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hOneLeQOneReal hOneLeDPowR) hOneLeAPow) hOneLeTPow9
  have hXNonneg : (0 : ℝ) ≤ X := by linarith
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = ⌈X⌉₊ + 1 := ⟨_, rfl⟩
  refine ⟨N, by omega, ?_⟩
  have hNX : X ≤ (N : ℝ) := by rw [hN]; push_cast; linarith [Nat.le_ceil X]
  have hNLeThreeX : (N : ℝ) ≤ 3 * X := by rw [hN]; push_cast; linarith [Nat.ceil_lt_add_one hXNonneg]
  obtain ⟨F, hF⟩ : ∃ F : ℝ, F = D ^ r * A ^ AuxResidueFamily * T ^ 4 := ⟨_, rfl⟩
  have hOneLeF : (1 : ℝ) ≤ F := hF ▸ one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hOneLeDPowR hOneLeAPow) hOneLeTFourth
  have hThreeXFLeQPrime : 3 * X * F ≤ q' := by
    have e1 : 3 * X * F = q₁ * (D ^ r * D ^ r) * (A ^ AuxResidueFamily * A ^ AuxResidueFamily) * (3 * (T ^ windowProfileFamily2 * T ^ 4)) := by
      rw [hX, hF]; ring
    have hDPowProductLe : D ^ r * D ^ r ≤ C ^ (2 * r) := by
      rw [← pow_add, two_mul]; exact pow_le_pow_left₀ (by linarith) hDLeC _
    have hAPowProductLe : A ^ AuxResidueFamily * A ^ AuxResidueFamily ≤ A ^ (2 * C) := by
      rw [← pow_add, ← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_le hA1
      push_cast; linarith
    have hThreeTPowProductLe : 3 * (T ^ windowProfileFamily2 * T ^ 4) ≤ T ^ (2 * c) := by
      rw [← pow_add]
      calc 3 * T ^ (windowProfileFamily2 + 4) ≤ T * T ^ (windowProfileFamily2 + 4) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = T ^ (windowProfileFamily2 + 5) := by ring
        _ ≤ T ^ (2 * c) := pow_le_pow_right₀ hOneLeT (by omega)
    have hQOneNonneg : (0 : ℝ) ≤ q₁ := by linarith
    have hANonneg : (0 : ℝ) ≤ A := by linarith
    rw [e1]
    refine le_trans ?_ hq'
    refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hDPowProductLe hQOneNonneg) hAPowProductLe (by positivity)
      (by positivity)) hThreeTPowProductLe (by positivity)
      (mul_nonneg (by positivity) (Real.rpow_nonneg hANonneg _))
  have hAPowNonneg : (0 : ℝ) ≤ A ^ AuxResidueFamily := by linarith
  have hTPowNonneg5 : (0 : ℝ) ≤ T ^ windowProfileFamily2 := by linarith
  have hTFourthNonneg : (0 : ℝ) ≤ T ^ 4 := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · calc (N : ℝ) ≤ 3 * X := hNLeThreeX
      _ ≤ 3 * X * F := le_mul_of_one_le_right (by linarith) hOneLeF
      _ ≤ q' := hThreeXFLeQPrime
  · refine le_trans ?_ hNX
    rw [hX]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (hRatioPowLeQOne.trans (le_mul_of_one_le_right (by linarith) hOneLeDPowR)) hAPowNonneg) hTPowNonneg5
  · calc (N : ℝ) * (AuxResidueFamily : ℝ) ^ r * A ^ AuxResidueFamily * T ^ 4 = N * ((AuxResidueFamily : ℝ) ^ r * A ^ AuxResidueFamily * T ^ 4) := by ring
      _ ≤ 3 * X * F := by
          rw [hF]
          exact mul_le_mul hNLeThreeX (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hPowLeD hAPowNonneg)
            hTFourthNonneg) (by positivity) (by linarith)
      _ ≤ q' := hThreeXFLeQPrime
  · refine le_trans ?_ hNX
    rw [hX]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hPowLeD (by linarith)) hAPowNonneg) hTPowNonneg5
  · exact le_trans (mul_le_mul hRatioPowLe hTPowLe9 hTPowNonneg5 (by positivity)) hQSpec

end ZetaTheory.DefectVanishesOn.BandUpperComparison
