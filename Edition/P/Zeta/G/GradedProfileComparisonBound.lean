/- Reading edition
Combines band approximants and the main approximation hypothesis to obtain a uniform
shifted comparison bound for stacked graded profiles at admissible moduli.
-/

module

public import P.Zeta.B.BandProfileApproximationStructures
public import P.Zeta.S.ScaleParameterHypotheses
public import P.Zeta.P.ProfileFamilyScaleConditions
public import P.Zeta.B.BandApproximantAssembly
public import P.Zeta.S.ShiftedProfileStageDefinitions
public import P.Zeta.M.MainApproximationStatement
public import P.Zeta.A.ActionComparisonCalculus
public import P.Zeta.A.AuxiliaryModuliAndVanishingWeights
public import P.Zeta.A.AuxiliaryModulusComparison
public import P.Zeta.T.ThreeNodeStackApproximation

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.DefectVanishesOn.GradedProfileComparison

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.MatrixExpBound

open Classical

theorem graded_piece_map_le {r : ℕ} {C δ o Θ A s : ℝ} (h1r : 1 ≤ r) (hCLower5 : 1 ≤ C) (hDeltaLower3 : 0 ≤ δ) (hONonneg : 0 ≤ o)
    (hThetaLarge2 : 100 ≤ Θ) (hs : 0 ≤ s) :
    (10 * r : ℝ)⁻¹ * ((C * r * δ + C * r ^ 2 * o + Θ ^ (-(A + 1))) * s + 2 * (Θ ^ (-(A + 1)) * s)) + 2 * 0 ≤
      (C * δ + C * r ^ 2 * o + Θ ^ (-A)) * s := by
  have hThetaPos : (0 : ℝ) < Θ := lt_of_lt_of_le (by norm_num) hThetaLarge2
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast h1r
  have hA : Θ ^ (-(A + 1)) ≤ Θ ^ (-A) / 100 := by
    rw [show -(A + 1) = -A + -1 by ring, Real.rpow_add hThetaPos, Real.rpow_neg_one, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (by norm_num) hThetaLarge2) (Real.rpow_pos_of_pos hThetaPos _).le
  have hThetaPowNonneg : 0 ≤ Θ ^ (-(A + 1)) := (Real.rpow_pos_of_pos hThetaPos _).le
  have hp : 0 ≤ Θ ^ (-A) := (Real.rpow_pos_of_pos hThetaPos _).le
  have hInvTenRNonneg : 0 ≤ (10 * r : ℝ)⁻¹ := by positivity
  have hInvTenMulLe : (10 * r : ℝ)⁻¹ ≤ 1 / 10 := by
    rw [one_div]; exact inv_anti₀ (by norm_num) (by nlinarith)
  have hInvTenRMulDeltaLe : (10 * r : ℝ)⁻¹ * (C * r * δ) ≤ C * δ := by
    have : (10 * r : ℝ)⁻¹ * (C * r * δ) = C * δ / 10 := by field_simp
    rw [this]
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ C) hDeltaLower3]
  have hInvTenRMulOLe : (10 * r : ℝ)⁻¹ * (C * r ^ 2 * o) ≤ C * r ^ 2 * o := by
    have hp2 : 0 ≤ C * r ^ 2 * o := by positivity
    nlinarith
  have hInvTenRMulThetaLe : (10 * r : ℝ)⁻¹ * (3 * Θ ^ (-(A + 1))) ≤ Θ ^ (-A) := by nlinarith
  have e1 : (10 * r : ℝ)⁻¹ * ((C * r * δ + C * r ^ 2 * o + Θ ^ (-(A + 1))) * s + 2 * (Θ ^ (-(A + 1)) * s)) +
      2 * 0 = ((10 * r : ℝ)⁻¹ * (C * r * δ) + (10 * r : ℝ)⁻¹ * (C * r ^ 2 * o) +
        (10 * r : ℝ)⁻¹ * (3 * Θ ^ (-(A + 1)))) * s := by ring
  rw [e1]
  exact mul_le_mul_of_nonneg_right (by linarith) hs

theorem graded_profile_comparison_bound (hH : BandApproximantExists) (hT : ZetaTheory.BlockIndex3.MainApproximation) : ∃ threshold3 : ℕ, ∀ ce : ℕ, threshold3 ≤ ce → ∃ C₀ : ℝ,
    ∀ C : ℝ, C₀ ≤ C → ∀ A : ℝ, ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : Setup2) (sc : InfiniteDepthScaling) (h η : ℝ) (m r : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
      (g : σ₀ → ℤ → ℕ) (q q' : ℕ) [NeZero q] [NeZero q'] (modulus5 : ℕ) (D R o ε U δ : ℝ),
    ProfileFamilyConstruction.ProfileScaleHypotheses ce c B x sc h → BandScaleBounds c Θ sc h η (Fintype.card (σ₀ × Fin (r + 1))) → 1 ≤ r → r ≤ m →
    (m : ℝ) ≤ sc.n → HasBandSupport η m g → 0 < η → η ≤ 1 / 10000 → (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ q → Real.log q ≤ Θ →
    sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ q' →
    C * r ^ 2 * (R + Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)) * Real.log q) * Real.log sc.T) * (2 / 5 * h) ≤ modulus5 →
    (modulus5 : ℝ) ≤ 2 / 5 * h * Θ ^ C →
    0 ≤ ε → ε ≤ 1 → 0 ≤ D → D ≤ h * sc.T → 1 ≤ R → Nonempty σ₀ → 0 ≤ o → o ≤ sc.T ^ (-(6 / 10 : ℝ)) → 0 ≤ δ → sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    PrimePowerApproximation.isAdmissible2 sc →
    ∀ S : BandExpansionData w sc h η σ₀ g q D R o ε (3 * sc.n * Real.log sc.Y) U δ,
    ∀ (Q₀ : ℕ) [NeZero Q₀], (q' : ℝ) * sc.T ^ 10 ≤ Q₀ → 3 * sc.n * Real.log sc.Y ≤ Real.log Q₀ →
      Real.log Q₀ ≤ U - C * sc.n - c * Real.log sc.T + 5 * Real.log sc.T →
    ∀ J₀ : ∀ α : σ₀ × Fin (r + 1), w.VanishingWeights sc Q₀ ((weightedBandProfile r (g α.1) α.2).toBoundedStep h η),
      Le (liftAdd (Q := fun _ : σ₀ × Fin (r + 1) => Q₀) (q := fun _ => q'))
        (StructuralData.stack fun α => (J₀ α).toRationalApproximantFamily.toStructuralData)
        (normalizedBandFamily r S.st.y q' (Real.toNNReal (2 / 5 * h)) modulus5)
        ((C * δ + C * r ^ 2 * o + Θ ^ (-A)) * Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)))) := by
  obtain ⟨ceFirst, hP0⟩ := ThreeNodeApproximation.exists_moduli_and_vanishing_weights hH
  obtain ⟨ceSecond, hExistsConst⟩ := ThreeNodeApproximation.auxiliary_modulus_comparison hH hT
  obtain ⟨ceAux, hId⟩ := ThreeNodeApproximation.exists_three_node_stack_approx hH hT
  refine ⟨max ceFirst (max ceSecond ceAux), fun ce hce => ?_⟩
  have hCeFirstLe : ceFirst ≤ ce := le_trans (le_max_left _ _) hce
  have hCeSecondLe : ceSecond ≤ ce := le_trans ((le_max_left _ _).trans (le_max_right _ _)) hce
  have hCeThirdLe : ceAux ≤ ce := le_trans ((le_max_right _ _).trans (le_max_right _ _)) hce
  obtain ⟨C1, hP0⟩ := hP0 ce hCeFirstLe
  obtain ⟨cSecond, hExistsConst⟩ := hExistsConst ce hCeSecondLe
  refine ⟨max C1 (max cSecond 1), fun C hC A => ?_⟩
  have hCOneLeC : C1 ≤ C := le_trans (le_max_left _ _) hC
  have hCTwoLeC : cSecond ≤ C := le_trans ((le_max_left _ _).trans (le_max_right _ _)) hC
  have hCLower5 : (1 : ℝ) ≤ C := le_trans ((le_max_right _ _).trans (le_max_right _ _)) hC
  obtain ⟨c1, hP0⟩ := hP0 C hCOneLeC
  obtain ⟨c2, hExistsConst⟩ := hExistsConst C hCTwoLeC (A + 1)
  obtain ⟨cId, hId⟩ := hId ce hCeThirdLe (A + 1)
  refine ⟨max c1 (max c2 (max cId 3000)), fun c hc => ?_⟩
  have hc1 : c1 ≤ c := le_trans (le_max_left _ _) hc
  have hcTwoLe : c2 ≤ c := le_trans ((le_max_left _ _).trans (le_max_right _ _)) hc
  have hc3 : cId ≤ c := le_trans (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)) hc
  have hThreeThousandLeC : 3000 ≤ c := le_trans (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)) hc
  intro Θ B x w sc h η m r σ₀ _ _ g q q' _ _ modulus5 D R o ε U δ hProdCompat hEnergy h1r hrm hmn hSize hEta hEtaLe hParamBound hlq hq'
    hEncodedGe hEncodedLe2 hε0 hkAux4 hD0 hD1 hR1 hNonzero hONonneg hOBound4 hDeltaLower3 hUnitNondegenerate hScaledSum4 hTRange S Q₀ _ hQZeroSize2 hQAux9 hQSpec4 J₀
  obtain ⟨Q₁, hQOne, hQOneAux, hQOneProp, hQOneCond, hQOneSpec, hQOneFinal, ⟨J⟩⟩ := hP0 c hc1 Θ B x w sc h η m r σ₀ g q q' U hProdCompat
    hEnergy h1r hrm hmn hSize hlq hq' hUnitNondegenerate hScaledSum4 hTRange Q₀ hQZeroSize2 hQAux9 hQSpec4
  have hOneLeT : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.hundred_le_T
  have hTPos : (0 : ℝ) < sc.T := lt_of_lt_of_le (by norm_num) sc.hundred_le_T
  have hTLeH : sc.T ≤ h := le_trans (le_self_pow₀ hOneLeT (by omega)) hProdCompat.hPowLeH
  have hHPos : 0 < h := lt_of_lt_of_le hTPos hTLeH
  have hHLeG : h ≤ sc.G := by
    have hOneLeHT : (1 : ℝ) ≤ h * sc.T := by nlinarith
    calc h ≤ h * sc.T := le_mul_of_one_le_right hHPos.le hOneLeT
      _ ≤ (h * sc.T) ^ c := le_self_pow₀ hOneLeHT (by omega)
      _ ≤ sc.G := hProdCompat.scaleCondition
  have hGPos : 0 < sc.G := lt_of_lt_of_le hHPos hHLeG
  set R' : ℕ := ⌈2 / 5 * h * sc.G ^ 2⌉₊ with hRPrimeDef2
  have hLowerLeRPrime : 2 / 5 * h * sc.G ^ 2 ≤ R' := Nat.le_ceil _
  have hRPrimeLeGPowFour : (R' : ℝ) ≤ sc.G ^ 4 := by
    have h1 := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 2 / 5 * h * sc.G ^ 2 by positivity)
    have hHundredLeG : (100 : ℝ) ≤ sc.G := le_trans sc.hundred_le_T (hTLeH.trans hHLeG)
    have h2 : h * sc.G ^ 2 ≤ sc.G ^ 3 := by
      calc h * sc.G ^ 2 ≤ sc.G * sc.G ^ 2 := mul_le_mul_of_nonneg_right hHLeG (by positivity)
        _ = sc.G ^ 3 := by ring
    have h3 : 2 * sc.G ^ 3 ≤ sc.G ^ 4 := by
      calc 2 * sc.G ^ 3 ≤ sc.G * sc.G ^ 3 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = sc.G ^ 4 := by ring
    have h4 : (1 : ℝ) ≤ sc.G ^ 3 := one_le_pow₀ (by linarith)
    nlinarith
  have hQZeroLower2 : sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ Q₀ :=
    hq'.trans (le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ hOneLeT)) hQZeroSize2)
  have hle := hExistsConst c hcTwoLe Θ B x w sc h η m r σ₀ g q q' modulus5 D R o ε U δ hProdCompat hEnergy h1r hrm hmn hSize hEta hEtaLe hParamBound hlq
    hq' hEncodedGe hEncodedLe2 hε0 hkAux4 hD0 hD1 hR1 hNonzero hONonneg hOBound4 hDeltaLower3 hUnitNondegenerate hScaledSum4 hTRange S Q₀ Q₁ hQZeroSize2 hQOneAux hQOneProp hQOneCond hQOneSpec
    hQOneFinal J R' hLowerLeRPrime hRPrimeLeGPowFour
  have hIdApply := hId c hc3 Θ B x w sc h η m r σ₀ g hProdCompat hEnergy h1r hrm hmn hSize hTRange hNonzero Q₁ Q₀ hQOneProp hQOneFinal
    hQZeroLower2 J J₀ R' hLowerLeRPrime hRPrimeLeGPowFour
  have h1 := le_of_close_left hle hIdApply
  have h2 := le_smul h1 (10 * r : ℝ≥0)⁻¹
  have hr0 : (10 * r : ℝ≥0) ≠ 0 := by
    have : (1 : ℝ≥0) ≤ r := by exact_mod_cast h1r
    positivity
  have h3 : ControlledApprox (((StructuralData.stack fun α => (J₀ α).toRationalApproximantFamily.toStructuralData).smul (10 * r : ℝ≥0)).smul (10 * r : ℝ≥0)⁻¹)
      (StructuralData.stack fun α => (J₀ α).toRationalApproximantFamily.toStructuralData) 0 := by
    intro X hX
    show dist ((10 * r : ℝ≥0)⁻¹ • ((10 * r : ℝ≥0) • _)) _ ≤ 0
    rw [smul_smul, inv_mul_cancel₀ hr0, one_smul, dist_self]
  have h4 := le_of_close_left h2 h3
  refine le_mono_error2 h4 ?_
  have hinv : (((10 * r : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) = (10 * r : ℝ)⁻¹ := by push_cast; ring
  rw [hinv]
  exact graded_piece_map_le h1r hCLower5 hDeltaLower3 hONonneg hEnergy.ge (Real.sqrt_nonneg _)

end ZetaTheory.DefectVanishesOn.GradedProfileComparison
