/- Reading edition
Combines bounds for factors, multipliers, cofactors and Bézout coefficients to control
every assigned variable and sharpen the estimates for selected coordinates.
-/

import P.ExplicitBounds.I.IntegralRelationsFromFactorizations
import P.ExplicitBounds.L.LogHouseAndAbsoluteNormArithmetic
import P.ExplicitBounds.A.ArithmeticEncodingAndHeightEstimates

section

noncomputable section

namespace ArithBounds.NumberFieldReduction2

open NumberField Module
open AuxiliaryTheory.CoordinateModels.PrimeFactorGroups (ex)

variable {F : Type} [Field F] [NumberField F]

private def heightError (F : Type) [Field F] [NumberField F] (r : ℕ) : ℝ :=
  ((bezoutConstant (finrank ℚ F) : ℝ) + (finrank ℚ F + 1) * (r : ℝ) ^ 4) * ArithmeticCore.HeightElimination.lD2 F

private theorem heightThreshold_mul_lD_eq (r : ℕ) :
    (heightThreshold3 (finrank ℚ F) r : ℝ) * ArithmeticCore.HeightElimination.lD2 F = 100 * heightError F r := by
  have h : (heightThreshold3 (finrank ℚ F) r : ℝ) =
      100 * ((bezoutConstant (finrank ℚ F) : ℝ) + (finrank ℚ F + 1) * (r : ℝ) ^ 4) := by
    simp only [heightThreshold3]
    push_cast
    ring
  rw [heightError, h, mul_assoc]

private theorem one_le_field_degree : (1 : ℝ) ≤ finrank ℚ F :=
  Nat.one_le_cast.mpr Module.finrank_pos

private theorem heightError_dominates_terms {r : ℕ} (hr : 2 ≤ r) :
    ArithmeticCore.HeightElimination.lD2 F ≤ heightError F r ∧ finrank ℚ F * ArithmeticCore.HeightElimination.lD2 F ≤ heightError F r ∧
      r * ArithmeticCore.HeightElimination.lD2 F ≤ heightError F r ∧
      r * finrank ℚ F * ArithmeticCore.HeightElimination.lD2 F ≤ heightError F r ∧
      (r : ℝ) ^ 4 * finrank ℚ F * ArithmeticCore.HeightElimination.lD2 F ≤ heightError F r ∧
      (r : ℝ) ^ 4 * ArithmeticCore.HeightElimination.lD2 F ≤ heightError F r ∧
      bezoutConstant (finrank ℚ F) * ArithmeticCore.HeightElimination.lD2 F ≤ heightError F r := by
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
  have hRLeFourthPow : (r : ℝ) ≤ (r : ℝ) ^ 4 := le_self_pow₀ hr1 (by norm_num)
  have h1 : (r : ℝ) * finrank ℚ F ≤ (r : ℝ) ^ 4 * finrank ℚ F :=
    mul_le_mul_of_nonneg_right hRLeFourthPow (by linarith)
  have h2 : (finrank ℚ F : ℝ) ≤ (r : ℝ) ^ 4 * finrank ℚ F :=
    le_mul_of_one_le_left (by linarith) (hr1.trans hRLeFourthPow)
  have key : ∀ c : ℝ, c ≤ (bezoutConstant (finrank ℚ F) : ℝ) + (finrank ℚ F + 1) * (r : ℝ) ^ 4 →
      c * ArithmeticCore.HeightElimination.lD2 F ≤ heightError F r :=
    fun c hc => mul_le_mul_of_nonneg_right hc (by linarith [one_le_lD F])
  have hAtomTight := key 1 (by linarith)
  rw [one_mul] at hAtomTight
  refine ⟨hAtomTight, key _ (by linarith), key _ (by linarith),
    key _ (by linarith), key _ (by linarith), key _ (by linarith), key _ (by linarith)⟩

private theorem one_le_ex {r : ℕ} (hr : 2 ≤ r) (j : Fin (r ^ 2 + 1)) : 1 ≤ ex r j := by
  unfold ex
  split_ifs with h
  · omega
  · have : (j : ℕ) ≠ 0 := fun h' => h (Fin.ext h')
    omega

private theorem logHouse_intCast_mul_le (n : ℤ) (y : 𝓞 F) :
    ArithmeticCore.HeightElimination.logHouse ((n : 𝓞 F) * y) ≤ ArithmeticCore.integerLogHeight n + ArithmeticCore.HeightElimination.logHouse y := by
  have := logHouse_mul_le (n : 𝓞 F) y
  rwa [logHouse_intCast] at this

private theorem factorization_logHouse_bounds {r : ℕ} (hr : 2 ≤ r) {u : Fin (r ^ 2 + 1) → 𝓞 F} {n : ℤ}
    {y : 𝓞 F} (h : factorizationBounds r u n y) :
    ArithmeticCore.HeightElimination.logHouse (∏ j, u j ^ ex r j) ≤ ArithmeticCore.HeightElimination.logHouse y + (r : ℝ) ^ 4 * ArithmeticCore.HeightElimination.lD2 F ∧
      ArithmeticCore.HeightElimination.logHouse (∏ j, u j ^ (ex r j - 1)) ≤ ArithmeticCore.HeightElimination.logHouse y + (r : ℝ) ^ 4 * ArithmeticCore.HeightElimination.lD2 F ∧
      ∀ j, ArithmeticCore.HeightElimination.logHouse (u j) ≤ ArithmeticCore.HeightElimination.logHouse y + (r : ℝ) ^ 4 * ArithmeticCore.HeightElimination.lD2 F := by
  refine ⟨h.2.1 _ fun _ => le_rfl, h.2.1 _ fun _ => Nat.sub_le _ _, fun j => ?_⟩
  have := h.2.1 (Pi.single j 1) fun i => by
    rcases eq_or_ne i j with rfl | hij
    · simpa using one_le_ex hr i
    · simp [hij]
  rwa [show ∏ i, u i ^ (Pi.single j 1 : Fin (r ^ 2 + 1) → ℕ) i = u j by
    simp [Pi.single_apply, pow_ite]] at this

private theorem balanced_product_logHouse_le {r : ℕ} {ζ α y : 𝓞 F} {s : ℤ}
    (h : balancingBounds r ζ α s y) (hy : y ≠ 0) :
    ArithmeticCore.HeightElimination.logHouse (y * ζ ^ r) ≤ ArithmeticCore.HeightElimination.logHouse y + r * ArithmeticCore.HeightElimination.lD2 F := by
  have : logNorm2 y / finrank ℚ F ≤ ArithmeticCore.HeightElimination.logHouse y := by
    rw [div_le_iff₀ (by linarith [one_le_field_degree (F := F)]), mul_comm]
    exact (logAbsNorm_bounds y hy).2
  exact h.2.1.trans (add_le_add_left this _)

section Construction3

variable {r : ℕ} {X : F} {R : IntegralRelationData F r}

private theorem abc_logHouse_bounds (hr : 2 ≤ r) (hR : R.AdmissibleBounds X) :
    ArithmeticCore.HeightElimination.logHouse R.a ≤ StatementData.ht X + 6 * heightError F r ∧
      ArithmeticCore.HeightElimination.logHouse (R.c - R.a) ≤ StatementData.ht X + 6 * heightError F r ∧
      ArithmeticCore.HeightElimination.logHouse R.c ≤ StatementData.ht X + 6 * heightError F r := by
  obtain ⟨hAtomTight, hDegLe, -⟩ := heightError_dominates_terms (F := F) hr
  have hd : (finrank ℚ F : ℝ) ≤ finrank ℚ F * ArithmeticCore.HeightElimination.lD2 F :=
    le_mul_of_one_le_right (by positivity) (one_le_lD F)
  have := one_le_lD F
  exact ⟨by linarith [hR.hDistLe6], by linarith [hR.scaleK], by linarith [hR.quarterMin]⟩

private theorem integer_factor_height_bounds (hr : 2 ≤ r) (hR : R.AdmissibleBounds X) :
    ArithmeticCore.integerLogHeight (R.haStep ^ r) ≤ heightError F r ∧ ArithmeticCore.integerLogHeight (R.hbStep ^ r) ≤ heightError F r ∧
      ArithmeticCore.integerLogHeight R.hAtom ≤ heightError F r ∧ ArithmeticCore.integerLogHeight R.nb ≤ heightError F r ∧
      ArithmeticCore.integerLogHeight R.hNormHeight2 ≤ heightError F r ∧ ArithmeticCore.integerLogHeight R.M₀ ≤ 2 * heightError F r := by
  obtain ⟨-, hDegLe, -, hScaleEstimate, hScaleComparison, -, hLast7⟩ := heightError_dominates_terms (F := F) hr
  obtain ⟨hna, hnb, hnc, hsa, hSizeB, hSizeC⟩ := R.hn
  have hIntLogBound (s : ℤ) (hs : s ≠ 0) (h : Real.log |(s : ℝ)| ≤ finrank ℚ F * ArithmeticCore.HeightElimination.lD2 F) :
      ArithmeticCore.integerLogHeight (s ^ r) ≤ heightError F r := by
    have := integerLogHeight_pow_le s r
    rw [integerLogHeight_eq_log_abs _ hs] at this
    linarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
  have hint (s : ℤ) (hs : s ≠ 0)
      (h : Real.log |(s : ℝ)| ≤ (r : ℝ) ^ 4 * finrank ℚ F * ArithmeticCore.HeightElimination.lD2 F) :
      ArithmeticCore.integerLogHeight s ≤ heightError F r := by
    rw [integerLogHeight_eq_log_abs _ hs]
    linarith
  refine ⟨hIntLogBound _ hsa hR.approxA.1, hIntLogBound _ hSizeB hR.hApprox5.1, hint _ hna hR.haStep.1, hint _ hnb hR.hbStep.1,
    hint _ hnc hR.sc.1, ?_⟩
  rw [integerLogHeight_eq_log_abs _ hSizeC]
  linarith [hR.logMZeroLe, hR.gcd]

private theorem multiplier_height_bounds (hr : 2 ≤ r) (hR : R.AdmissibleBounds X) :
    ArithmeticCore.integerLogHeight R.commonMultiplier ≤ 5 * heightError F r ∧ ArithmeticCore.integerLogHeight R.scale_transfer_props ≤ 7 * heightError F r := by
  obtain ⟨hHeightA, hHeightB, hHeightNa, hHeightNb, hHeightNc, hSixth2⟩ := integer_factor_height_bounds hr hR
  have h : ArithmeticCore.integerLogHeight R.commonMultiplier ≤ 5 * heightError F r := by
    unfold IntegralRelationData.commonMultiplier
    linarith [integerLogHeight_mul_le (R.haStep ^ r * R.hbStep ^ r * R.hAtom * R.nb) R.hNormHeight2,
      integerLogHeight_mul_le (R.haStep ^ r * R.hbStep ^ r * R.hAtom) R.nb, integerLogHeight_mul_le (R.haStep ^ r * R.hbStep ^ r) R.hAtom,
      integerLogHeight_mul_le (R.haStep ^ r) (R.hbStep ^ r)]
  refine ⟨h, ?_⟩
  unfold IntegralRelationData.scale_transfer_props
  linarith [integerLogHeight_mul_le R.M₀ R.commonMultiplier]

private theorem alpha_beta_logHouse_bounds (hr : 2 ≤ r) (hR : R.AdmissibleBounds X) :
    ArithmeticCore.HeightElimination.logHouse (relationAssignment R ArithmeticCore.HeightElimination.AuxVar2.unitA) ≤ StatementData.ht X / r + 4 * heightError F r ∧
      ArithmeticCore.HeightElimination.logHouse (relationAssignment R ArithmeticCore.HeightElimination.AuxVar2.unitB) ≤ StatementData.ht X / r + 4 * heightError F r := by
  obtain ⟨hla, hlb, -⟩ := abc_logHouse_bounds hr hR
  obtain ⟨hAtomTight, hDegLe, -⟩ := heightError_dominates_terms (F := F) hr
  have hTwoLeR : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hT : 0 ≤ heightError F r := by linarith [one_le_lD F]
  have hHeightEstimate (y : 𝓞 F) (hy : ArithmeticCore.HeightElimination.logHouse y ≤ StatementData.ht X + 6 * heightError F r) :
      ArithmeticCore.HeightElimination.logHouse y / r ≤ StatementData.ht X / r + 3 * heightError F r := by
    have h2 : 6 * heightError F r / r ≤ 3 * heightError F r := by
      rw [div_le_iff₀ (by linarith)]
      linarith [mul_le_mul_of_nonneg_left hTwoLeR hT]
    calc ArithmeticCore.HeightElimination.logHouse y / r ≤ (StatementData.ht X + 6 * heightError F r) / r :=
          div_le_div_of_nonneg_right hy (by linarith)
      _ = StatementData.ht X / r + 6 * heightError F r / r := add_div _ _ _
      _ ≤ StatementData.ht X / r + 3 * heightError F r := add_le_add_right h2 _
  constructor
  · calc ArithmeticCore.HeightElimination.logHouse R.α ≤ ArithmeticCore.HeightElimination.logHouse R.a / r + finrank ℚ F * ArithmeticCore.HeightElimination.lD2 F := hR.approxA.2.2
      _ ≤ StatementData.ht X / r + 3 * heightError F r + heightError F r := add_le_add (hHeightEstimate _ hla) hDegLe
      _ = StatementData.ht X / r + 4 * heightError F r := by ring
  · calc ArithmeticCore.HeightElimination.logHouse R.β ≤ ArithmeticCore.HeightElimination.logHouse (R.c - R.a) / r + finrank ℚ F * ArithmeticCore.HeightElimination.lD2 F := hR.hApprox5.2.2
      _ ≤ StatementData.ht X / r + 3 * heightError F r + heightError F r := add_le_add (hHeightEstimate _ hlb) hDegLe
      _ = StatementData.ht X / r + 4 * heightError F r := by ring

private theorem balanced_ab_logHouse_bounds (hr : 2 ≤ r) (hR : R.AdmissibleBounds X) :
    ArithmeticCore.HeightElimination.logHouse (R.a * R.ζ ^ r) ≤ StatementData.ht X + 7 * heightError F r ∧
      ArithmeticCore.HeightElimination.logHouse ((R.c - R.a) * R.ξ ^ r) ≤ StatementData.ht X + 7 * heightError F r := by
  obtain ⟨hla, hlb, -⟩ := abc_logHouse_bounds hr hR
  obtain ⟨-, -, hScaleBound, -⟩ := heightError_dominates_terms (F := F) hr
  exact ⟨by linarith [balanced_product_logHouse_le hR.approxA hR.ha],
    by linarith [balanced_product_logHouse_le hR.hApprox5 hR.hb]⟩

private theorem scaled_ab_product_logHouse_bounds (hr : 2 ≤ r) (hR : R.AdmissibleBounds X) :
    ArithmeticCore.HeightElimination.logHouse (relationAssignment R ArithmeticCore.HeightElimination.AuxVar2.prodA) ≤ StatementData.ht X + 18 * heightError F r ∧
      ArithmeticCore.HeightElimination.logHouse (relationAssignment R ArithmeticCore.HeightElimination.AuxVar2.prodB) ≤ StatementData.ht X + 18 * heightError F r := by
  obtain ⟨hHeightA, hHeightB, hHeightNa, hHeightNb, hHeightNc, -⟩ := integer_factor_height_bounds hr hR
  obtain ⟨-, hMuBound2⟩ := multiplier_height_bounds hr hR
  obtain ⟨hUpperU, hDual2⟩ := balanced_ab_logHouse_bounds hr hR
  constructor
  · have e : relationAssignment R ArithmeticCore.HeightElimination.AuxVar2.prodA =
        ((R.scale_transfer_props * (R.hbStep ^ r * R.nb * R.hNormHeight2 * R.hAtom) : ℤ) : 𝓞 F) * (R.a * R.ζ ^ r) := by
      change (R.scale_transfer_props : 𝓞 F) * R.factorProductA * R.scaledCofactorA = _
      unfold IntegralRelationData.scaledCofactorA IntegralRelationData.factorProductA
      push_cast
      linear_combination (-((R.scale_transfer_props : 𝓞 F) * R.ζ ^ r * (R.hbStep : 𝓞 F) ^ r * R.nb * R.hNormHeight2)) * R.hFactorEq2
    rw [e]
    linarith [logHouse_intCast_mul_le (R.scale_transfer_props * (R.hbStep ^ r * R.nb * R.hNormHeight2 * R.hAtom)) (R.a * R.ζ ^ r),
      integerLogHeight_mul_le R.scale_transfer_props (R.hbStep ^ r * R.nb * R.hNormHeight2 * R.hAtom),
      integerLogHeight_mul_le (R.hbStep ^ r * R.nb * R.hNormHeight2) R.hAtom,
      integerLogHeight_mul_le (R.hbStep ^ r * R.nb) R.hNormHeight2, integerLogHeight_mul_le (R.hbStep ^ r) R.nb]
  · have e : relationAssignment R ArithmeticCore.HeightElimination.AuxVar2.prodB =
        ((R.scale_transfer_props * (R.haStep ^ r * R.hAtom * R.hNormHeight2 * R.nb) : ℤ) : 𝓞 F) * ((R.c - R.a) * R.ξ ^ r) := by
      change (R.scale_transfer_props : 𝓞 F) * R.factorProductB * R.scaledCofactorB = _
      unfold IntegralRelationData.scaledCofactorB IntegralRelationData.factorProductB
      push_cast
      linear_combination (-((R.scale_transfer_props : 𝓞 F) * R.ξ ^ r * (R.haStep : 𝓞 F) ^ r * R.hAtom * R.hNormHeight2)) * R.hIdentity5
    rw [e]
    linarith [logHouse_intCast_mul_le (R.scale_transfer_props * (R.haStep ^ r * R.hAtom * R.hNormHeight2 * R.nb)) ((R.c - R.a) * R.ξ ^ r),
      integerLogHeight_mul_le R.scale_transfer_props (R.haStep ^ r * R.hAtom * R.hNormHeight2 * R.nb),
      integerLogHeight_mul_le (R.haStep ^ r * R.hAtom * R.hNormHeight2) R.nb,
      integerLogHeight_mul_le (R.haStep ^ r * R.hAtom) R.hNormHeight2, integerLogHeight_mul_le (R.haStep ^ r) R.hAtom]

private theorem assigned_abcm_logHouse_bounds (hr : 2 ≤ r) (hR : R.AdmissibleBounds X) :
    ArithmeticCore.HeightElimination.logHouse (relationAssignment R ArithmeticCore.HeightElimination.AuxVar2.a) ≤ StatementData.ht X + 18 * heightError F r ∧
      ArithmeticCore.HeightElimination.logHouse (relationAssignment R ArithmeticCore.HeightElimination.AuxVar2.b) ≤ StatementData.ht X + 18 * heightError F r ∧
      ArithmeticCore.HeightElimination.logHouse (relationAssignment R ArithmeticCore.HeightElimination.AuxVar2.c) ≤ StatementData.ht X + 18 * heightError F r ∧
      ArithmeticCore.HeightElimination.logHouse (relationAssignment R ArithmeticCore.HeightElimination.AuxVar2.m) ≤ 14 * heightError F r := by
  obtain ⟨hla, hlb, hlc⟩ := abc_logHouse_bounds hr hR
  obtain ⟨hFirstHeightBound, hMuBound2⟩ := multiplier_height_bounds hr hR
  have h (y : 𝓞 F) (hy : ArithmeticCore.HeightElimination.logHouse y ≤ StatementData.ht X + 6 * heightError F r) :
      ArithmeticCore.HeightElimination.logHouse ((R.scale_transfer_props : 𝓞 F) * (R.commonMultiplier : 𝓞 F) * y) ≤
        StatementData.ht X + 18 * heightError F r := by
    rw [← Int.cast_mul]
    linarith [logHouse_intCast_mul_le (R.scale_transfer_props * R.commonMultiplier) y, integerLogHeight_mul_le R.scale_transfer_props R.commonMultiplier]
  refine ⟨h _ hla, h _ hlb, h _ hlc, ?_⟩
  change ArithmeticCore.HeightElimination.logHouse ((R.scale_transfer_props : 𝓞 F) ^ 2) ≤ _
  rw [← Int.cast_pow, logHouse_intCast]
  have := integerLogHeight_pow_le R.scale_transfer_props 2
  norm_num at this
  linarith

private theorem scaled_cofactor_logHouse_bounds (hr : 2 ≤ r) (hR : R.AdmissibleBounds X) :
    ArithmeticCore.HeightElimination.logHouse R.scaledCofactorA ≤ finrank ℚ F * StatementData.ht X + 11 * (finrank ℚ F * heightError F r) ∧
      ArithmeticCore.HeightElimination.logHouse R.scaledCofactorB ≤ finrank ℚ F * StatementData.ht X + 11 * (finrank ℚ F * heightError F r) ∧
      ArithmeticCore.HeightElimination.logHouse R.scaledCofactorC ≤ finrank ℚ F * StatementData.ht X + 12 * (finrank ℚ F * heightError F r) := by
  obtain ⟨hAtomTight, -, -, -, -, hRankPowLe, -⟩ := heightError_dominates_terms (F := F) hr
  obtain ⟨hHeightA, hHeightB, hHeightNa, hHeightNb, hHeightNc, -⟩ := integer_factor_height_bounds hr hR
  obtain ⟨hla, hlb, hlc⟩ := abc_logHouse_bounds hr hR
  obtain ⟨hUpperU, hDual2⟩ := balanced_ab_logHouse_bounds hr hR
  obtain ⟨hU, -⟩ := factorization_logHouse_bounds hr hR.haStep
  obtain ⟨hV, -⟩ := factorization_logHouse_bounds hr hR.hbStep
  obtain ⟨hW, -⟩ := factorization_logHouse_bounds hr hR.sc
  obtain ⟨hna, hnb, hnc, -⟩ := R.hn
  have hd := one_le_field_degree (F := F)
  have hFinrankSubOneNonneg : (0 : ℝ) ≤ finrank ℚ F - 1 := by linarith
  have hCardLe : heightError F r ≤ finrank ℚ F * heightError F r :=
    le_mul_of_one_le_left (by linarith [one_le_lD F]) hd
  have hProdANeZero : ∏ j, R.ua j ^ ex r j ≠ 0 :=
    left_ne_zero_of_mul (R.hFactorEq2 ▸ mul_ne_zero (Int.cast_ne_zero.mpr hna) hR.ha)
  have hV0 : ∏ j, R.ub j ^ ex r j ≠ 0 :=
    left_ne_zero_of_mul (R.hIdentity5 ▸ mul_ne_zero (Int.cast_ne_zero.mpr hnb) hR.hb)
  have hProdCNeZero : ∏ j, R.hHeight5 j ^ ex r j ≠ 0 :=
    left_ne_zero_of_mul (R.hCoeffEq7 ▸ mul_ne_zero (Int.cast_ne_zero.mpr hnc) R.hc)
  have la₂ : ArithmeticCore.HeightElimination.logHouse (R.ζ ^ r * R.a₂) ≤
      finrank ℚ F * StatementData.ht X + 8 * (finrank ℚ F * heightError F r) := by
    have := logHouse_le_of_mul (R.ζ ^ r * R.a₂) _ hProdANeZero
    rw [show R.ζ ^ r * R.a₂ * ∏ j, R.ua j ^ ex r j = (R.hAtom : 𝓞 F) * (R.a * R.ζ ^ r) by
      linear_combination (-(R.ζ ^ r)) * R.hFactorEq2] at this
    linarith [logHouse_intCast_mul_le R.hAtom (R.a * R.ζ ^ r),
      mul_le_mul_of_nonneg_left (hU.trans (by linarith : _ ≤ StatementData.ht X + 7 * heightError F r)) hFinrankSubOneNonneg]
  have lb₂ : ArithmeticCore.HeightElimination.logHouse (R.ξ ^ r * R.b₂) ≤
      finrank ℚ F * StatementData.ht X + 8 * (finrank ℚ F * heightError F r) := by
    have := logHouse_le_of_mul (R.ξ ^ r * R.b₂) _ hV0
    rw [show R.ξ ^ r * R.b₂ * ∏ j, R.ub j ^ ex r j = (R.nb : 𝓞 F) * ((R.c - R.a) * R.ξ ^ r) by
      linear_combination (-(R.ξ ^ r)) * R.hIdentity5] at this
    linarith [logHouse_intCast_mul_le R.nb ((R.c - R.a) * R.ξ ^ r),
      mul_le_mul_of_nonneg_left (hV.trans (by linarith : _ ≤ StatementData.ht X + 7 * heightError F r)) hFinrankSubOneNonneg]
  have hHeightLe5 : ArithmeticCore.HeightElimination.logHouse R.c₂ ≤ finrank ℚ F * StatementData.ht X + 8 * (finrank ℚ F * heightError F r) := by
    have := logHouse_le_of_mul R.c₂ _ hProdCNeZero
    rw [show R.c₂ * ∏ j, R.hHeight5 j ^ ex r j = (R.hNormHeight2 : 𝓞 F) * R.c by rw [R.hCoeffEq7, mul_comm]] at this
    linarith [logHouse_intCast_mul_le R.hNormHeight2 R.c, one_le_lD F,
      mul_le_mul_of_nonneg_left (hW.trans (by linarith : _ ≤ StatementData.ht X + 7 * heightError F r)) hFinrankSubOneNonneg]
  refine ⟨?_, ?_, ?_⟩
  · rw [show R.scaledCofactorA = ((R.hbStep ^ r * R.nb * R.hNormHeight2 : ℤ) : 𝓞 F) * (R.ζ ^ r * R.a₂) by
      unfold IntegralRelationData.scaledCofactorA; push_cast; ring]
    linarith [logHouse_intCast_mul_le (R.hbStep ^ r * R.nb * R.hNormHeight2) (R.ζ ^ r * R.a₂),
      integerLogHeight_mul_le (R.hbStep ^ r * R.nb) R.hNormHeight2, integerLogHeight_mul_le (R.hbStep ^ r) R.nb]
  · rw [show R.scaledCofactorB = ((R.haStep ^ r * R.hAtom * R.hNormHeight2 : ℤ) : 𝓞 F) * (R.ξ ^ r * R.b₂) by
      unfold IntegralRelationData.scaledCofactorB; push_cast; ring]
    linarith [logHouse_intCast_mul_le (R.haStep ^ r * R.hAtom * R.hNormHeight2) (R.ξ ^ r * R.b₂),
      integerLogHeight_mul_le (R.haStep ^ r * R.hAtom) R.hNormHeight2, integerLogHeight_mul_le (R.haStep ^ r) R.hAtom]
  · rw [show R.scaledCofactorC = ((R.haStep ^ r * R.hbStep ^ r * R.hAtom * R.nb : ℤ) : 𝓞 F) * R.c₂ by
      unfold IntegralRelationData.scaledCofactorC; push_cast; ring]
    linarith [logHouse_intCast_mul_le (R.haStep ^ r * R.hbStep ^ r * R.hAtom * R.nb) R.c₂,
      integerLogHeight_mul_le (R.haStep ^ r * R.hbStep ^ r * R.hAtom) R.nb, integerLogHeight_mul_le (R.haStep ^ r * R.hbStep ^ r) R.hAtom,
      integerLogHeight_mul_le (R.haStep ^ r) (R.hbStep ^ r)]

private theorem bezout_coefficient_logHouse_bounds (hr : 2 ≤ r) (hR : R.AdmissibleBounds X) :
    ArithmeticCore.HeightElimination.logHouse R.t₀ ≤ 2 * (finrank ℚ F * StatementData.ht X) + 11 * (finrank ℚ F * heightError F r) ∧
      ArithmeticCore.HeightElimination.logHouse (R.s₀ + R.t₀) ≤
        2 * (finrank ℚ F * StatementData.ht X) + 12 * (finrank ℚ F * heightError F r) := by
  obtain ⟨hAtomTight, hDegLe, -, -, -, -, hLast7⟩ := heightError_dominates_terms (F := F) hr
  obtain ⟨-, -, -, -, -, hSixth2⟩ := integer_factor_height_bounds hr hR
  obtain ⟨hla, -, hlc⟩ := abc_logHouse_bounds hr hR
  have hd := one_le_field_degree (F := F)
  have hCardLe : heightError F r ≤ finrank ℚ F * heightError F r :=
    le_mul_of_one_le_left (by linarith [one_le_lD F]) hd
  have hc := mul_le_mul_of_nonneg_left hR.quarterMin (by linarith : (0 : ℝ) ≤ finrank ℚ F)
  have hc0 := mul_nonneg (by linarith : (0 : ℝ) ≤ finrank ℚ F) (logHouse_nonneg R.c)
  have ls₀ : ArithmeticCore.HeightElimination.logHouse R.s₀ ≤ finrank ℚ F * StatementData.ht X + 2 * (finrank ℚ F * heightError F r) := by
    linarith [hR.heightSZeroLe]
  have hUpperBound4 : ArithmeticCore.HeightElimination.logHouse R.t₀ ≤
      2 * (finrank ℚ F * StatementData.ht X) + 11 * (finrank ℚ F * heightError F r) := by
    have := logHouse_le_of_mul R.t₀ R.c R.hc
    rw [show R.t₀ * R.c = (R.M₀ : 𝓞 F) + -(R.s₀ * R.a) by linear_combination R.hBezout3] at this
    have hsum := logHouse_add_le (R.M₀ : 𝓞 F) (-(R.s₀ * R.a))
    rw [logHouse_intCast, logHouse_neg] at hsum
    linarith [max_le_add_of_nonneg (integerLogHeight_nonneg2 R.M₀) (logHouse_nonneg (R.s₀ * R.a)),
      logHouse_mul_le R.s₀ R.a, mul_le_mul_of_nonneg_left hlc (by linarith : (0 : ℝ) ≤ finrank ℚ F - 1),
      one_le_lD F]
  have hmax : max (ArithmeticCore.HeightElimination.logHouse R.s₀) (ArithmeticCore.HeightElimination.logHouse R.t₀) ≤
      2 * (finrank ℚ F * StatementData.ht X) + 11 * (finrank ℚ F * heightError F r) :=
    max_le (by linarith [one_le_lD F]) hUpperBound4
  exact ⟨hUpperBound4, by linarith [logHouse_add_le R.s₀ R.t₀, one_le_lD F]⟩

private theorem assignment_logHouse_le (hr : 2 ≤ r) (hR : R.AdmissibleBounds X)
    (hPowLe : 100 * heightError F r ≤ StatementData.ht X) (x : ArithmeticCore.HeightElimination.AuxVar2 r) :
    ArithmeticCore.HeightElimination.logHouse (relationAssignment R x) ≤ 10 * finrank ℚ F * StatementData.ht X := by
  obtain ⟨hAtomTight, -, -, -, -, hRankPowLe, -⟩ := heightError_dominates_terms (F := F) hr
  obtain ⟨hla, hlb, hlc⟩ := abc_logHouse_bounds hr hR
  obtain ⟨idxMap, hSecondR⟩ := scaled_ab_product_logHouse_bounds hr hR
  obtain ⟨la, lb, lc, lm⟩ := assigned_abcm_logHouse_bounds hr hR
  obtain ⟨la₁, lb₁, hThirdR⟩ := scaled_cofactor_logHouse_bounds hr hR
  obtain ⟨hUpperBound4, hSecondHeightBound⟩ := bezout_coefficient_logHouse_bounds hr hR
  obtain ⟨-, ga, ua⟩ := factorization_logHouse_bounds hr hR.haStep
  obtain ⟨-, gb, ub⟩ := factorization_logHouse_bounds hr hR.hbStep
  obtain ⟨-, gc, hHeight5⟩ := factorization_logHouse_bounds hr hR.sc
  have hd := one_le_field_degree (F := F)
  have hL := one_le_lD F
  have hT : 0 ≤ heightError F r := by linarith
  have hH : 0 ≤ StatementData.ht X := by linarith
  have hCardLe : heightError F r ≤ finrank ℚ F * heightError F r := le_mul_of_one_le_left hT hd
  have hHeightLeRankMul : StatementData.ht X ≤ finrank ℚ F * StatementData.ht X := le_mul_of_one_le_left hH hd
  have hRankLe : 100 * (finrank ℚ F * heightError F r) ≤ finrank ℚ F * StatementData.ht X := by
    linarith [mul_le_mul_of_nonneg_left hPowLe (by linarith : (0 : ℝ) ≤ finrank ℚ F)]
  obtain ⟨lα, hBetaCard⟩ : ArithmeticCore.HeightElimination.logHouse (relationAssignment R ArithmeticCore.HeightElimination.AuxVar2.unitA) ≤ StatementData.ht X + 4 * heightError F r ∧
      ArithmeticCore.HeightElimination.logHouse (relationAssignment R ArithmeticCore.HeightElimination.AuxVar2.unitB) ≤ StatementData.ht X + 4 * heightError F r := by
    have hHeightDivLe : StatementData.ht X / r ≤ StatementData.ht X :=
      div_le_self hH (by exact_mod_cast (by omega : 1 ≤ r))
    obtain ⟨lα, hBetaCard⟩ := alpha_beta_logHouse_bounds hr hR
    exact ⟨lα.trans (add_le_add_left hHeightDivLe _), hBetaCard.trans (add_le_add_left hHeightDivLe _)⟩
  rcases x with i | i | ⟨v, j⟩
  · fin_cases i
    · exact lα.trans (by linarith)
    · exact hBetaCard.trans (by linarith)
    · exact idxMap.trans (by linarith)
    · exact hSecondR.trans (by linarith)
    · exact la.trans (by linarith)
    · exact lb.trans (by linarith)
    · exact lc.trans (by linarith)
    · exact lm.trans (by linarith)
    · exact hUpperBound4.trans (by linarith)
    · exact hSecondHeightBound.trans (by linarith)
    · change ArithmeticCore.HeightElimination.logHouse R.reducedFactorProduct ≤ _
      unfold IntegralRelationData.reducedFactorProduct
      linarith [logHouse_mul_le ((∏ j, R.ua j ^ (ex r j - 1)) * ∏ j, R.ub j ^ (ex r j - 1))
          (∏ j, R.hHeight5 j ^ (ex r j - 1)),
        logHouse_mul_le (∏ j, R.ua j ^ (ex r j - 1)) (∏ j, R.ub j ^ (ex r j - 1))]
  · fin_cases i
    · change ArithmeticCore.HeightElimination.logHouse (R.t₀ * R.scaledCofactorB * R.scaledCofactorC) ≤ _
      linarith [logHouse_mul_le (R.t₀ * R.scaledCofactorB) R.scaledCofactorC, logHouse_mul_le R.t₀ R.scaledCofactorB]
    · change ArithmeticCore.HeightElimination.logHouse ((R.s₀ + R.t₀) * R.scaledCofactorA * R.scaledCofactorC) ≤ _
      linarith [logHouse_mul_le ((R.s₀ + R.t₀) * R.scaledCofactorA) R.scaledCofactorC,
        logHouse_mul_le (R.s₀ + R.t₀) R.scaledCofactorA]
    · change ArithmeticCore.HeightElimination.logHouse (R.t₀ * R.scaledCofactorB * R.scaledCofactorA -
        (R.s₀ + R.t₀) * R.scaledCofactorA * R.scaledCofactorB) ≤ _
      have hsub := logHouse_add_le (R.t₀ * R.scaledCofactorB * R.scaledCofactorA)
        (-((R.s₀ + R.t₀) * R.scaledCofactorA * R.scaledCofactorB))
      rw [logHouse_neg, ← sub_eq_add_neg] at hsub
      have hmax : max (ArithmeticCore.HeightElimination.logHouse (R.t₀ * R.scaledCofactorB * R.scaledCofactorA))
          (ArithmeticCore.HeightElimination.logHouse ((R.s₀ + R.t₀) * R.scaledCofactorA * R.scaledCofactorB)) ≤
          4 * (finrank ℚ F * StatementData.ht X) + 34 * (finrank ℚ F * heightError F r) :=
        max_le
          (by linarith [logHouse_mul_le (R.t₀ * R.scaledCofactorB) R.scaledCofactorA, logHouse_mul_le R.t₀ R.scaledCofactorB])
          (by linarith [logHouse_mul_le ((R.s₀ + R.t₀) * R.scaledCofactorA) R.scaledCofactorB,
            logHouse_mul_le (R.s₀ + R.t₀) R.scaledCofactorA])
      linarith
  · fin_cases v
    · exact (ua j).trans (by linarith)
    · exact (ub j).trans (by linarith)
    · exact (hHeight5 j).trans (by linarith)

end Construction3

theorem assignment_logHouse_bounds {F : Type} [Field F] [NumberField F] (r : ℕ) (hr : 2 ≤ r) (X : F)
    (R : IntegralRelationData F r) (hR : R.AdmissibleBounds X)
    (hPowLe : (heightThreshold3 (finrank ℚ F) r : ℝ) * ArithmeticCore.HeightElimination.lD2 F ≤ StatementData.ht X) :
    (∀ x, ArithmeticCore.HeightElimination.logHouse (relationAssignment R x) ≤ 10 * finrank ℚ F * StatementData.ht X) ∧
      (∀ x ∈ ({ArithmeticCore.HeightElimination.AuxVar2.prodA, ArithmeticCore.HeightElimination.AuxVar2.prodB, ArithmeticCore.HeightElimination.AuxVar2.a, ArithmeticCore.HeightElimination.AuxVar2.b, ArithmeticCore.HeightElimination.AuxVar2.c} :
          Set (ArithmeticCore.HeightElimination.AuxVar2 r)),
        ArithmeticCore.HeightElimination.logHouse (relationAssignment R x) ≤ StatementData.ht X + heightThreshold3 (finrank ℚ F) r * ArithmeticCore.HeightElimination.lD2 F) ∧
      (ArithmeticCore.HeightElimination.logHouse (relationAssignment R ArithmeticCore.HeightElimination.AuxVar2.unitA) ≤
          StatementData.ht X / r + heightThreshold3 (finrank ℚ F) r * ArithmeticCore.HeightElimination.lD2 F ∧
        ArithmeticCore.HeightElimination.logHouse (relationAssignment R ArithmeticCore.HeightElimination.AuxVar2.unitB) ≤
          StatementData.ht X / r + heightThreshold3 (finrank ℚ F) r * ArithmeticCore.HeightElimination.lD2 F) ∧
      ArithmeticCore.HeightElimination.logHouse (relationAssignment R ArithmeticCore.HeightElimination.AuxVar2.m) ≤ heightThreshold3 (finrank ℚ F) r * ArithmeticCore.HeightElimination.lD2 F := by
  rw [heightThreshold_mul_lD_eq] at hPowLe ⊢
  obtain ⟨idxMap, hSecondR⟩ := scaled_ab_product_logHouse_bounds hr hR
  obtain ⟨la, lb, lc, lm⟩ := assigned_abcm_logHouse_bounds hr hR
  have hT : 0 ≤ heightError F r := by
    linarith [(heightError_dominates_terms (F := F) hr).1, one_le_lD F]
  refine ⟨assignment_logHouse_le hr hR hPowLe, fun x hx => ?_, ?_, by linarith⟩
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> linarith
  · have h4 : 4 * heightError F r ≤ 100 * heightError F r := by linarith
    obtain ⟨lα, hBetaCard⟩ := alpha_beta_logHouse_bounds hr hR
    exact ⟨lα.trans (add_le_add_right h4 _), hBetaCard.trans (add_le_add_right h4 _)⟩

end ArithBounds.NumberFieldReduction2
