/- Reading edition
Collects elementary power estimates for natural numbers and monotonicity facts for
iterates of admissible growth functions, used to prove that a forward step stays below the
next growth function.
-/

import P.Arithmetic.D.DegreeOnePeriodHeightReduction
import P.NumberFields.Q.QuotientHeightStepProof

noncomputable section
namespace ArithmeticCore.UniformExplicitBoundsForm
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField Module ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses ArithmeticCore.UniformSelection.WittPolynomialInputs
open HeightElimination
open ArithmeticCore.NumberFields ArithmeticCore.NumberFields.PeriodBounds
open StatementData (ht)
open ArithmeticCore.V.QuotientAndDeterminantSizeBounds (specialize WeightedCopyFamily hasSmallHomogeneousRelation GridBoundary ExceptionalFamily QuotientRepresentation)
open Fintype (card)

open ArithmeticCore.NumberFields.PeriodBounds.ExplicitInequalities2.QuotientHeightStep ArithmeticCore.V.QuotientAndDeterminantSizeBounds.HeightEstimates2 in
theorem cut_out_in_weight_proof : degreeOneHeightFromPresentation := by
  intro scale denominator γ σ ν ζ φ _ _ _ _ _ 𝒜 I n k e k' K B B' N den cof num δ C H r ρ ρ' hpres
    hInduction3 hMain13 hSumBound27 hRhoSpec2 hquot hB' hBB' hKeLe hkk' hNSqLeKSq hCOneLe2 hCardLe23 hShiftBound3 hRhoPos hRhoIneq hRhoLePrime hRhoBound11
  classical
  have house := ArithmeticCore.V.QuotientAndDeterminantSizeBounds.period_height_bounds
  intro F _ _ J c t ϑ a b hTotalBound2 hI hc hTMul hComparisonStep hD hRoot5 hβ hfin hinf horder
  have hs1 : 1 ≤ logDegreeDiscScale B' F := ((scale F).2 B').1
  have hfE : fieldConstant2 F ≤ logDegreeDiscScale B' F := by
    rw [← (scale F).1]; exact ((scale F).2 1).2.2 _ hB'
  have hsB : logDegreeDiscScale B F ≤ logDegreeDiscScale B' F := ((scale F).2 B).2.2 _ hBB'
  have hJNonneg : 0 < J := by
    by_contra h
    have : ρ * J ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hRhoPos.le (not_lt.mp h)
    linarith only [this, hTotalBound2, hs1]
  have hRhoMulJLeJ : ρ * J ≤ J := mul_le_of_le_one_left hJNonneg.le hRhoIneq
  have hJ1 : 1 ≤ J := by linarith only [hRhoMulJLeJ, hTotalBound2, hs1]
  have hFBound4 : fieldConstant2 F ≤ ρ * J := hfE.trans hTotalBound2
  have hCostLeJ : fieldConstant2 F ≤ J := hFBound4.trans hRhoMulJLeJ
  have hdNonneg : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have inj := IsFractionRing.injective (𝓞 F) F
  have hkReal : (0 : ℝ) < k' := by exact_mod_cast (show 0 < k' by omega)
  have hCardLe2 : (card γ : ℝ) + 2 ≤ k' := by exact_mod_cast hCardLe23
  have hNReal : (N : ℝ) ≤ k' := by exact_mod_cast hNSqLeKSq
  have hRhoLe5 : ρ ≤ ρ' := by
    have : (0 : ℝ) ≤ (card γ + 1) * ρ := by positivity
    nlinarith only [hRhoLePrime, this]
  have hInvLeHalf : 1 / (k' : ℝ) ≤ δ / 2 := by
    rw [div_le_div_iff₀ hkReal two_pos]
    nlinarith only [hShiftBound3]
  obtain ⟨hz, hBetaScaleLeH⟩ := hquot F J c t ϑ hJ1 (fun g => (hc g).trans hRhoMulJLeJ) hTMul hComparisonStep
  have hBetaAux6 : ∀ f, evalCoeffPoly c t ϑ (𝒜.β f) / evalParamsVars c t 𝒜.D ≠ 0 ∧
      ht (evalCoeffPoly c t ϑ (𝒜.β f) / evalParamsVars c t 𝒜.D) ≤ H * J :=
    fun f => ⟨div_ne_zero (hβ f) hD, hBetaScaleLeH f⟩
  obtain ⟨hMem8, hInvLogMulLe, hDenomSpec, hDenomLe, hyc⟩ := denominator F γ Finset.univ c
  obtain ⟨mt, hInvLogMulLe2, hMtAux, hDenominatorBound, hDenom2⟩ := denominator F (σ ⊕ ν) Finset.univ t
  have hSc : ∑ g ∈ Finset.univ, ht (c g) ≤ card γ * (ρ * J) :=
    calc ∑ g ∈ Finset.univ, ht (c g) ≤ ∑ _g : γ, ρ * J := Finset.sum_le_sum fun g _ => hc g
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hSt : ∑ l ∈ Finset.univ, ht (t l) ≤ card (σ ⊕ ν) * (C * J) :=
    calc ∑ l ∈ Finset.univ, ht (t l) ≤ ∑ _l : σ ⊕ ν, C * J := Finset.sum_le_sum fun l _ => hTMul l
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hB3 : ∑ g ∈ Finset.univ, ht (c g) + 2 * fieldConstant2 F ≤ ρ' * J := by
    have := mul_le_mul_of_nonneg_right hRhoLePrime hJNonneg.le
    nlinarith only [hSc, hFBound4, this]
  have hBounded2_2 : ∑ g ∈ Finset.univ, ht (c g) + 2 * fieldConstant2 F ≤ k' * J := by
    have h1 := mul_le_mul_of_nonneg_right hCardLe2 hJNonneg.le
    have h2 : (card γ : ℝ) * (ρ * J) ≤ card γ * J :=
      mul_le_mul_of_nonneg_left hRhoMulJLeJ (Nat.cast_nonneg _)
    nlinarith only [hSc, hCostLeJ, h1, h2]
  have hSumLe2 : ∑ l ∈ Finset.univ, ht (t l) + 2 * fieldConstant2 F ≤ k' * J := by
    have := mul_le_mul_of_nonneg_right hCOneLe2 hJNonneg.le
    nlinarith only [hSt, hCostLeJ, this]
  obtain ⟨nn, ww, auxiliaryData, gg, U, M, μ, upperBound, heightBound, hNormEq, hyg, hNuLe, hNuPrime, hU, hMuLeHi, hMBound, hRewrite, hMuDivPos, hS0, hAuxiliaryCompatibility,
      hnorm⟩ :=
    hSumBound27 F J (fun f i => evalCoeffPoly c t ϑ (𝒜.z f i) / evalParamsVars c t 𝒜.D)
      (fun f => evalCoeffPoly c t ϑ (𝒜.β f) / evalParamsVars c t 𝒜.D) a b hCostLeJ hz hBetaAux6 hfin hinf
  obtain ⟨nonzeroIndex, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hS0
  have hBaseAux : ∀ x : 𝓞 F, 0 ≤ logHouse x := fun x => ((house F).2 x 0).2.2.2.1
  have hUpperBoundNonneg : 0 ≤ upperBound := (hBaseAux _).trans (hNormEq nonzeroIndex true).2.1
  let x : GridBoundary (σ ⊕ ν) φ → 𝓞 F := Sum.elim (fun o => o.elim mt hInvLogMulLe2)
    (Sum.elim (fun q => if q.2 = 2 then auxiliaryData q.1 else if q.2 = 3 then gg q.1
        else nn q.1 (decide (q.2 = 1)))
      (fun j => if j = 0 then U else M))
  let w' : ExceptionalFamily ζ φ → 𝓞 F := fun o => o.elim μ fun q => ww q.1 q.2.1 q.2.2
  let traceOrthogonalCenter : GridBoundary (σ ⊕ ν) φ ⊕ ExceptionalFamily ζ φ → 𝓞 F := Sum.elim x w'
  let c' : Option γ → 𝓞 F := fun o => o.elim hMem8 hInvLogMulLe
  let τ : GridBoundary (σ ⊕ ν) φ ⊕ ExceptionalFamily ζ φ → ℝ := Sum.elim
    (Sum.elim (fun _ => (k' : ℝ))
      (Sum.elim (fun q => if q.2 = 2 then heightBound / J else if q.2 = 3 then (k' : ℝ) else upperBound / J)
        (fun j => if j = 0 then (k' : ℝ) else logHouse M / J)))
    (fun o => o.elim (k' : ℝ) fun _ => upperBound / J)
  have hxd : ∀ f s, x (GridBoundary.boundaryFactor f s) = nn f s := by intro f s; cases s <;> rfl
  have hx2 : ∀ f, x (.inr (.inl (f, 2))) = auxiliaryData f := fun f => rfl
  have hx3 : ∀ f, x (.inr (.inl (f, 3))) = gg f := fun f => rfl
  have hP := (hpres F (fun o => algebraMap (𝓞 F) F (c' o))
    (fun v => algebraMap (𝓞 F) F (x v))).2 c t ϑ
    (fun g => (hyc g (Finset.mem_univ _)).1) (fun l => (hDenom2 l (Finset.mem_univ _)).1) hRoot5
  dsimp only at hP
  obtain ⟨hPLeft, -, hPRight⟩ := hP
  have hScale := fun j s => sections_of_period_bounds (n * k) (fun v => algebraMap (𝓞 F) F (x v))
    (evalParamsVars c t 𝒜.D) (fun f => evalCoeffPoly c t ϑ (𝒜.β f)) hD hβ j s
  have hS : ∑ f, algebraMap (𝓞 F) F (x (.inr (.inl (f, 2)))) *
      algebraMap (𝓞 F) F (x (GridBoundary.boundaryFactor f true)) ^ (n * k) /
        (evalCoeffPoly c t ϑ (𝒜.β f) / evalParamsVars c t 𝒜.D) =
      ∑ f, (auxiliaryData f : F) * nn f true ^ (n * k) / (evalCoeffPoly c t ϑ (𝒜.β f) / evalParamsVars c t 𝒜.D) := by
    simp only [hx2, hxd]
    try rfl
  have hWeightedSum : ∑ f, algebraMap (𝓞 F) F (x (.inr (.inl (f, 3)))) *
      algebraMap (𝓞 F) F (x (GridBoundary.boundaryFactor f false)) ^ (n * k) /
        (evalCoeffPoly c t ϑ (𝒜.β f) / evalParamsVars c t 𝒜.D) =
      ∑ f, (gg f : F) * nn f false ^ (n * k) / (evalCoeffPoly c t ϑ (𝒜.β f) / evalParamsVars c t 𝒜.D) := by
    simp only [hx3, hxd]
    try rfl
  have hProdBound : ∏ f, evalCoeffPoly c t ϑ (𝒜.β f) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun f _ => hβ f
  have hMapNeZero : ∀ {u : 𝓞 F}, u ≠ 0 → algebraMap (𝓞 F) F u ≠ 0 :=
    fun hu h => hu (inj (by rw [h, map_zero]))
  have hunit : IsUnit (evalParamsVars (fun o => algebraMap (𝓞 F) F (c' o))
      (fun v => algebraMap (𝓞 F) F (x v)) den) := by
    refine hPLeft.mpr ⟨?_, ?_, isUnit_iff_ne_zero.mpr hD, fun f => isUnit_iff_ne_zero.mpr (hβ f),
      ?_, ?_, ?_⟩
    · exact isUnit_iff_ne_zero.mpr (hMapNeZero hDenomSpec)
    · exact isUnit_iff_ne_zero.mpr (hMapNeZero hMtAux)
    · intro f s
      rw [hxd]
      exact isUnit_iff_ne_zero.mpr (hMapNeZero (hNormEq f s).1)
    · intro j
      fin_cases j
      · exact isUnit_iff_ne_zero.mpr (hMapNeZero hU)
      · exact isUnit_iff_ne_zero.mpr (hMapNeZero hMBound)
    · rw [hScale, hS]
      exact isUnit_iff_ne_zero.mpr (mul_ne_zero hProdBound hS0)
  have hden : algebraMap (𝓞 F) F (evalParamsVars c' x den) =
      evalParamsVars (fun o => algebraMap (𝓞 F) F (c' o)) (fun v => algebraMap (𝓞 F) F (x v)) den :=
    coe_eval_params_and_vars _ _ _
  have hrel := (hPRight hunit (fun l => algebraMap (𝓞 F) F (w' l))).mpr ⟨fun f s i => by
      change evalParamsVars c t 𝒜.D * algebraMap (𝓞 F) F (ww f s i) = _
      have hw : algebraMap (𝓞 F) F (ww f s i) = algebraMap (𝓞 F) F (nn f s) *
          (evalCoeffPoly c t ϑ (𝒜.z f i) / evalParamsVars c t 𝒜.D) := ((hNormEq f s).2.2 i).1
      rw [hxd, hw]
      field_simp, by
      rw [hScale, hScale, hS, hWeightedSum]
      change algebraMap (𝓞 F) F M * _ = algebraMap (𝓞 F) F U * (_ + algebraMap (𝓞 F) F μ * _)
      linear_combination (∏ f, evalCoeffPoly c t ϑ (𝒜.β f)) * hAuxiliaryCompatibility⟩
  have hNJLe : (N : ℝ) * J ≤ k' * J := mul_le_mul_of_nonneg_right hNReal hJNonneg.le
  have hPoint4 : IntegralPresentationData den num k' B ρ' J c' traceOrthogonalCenter τ hMem8 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact hsB.trans (hTotalBound2.trans (mul_le_mul_of_nonneg_right hRhoLe5 hJNonneg.le))
    · intro o
      cases o with
      | none => exact hDenomLe.trans hB3
      | some g => exact (hyc g (Finset.mem_univ _)).2.trans hB3
    · rintro ((o | ⟨f, j⟩ | j) | o)
      · cases o with
        | none => exact ⟨hDenominatorBound.trans hSumLe2, le_rfl⟩
        | some l => exact ⟨(hDenom2 l (Finset.mem_univ _)).2.trans hSumLe2, le_rfl⟩
      · fin_cases j
        · refine ⟨?_, ?_⟩
          · change logHouse (nn f false) ≤ upperBound / J * J
            rw [div_mul_cancel₀ _ hJNonneg.ne']; exact (hNormEq f false).2.1
          · change upperBound / J ≤ k'
            rw [div_le_iff₀ hJNonneg]; exact hNuLe.trans hNJLe
        · refine ⟨?_, ?_⟩
          · change logHouse (nn f true) ≤ upperBound / J * J
            rw [div_mul_cancel₀ _ hJNonneg.ne']; exact (hNormEq f true).2.1
          · change upperBound / J ≤ k'
            rw [div_le_iff₀ hJNonneg]; exact hNuLe.trans hNJLe
        · refine ⟨?_, ?_⟩
          · change logHouse (auxiliaryData f) ≤ heightBound / J * J
            rw [div_mul_cancel₀ _ hJNonneg.ne']; exact (hyg f).1
          · change heightBound / J ≤ k'
            rw [div_le_iff₀ hJNonneg]; exact hNuPrime.trans hNJLe
        · refine ⟨?_, le_rfl⟩
          change logHouse (gg f) ≤ k' * J
          exact (hyg f).2.trans hNJLe
      · fin_cases j
        · refine ⟨?_, le_rfl⟩
          change logHouse U ≤ k' * J
          exact hMuLeHi.trans hNJLe
        · refine ⟨?_, ?_⟩
          · change logHouse M ≤ logHouse M / J * J
            rw [div_mul_cancel₀ _ hJNonneg.ne']
          · change logHouse M / J ≤ k'
            rw [div_le_iff₀ hJNonneg]
            exact (hRewrite.trans (mul_le_mul_of_nonneg_left hCostLeJ (Nat.cast_nonneg N))).trans hNJLe
      · cases o with
        | none =>
          refine ⟨?_, le_rfl⟩
          change logHouse μ ≤ k' * J
          exact hMuDivPos.trans hNJLe
        | some q =>
          obtain ⟨f, s, i⟩ := q
          refine ⟨?_, ?_⟩
          · change logHouse (ww f s i) ≤ upperBound / J * J
            rw [div_mul_cancel₀ _ hJNonneg.ne']; exact ((hNormEq f s).2.2 i).2
          · change upperBound / J ≤ k'
            rw [div_le_iff₀ hJNonneg]; exact hNuLe.trans hNJLe
    · intro h0
      have hAtZero : evalParamsVars c' x den = 0 := h0
      exact hunit.ne_zero (by rw [← hden, hAtZero, map_zero])
    · intro l
      change evalParamsVars c' x den * w' l = evalParamsVars c' x (num l)
      apply inj
      rw [map_mul, hden, coe_eval_params_and_vars]
      exact hrel l
    · exact ⟨hDenomSpec, (log_norm_le_log_house hMem8).trans (hDenomLe.trans hBounded2_2)⟩
  have hHeightSumNonneg : 0 ≤ logHouse M / J + heightBound / J + ((n * k : ℕ) : ℝ) * (upperBound / J) := by
    have := hBaseAux M
    have := (hBaseAux _).trans (hyg nonzeroIndex).1
    positivity
  have hLogNorm : (logHouse M / J + heightBound / J + ((n * k : ℕ) : ℝ) * (upperBound / J) + 1 / k') * J ≤
      logNorm2 (traceOrthogonalCenter (.inl (.inr (.inr 0)))) := by
    change _ ≤ logNorm2 U
    have expand : (logHouse M / J + heightBound / J + ((n * k : ℕ) : ℝ) * (upperBound / J) + 1 / k') * J =
        logHouse M + (heightBound + ((n * k : ℕ) : ℝ) * upperBound) + 1 / k' * J := by
      field_simp
      ring
    rw [expand]
    have reduction_main2 : δ * J ≤
        negLogPlaceSum (fun f => evalCoeffPoly c t ϑ (𝒜.β f) / evalParamsVars c t 𝒜.D) a b / finrank ℚ F := by
      rw [le_div_iff₀ hdNonneg]; linarith only [horder]
    have h_a : (N : ℝ) * fieldConstant2 F ≤ N * (ρ * J) :=
      mul_le_mul_of_nonneg_left hFBound4 (Nat.cast_nonneg N)
    have h_c : 4 * (N : ℝ) * ρ * J ≤ δ * J := mul_le_mul_of_nonneg_right hRhoBound11 hJNonneg.le
    have h_e : 1 / (k' : ℝ) * J ≤ δ / 2 * J := mul_le_mul_of_nonneg_right hInvLeHalf hJNonneg.le
    nlinarith only [hnorm, reduction_main2, hRewrite, h_a, h_c, h_e]
  have hFrameCond : ∀ (p : ℕ) [Fact p.Prime] (s : 𝓞 F →+* ResidueClosureWittVectors p), k' < p → IsUnit (s hMem8) →
      WeightedCopyFamily p _ n (specialize (s ∘ c') den) (fun l => specialize (s ∘ c') (num l)) GridBoundary.coordIndex4
        (.inr (.inr 0)) τ (logHouse M / J + heightBound / J + ((n * k : ℕ) : ℝ) * (upperBound / J)) e k' := by
    intro p _ s hp hsN
    have hu : s hMem8 * ↑hsN.unit⁻¹ = 1 := hsN.mul_val_inv
    have hPreserved := vanishes_on_ideal_of_reduction hI hMem8 hInvLogMulLe (fun g => (hyc g (Finset.mem_univ _)).1) s _ hu
    have himp := hInduction3 p (by omega) _ hPreserved
    have hNormalizedCoords : ∀ g, (s ∘ c') (some g) = (s ∘ c') none * (↑hsN.unit⁻¹ * s (hInvLogMulLe g)) := fun g => by
      change s (hInvLogMulLe g) = s hMem8 * (↑hsN.unit⁻¹ * s (hInvLogMulLe g))
      rw [← mul_assoc, hu, one_mul]
    have hτ : ∀ f, τ (.inl (GridBoundary.boundaryFactor f true)) ≤ upperBound / J ∧
        τ (.inl (.inr (.inl (f, 2)))) ≤ heightBound / J ∧ ∀ i, τ (.inr (some (f, true, i))) ≤ upperBound / J :=
      fun f => ⟨le_of_eq rfl, le_of_eq rfl, fun i => le_of_eq rfl⟩
    exact hMain13 ⟨nonzeroIndex⟩ p (s ∘ c') _ hNormalizedCoords himp τ (upperBound / J) (heightBound / J) (div_nonneg hUpperBoundNonneg hJNonneg.le) hτ k' hKeLe
  have hEvalEq6 := hRhoSpec2 F J _ c' traceOrthogonalCenter τ hMem8 hPoint4 hHeightSumNonneg hLogNorm hFrameCond
  exact bounded_relation_of_homogeneous house _ mt hMtAux (fun l => hInvLogMulLe2 (.inl l)) (fun l => t (.inl l)) rfl
    (fun l => rfl) (fun l => (hDenom2 (.inl l) (Finset.mem_univ _)).1) hEvalEq6

end ArithmeticCore.UniformExplicitBoundsForm

end

namespace ArithmeticCore.UniformExplicitBoundsForm
open ArithmeticCore.V.FourPointHypotheses

section BasicProperties
variable {M x y i j : ℕ}

private theorem add_le_pow_max_succ3 (hM : 2 ≤ M) (hx : x ≤ M ^ i) (hy : y ≤ M ^ j) :
    x + y ≤ M ^ (max i j + 1) := by
  have h1 : M ^ i ≤ M ^ max i j := Nat.pow_le_pow_right (by omega) (le_max_left _ _)
  have h2 : M ^ j ≤ M ^ max i j := Nat.pow_le_pow_right (by omega) (le_max_right _ _)
  have h3 : 2 * M ^ max i j ≤ M ^ max i j * M := by
    rw [mul_comm]; exact Nat.mul_le_mul_left _ hM
  rw [pow_succ]
  omega

private theorem mul_le_pow_add_of_le_pow3 (hx : x ≤ M ^ i) (hy : y ≤ M ^ j) : x * y ≤ M ^ (i + j) :=
  (pow_add M i j).symm ▸ Nat.mul_le_mul hx hy

private theorem pow_le_pow_mul_of_le (hx : x ≤ M ^ i) (j : ℕ) : x ^ j ≤ M ^ (i * j) :=
  (pow_mul M i j).symm ▸ Nat.pow_le_pow_left hx j

end BasicProperties

section OrderedLevels
variable {a s : ℕ} {G : ℕ → ℕ}

private theorem le_growth_of_le_pow2 (hG : IsGrowthFunction a G) {b x E : ℕ} (hE : E ≤ 100) (hx : x ≤ (a + b + 2) ^ E) :
    x ≤ G b := by
  have hHundredLeSq : 100 ≤ (a + 10) ^ 2 := by
    have := Nat.pow_le_pow_left (show 10 ≤ a + 10 by omega) 2
    norm_num at this ⊢
    exact this
  calc x ≤ (a + b + 2) ^ E := hx
    _ ≤ (a + b + 2) ^ ((a + 10) ^ 2) := Nat.pow_le_pow_right (by omega) (hE.trans hHundredLeSq)
    _ ≤ G b := hG.2 b

private theorem le_iterate_succ_of_le_pow (hG : IsGrowthFunction a G) {x E : ℕ} (i : ℕ) (hE : E ≤ 100)
    (hx : x ≤ (a + G^[i] s + 2) ^ E) : x ≤ G^[i + 1] s := by
  rw [Function.iterate_succ_apply']
  exact le_growth_of_le_pow2 hG hE hx

private theorem monotone_growth_iterate (hG : IsGrowthFunction a G) : Monotone fun i => G^[i] s := by
  refine monotone_nat_of_le_succ fun i => le_iterate_succ_of_le_pow hG i (E := 1) (by norm_num) ?_
  rw [pow_one]
  omega

private theorem growth_le_iterate_succ_of_le_iterate2 (hG : IsGrowthFunction a G) {x i : ℕ} (hx : x ≤ G^[i] s) : G x ≤ G^[i + 1] s := by
  rw [Function.iterate_succ_apply']
  exact hG.1 hx

private theorem le_shifted_iterate_pow_one_of_le_iterate2 {x i : ℕ} (hx : x ≤ G^[i] s) : x ≤ (a + G^[i] s + 2) ^ 1 := by
  rw [pow_one]; omega

private theorem succ_le_shifted_iterate {x i : ℕ} (hx : x ≤ G^[i] s) : x + 1 ≤ (a + G^[i] s + 2) ^ 1 := by
  rw [pow_one]; omega

private theorem le_shifted_iterate_pow_one_of_le_param2 {x i : ℕ} (hx : x ≤ a) : x ≤ (a + G^[i] s + 2) ^ 1 := by
  rw [pow_one]; omega

private theorem four_le_shifted_iterate_sq {x i : ℕ} (hx : x ≤ 4) : x ≤ (a + G^[i] s + 2) ^ 2 := by
  have := Nat.pow_le_pow_left (show 2 ≤ a + G^[i] s + 2 by omega) 2
  norm_num at this
  omega

private theorem eight_le_shifted_iterate_cube {i : ℕ} : 8 ≤ (a + G^[i] s + 2) ^ 3 := by
  have := Nat.pow_le_pow_left (show 2 ≤ a + G^[i] s + 2 by omega) 3
  norm_num at this
  exact this

end OrderedLevels

theorem forward_step_growth_bound : degreeOneForwardGrowthBound := by
  intro a G G' hS s n k c N hn hk hc hN
  have hG : IsGrowthFunction a G := hS.1
  have mono := monotone_growth_iterate (s := s) hG
  have hs0 : s ≤ G^[0] s := le_rfl
  have hkReal : k ≤ G^[0] s := hk
  have hsBound2 : s + a ≤ G^[1] s :=
    le_iterate_succ_of_le_pow hG 0 (by norm_num) (add_le_pow_max_succ3 (by omega) (le_shifted_iterate_pow_one_of_le_iterate2 hs0) (le_shifted_iterate_pow_one_of_le_param2 le_rfl))
  have hEnlargedLeG : s + n * k ≤ G^[1] s :=
    le_iterate_succ_of_le_pow hG 0 (by norm_num) (add_le_pow_max_succ3 (by omega) (le_shifted_iterate_pow_one_of_le_iterate2 hs0)
      (mul_le_pow_add_of_le_pow3 (le_shifted_iterate_pow_one_of_le_param2 hn) (le_shifted_iterate_pow_one_of_le_iterate2 hkReal)))
  have hGAddLeIterTwo : G (s + a) ≤ G^[2] s := growth_le_iterate_succ_of_le_iterate2 hG hsBound2
  have hGEnlargedLeIterTwo : G (s + n * k) ≤ G^[2] s := growth_le_iterate_succ_of_le_iterate2 hG hEnlargedLeG
  have hAddLeIterTwo : s + a ≤ G^[2] s := hsBound2.trans (mono (by norm_num))
  have hkLeIterTwo : k ≤ G^[2] s := hkReal.trans (mono (by norm_num))
  have hTwoLeBaseTwo : 2 ≤ a + G^[2] s + 2 := by omega
  have p1 : 1 ≤ (a + G^[2] s + 2) ^ 0 := by simp
  have pS := le_shifted_iterate_pow_one_of_le_iterate2 (a := a) hAddLeIterTwo
  have smallPrimeSum := succ_le_shifted_iterate (a := a) hAddLeIterTwo
  have hPointwise6 := le_shifted_iterate_pow_one_of_le_iterate2 (a := a) hGAddLeIterTwo
  have ta := mul_le_pow_add_of_le_pow3 hPointwise6 (pow_le_pow_mul_of_le smallPrimeSum 2)
  have hScaledBound := add_le_pow_max_succ3 hTwoLeBaseTwo (add_le_pow_max_succ3 hTwoLeBaseTwo p1 ta) (mul_le_pow_add_of_le_pow3 pS smallPrimeSum)
  have tensor_map_ringHom := add_le_pow_max_succ3 hTwoLeBaseTwo (mul_le_pow_add_of_le_pow3 smallPrimeSum hScaledBound) ta
  have hq3 : V.Vojta.TransferCertificate.QuotientHeightStep.univariateHeightBound G (s + a) + (s + a) + n * k ≤ G^[3] s :=
    le_iterate_succ_of_le_pow hG 2 (by norm_num) (add_le_pow_max_succ3 hTwoLeBaseTwo (add_le_pow_max_succ3 hTwoLeBaseTwo tensor_map_ringHom pS)
      (mul_le_pow_add_of_le_pow3 (le_shifted_iterate_pow_one_of_le_param2 hn) (le_shifted_iterate_pow_one_of_le_iterate2 hkLeIterTwo)))
  have hSumLeIterThree : G (s + n * k) + (s + a) ≤ G^[3] s :=
    le_iterate_succ_of_le_pow hG 2 (by norm_num) (add_le_pow_max_succ3 hTwoLeBaseTwo (le_shifted_iterate_pow_one_of_le_iterate2 hGEnlargedLeIterTwo) pS)
  have hNFourth : N ≤ G^[4] s := hN.trans (growth_le_iterate_succ_of_le_iterate2 hG hq3)
  have hGSumLeIterFour : G (G (s + n * k) + (s + a)) ≤ G^[4] s := growth_le_iterate_succ_of_le_iterate2 hG hSumLeIterThree
  have hAddLeIterFour : s + a ≤ G^[4] s := hsBound2.trans (mono (by norm_num))
  have hGAddLeIterFour : G (s + n * k) ≤ G^[4] s := hGEnlargedLeIterTwo.trans (mono (by norm_num))
  have hsLeIterFour : s ≤ G^[4] s := hs0.trans (mono (by norm_num))
  have hcFour : c ≤ G^[4] s := hc.trans (hs0.trans (mono (by norm_num)))
  have hTwoLeBaseFour : 2 ≤ a + G^[4] s + 2 := by omega
  have r1 : 1 ≤ (a + G^[4] s + 2) ^ 0 := by simp
  have hIterBound4 := succ_le_shifted_iterate (a := a) hAddLeIterFour
  have exponentR := le_shifted_iterate_pow_one_of_le_iterate2 (a := a) hNFourth
  have hTLower2 : G (G (s + n * k) + (s + a)) + N + (s + a + 1) ^ 4 + G (s + n * k) +
      8 * (s + a + 1) ^ 2 ≤ G^[5] s :=
    le_iterate_succ_of_le_pow hG 4 (by norm_num) (add_le_pow_max_succ3 hTwoLeBaseFour (add_le_pow_max_succ3 hTwoLeBaseFour (add_le_pow_max_succ3 hTwoLeBaseFour
      (add_le_pow_max_succ3 hTwoLeBaseFour (le_shifted_iterate_pow_one_of_le_iterate2 hGSumLeIterFour) exponentR) (pow_le_pow_mul_of_le hIterBound4 4)) (le_shifted_iterate_pow_one_of_le_iterate2 hGAddLeIterFour))
      (mul_le_pow_add_of_le_pow3 eight_le_shifted_iterate_cube (pow_le_pow_mul_of_le hIterBound4 2)))
  have hSizeLeIterFive : c + 3 + (4 * N + 1) * s + 1 ≤ G^[5] s :=
    le_iterate_succ_of_le_pow hG 4 (by norm_num) (add_le_pow_max_succ3 hTwoLeBaseFour (add_le_pow_max_succ3 hTwoLeBaseFour (add_le_pow_max_succ3 hTwoLeBaseFour (le_shifted_iterate_pow_one_of_le_iterate2 hcFour)
      (four_le_shifted_iterate_sq (by norm_num))) (mul_le_pow_add_of_le_pow3 (add_le_pow_max_succ3 hTwoLeBaseFour
        (mul_le_pow_add_of_le_pow3 (four_le_shifted_iterate_sq (by norm_num)) exponentR) r1) (le_shifted_iterate_pow_one_of_le_iterate2 hsLeIterFour))) r1)
  have hGrowthAux8 := growth_le_iterate_succ_of_le_iterate2 hG hTLower2
  have hSizeLeIterSix : c + 3 + (4 * N + 1) * s + 1 ≤ G^[6] s := hSizeLeIterFive.trans (mono (by norm_num))
  have h7 := le_iterate_succ_of_le_pow hG 6 (by norm_num) (add_le_pow_max_succ3 (by omega) (le_shifted_iterate_pow_one_of_le_iterate2 hGrowthAux8) (le_shifted_iterate_pow_one_of_le_iterate2 hSizeLeIterSix))
  exact (h7.trans (mono (by norm_num : 7 ≤ 9))).trans (hS.2 s)

end ArithmeticCore.UniformExplicitBoundsForm
