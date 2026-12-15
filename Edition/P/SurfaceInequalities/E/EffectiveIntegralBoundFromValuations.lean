/- Reading edition
Combines valuation estimates with an explicit bound in three parameters and two auxiliary
hypotheses to construct an effective integral estimate.
-/

import P.SurfaceInequalities.B.BmyEffectiveInputStatements
import P.SurfaceInequalities.A.ArchimedeanPointwiseBoundProof

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.HodgeIndexProperty.DefectWitness

open Module ValuedFunctionFields IntermediateField NumberField Coordinates4 TangentFrame Polynomial Vojta
open SmoothCurveData (embeddingMass IsBaseChange2 IsBoundedPlanePresentation coefficientHeightSum3)
open scoped Classical

theorem integral_estimate_of_valuation_bounds (hL : Val.BoxEstimates) (hT : LocalCoordinateBounds2) (hV : LocalCharacterization) (hB : ComplexNearestPointEstimate) : ArchimedeanDecayEstimate := by
  obtain ⟨c₁, t₁, hT⟩ := hT
  refine ⟨fun p => p.1 * (1 + (p.1 * (p.2.2 * p.1) + 1) * 2 ^ (p.1 * (p.2.2 * p.1)) * |c₁ p|),
    by fun_prop, fun N₀ N w => ?_⟩
  obtain ⟨A₁, e₁, hA₁⟩ := hT N₀ N w
  refine ⟨N₀ * (1 + (N₀ * (w * N₀) + 1) * 2 ^ (N₀ * (w * N₀)) * |A₁|), by rw [e₁], ?_⟩
  clear e₁
  intro K _ _ _ F s b hBAux hMonicRel hN hw χ r R φ hφ hPAux hAMem
  set B₁ : ℝ := (N₀ * (w * N₀) + 1) * 2 ^ (N₀ * (w * N₀)) * |A₁| with hB₁
  have hB1Nonneg : 0 ≤ B₁ := by positivity
  set σ : Qbar →+* ℂ := χ.comp (algebraMap Qbar K) with hσ
  let vA : AbsoluteValue Qbar ℝ :=
    { toFun := fun a => ‖χ (algebraMap Qbar K a)‖
      map_mul' := by intro a c; simp only [map_mul, norm_mul]
      nonneg' := fun a => norm_nonneg _
      eq_zero' := by intro a; simp
      add_le' := by intro a c; simp only [map_add]; exact norm_add_le _ _ }
  have hNormEq : ∀ a, vA a = ‖σ a‖ := fun a => rfl
  have hNatEq : ∀ j : ℕ, vA j = j := by
    intro j; rw [hNormEq, map_natCast, Complex.norm_natCast]
  obtain ⟨basisData, hfin, hDecodeProp, -, -⟩ := hL.exists_order_set_card_eq_finrank Qbar K F s b hBAux
  have hTwo := hBAux.two
  have hBoundAux := hA₁ K F s b hBAux hMonicRel hN hw vA φ hφ hPAux
  set T : ℂ := χ F.x with hT
  have hSubNe : ∀ l, T - σ (b l) ≠ 0 := by
    intro l h
    have h' : χ (F.x - algebraMap Qbar K (b l)) = 0 := by rw [map_sub]; exact h
    rw [map_eq_zero] at h'
    apply basisData
    rw [sub_eq_zero.mp h']
    exact isAlgebraic_algebraMap (b l)
  obtain ⟨i₀, -, hMinDist⟩ := Finset.exists_min_image Finset.univ (fun l => ‖T - σ (b l)‖)
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  refine ⟨i₀, fun ρ hρ => ?_⟩
  have hRhoEq : ρ = ‖T - σ (b i₀)‖ := by rw [hρ, map_sub]; rfl
  have hRhoPos : 0 < ρ := by rw [hRhoEq]; exact norm_pos_iff.mpr (hSubNe i₀)
  refine ⟨hRhoPos, ?_⟩
  have hRootsData : DisjointSupport (fun z : ℂ => ‖z‖) (fun l => σ (b l)) r R := by
    refine ⟨hAMem.1, fun i j hij => ?_⟩
    have h := hAMem.2 i j hij
    simp only [← map_sub σ]
    exact h
  have hR : 0 < R := by
    have h := hAMem.2 ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp [Fin.ext_iff])
    linarith [hAMem.1, h.1, h.2]
  set μ : ℝ := min 1 (min (ρ / r) (R / ρ)) with hμ
  have hμ0 : 0 ≤ μ := by
    have := hAMem.1
    exact le_min zero_le_one (le_min (by positivity) (by positivity))
  have hμ1 : μ ≤ 1 := min_le_left _ _
  set P : ℝ := ∏ l ∈ Finset.univ.erase i₀, ‖T - σ (b l)‖ with hP
  have hP0 : 0 < P := Finset.prod_pos fun l _ => norm_pos_iff.mpr (hSubNe l)
  set ψ : K := φ * exists_conjugating F b ^ w with hψ
  set L := IntermediateField.adjoin Qbar {F.x} with hLDef
  have : CharZero Qbar := inferInstance
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap Qbar L).injective
  have : FiniteDimensional L K := hfin
  set sigmaL : L →+* ℂ := χ.comp (algebraMap L K) with hCompAnalytic
  have htv : ∀ i, 1 ≤ i → i ≤ N₀ →
      ‖sigmaL (Algebra.trace L K (ψ ^ i))‖ ≤ B₁ * (P ^ w) ^ i * μ := by
    intro i hi1 hiLe
    obtain ⟨hDegree, hCoeffs⟩ := hL.isolation Qbar K F s b hBAux w φ hφ i
    set p := translateWitt F (ψ ^ i) with hp
    have hTraceEval : sigmaL (Algebra.trace L K (ψ ^ i)) = (p.map σ).eval T := by
      rw [← hDegree]
      show χ (algebraMap L K (aeval (IntermediateField.AdjoinSimple.gen Qbar F.x) p)) = _
      rw [← aeval_algebraMap_apply, IntermediateField.AdjoinSimple.algebraMap_gen,
        embedding_aeval_eq_eval_map]
    have hBoundI := ((hBoundAux i hi1 hiLe).2 hNatEq)
    have hPolyBound : PairwisePolynomialBound (fun z : ℂ => ‖z‖) (fun l => σ (b l)) (p.map σ) (w * i) 1 A₁ := by
      intro i' j hj
      have h := hBoundI i' j hj
      simp only [hNormEq] at h
      simp only [← map_sub σ]
      rw [coneMetric_map_eq]
      exact h
    have hRootEval : (p.map σ).eval (σ (b i₀)) = 0 := by
      rw [eval_map, eval₂_at_apply, hV K F s b hBAux w i hw hi1 φ hφ i₀, map_zero]
    have hNatDegLe : (p.map σ).natDegree ≤ (s - 2) * (w * i) := by
      rw [← mul_assoc]; exact (natDegree_map_le).trans hCoeffs
    have hLower := hB s (w * i) (fun l => σ (b l)) (p.map σ) A₁ r R T i₀ hTwo
      (Nat.mul_pos hw hi1) hRootsData hNatDegLe hRootEval hPolyBound (fun l => hMinDist l (Finset.mem_univ _))
    rw [hTraceEval]
    have hSizeLe : s * (w * i) ≤ N₀ * (w * N₀) :=
      Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ hiLe)
    have hc : ((s : ℝ) * ((w * i : ℕ) : ℝ) + 1) * 2 ^ (s * (w * i)) * A₁ ≤ B₁ := by
      have h1 : ((s : ℝ) * ((w * i : ℕ) : ℝ) + 1) ≤ (N₀ * (w * N₀) + 1 : ℝ) := by
        have h := (Nat.cast_le (α := ℝ)).mpr hSizeLe
        push_cast at h ⊢
        linarith
      have h2 : (2 : ℝ) ^ (s * (w * i)) ≤ 2 ^ (N₀ * (w * N₀)) :=
        pow_le_pow_right₀ (by norm_num) hSizeLe
      calc _ ≤ ((s : ℝ) * ((w * i : ℕ) : ℝ) + 1) * 2 ^ (s * (w * i)) * |A₁| :=
            mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
        _ ≤ B₁ := by
            rw [hB₁]
            apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
            exact mul_le_mul h1 h2 (by positivity) (by positivity)
    rw [← hRhoEq] at hLower
    refine le_trans hLower ?_
    rw [← pow_mul]
    apply mul_le_mul_of_nonneg_right _ hμ0
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact hc
  obtain ⟨e, he0, hrec, hRec⟩ := hL.normalization3 L K ψ
  set d := Module.finrank L K with hd
  have hDLeN0 : d ≤ N₀ := by
    have : indexWeight F = d := rfl
    omega
  have hDPos : 1 ≤ d := hDecodeProp
  have hNewton : ∀ j : ℕ, (j : ℂ) * χ (algebraMap L K (e j)) =
      -∑ i ∈ Finset.range j, χ (algebraMap L K (e i)) *
        χ (algebraMap L K (Algebra.trace L K (ψ ^ (j - i)))) := by
    intro j
    have h := congrArg χ (congrArg (algebraMap L K) (hrec j))
    simp only [map_mul, map_natCast, map_neg, map_sum] at h
    exact h
  have hE0 : χ (algebraMap L K (e 0)) = 1 := by rw [he0, map_one, map_one]
  have hRecBound := newton_coeff_norm_le (fun j => χ (algebraMap L K (e j)))
    (fun i => χ (algebraMap L K (Algebra.trace L K (ψ ^ i)))) d B₁ (P ^ w) μ hB1Nonneg
    (pow_nonneg hP0.le w) hμ0 hμ1 hE0 hNewton (fun i h1 h2 => htv i h1 (h2.trans hDLeN0))
  set u : ℝ := μ ^ ((d : ℝ)⁻¹) with hu
  have hu0 : 0 ≤ u := Real.rpow_nonneg hμ0 _
  have hu1 : u ≤ 1 := Real.rpow_le_one hμ0 hμ1 (by positivity)
  have hud : u ^ d = μ := Real.rpow_inv_natCast_pow hμ0 (by omega)
  have hz : χ ψ ^ d = ∑ j ∈ Finset.range d,
      (-χ (algebraMap L K (e (j + 1)))) * χ ψ ^ (d - (j + 1)) := by
    have h := congrArg χ hRec
    rw [map_sum, map_zero, Finset.sum_range_succ'] at h
    simp only [Algebra.smul_def, map_mul, map_pow] at h
    rw [he0, map_one, map_one, one_mul, Nat.sub_zero] at h
    simp only [neg_mul, Finset.sum_neg_distrib]
    linear_combination h
  have hFactorNonneg : 0 ≤ (1 + B₁) * P ^ w := mul_nonneg (by linarith) (pow_nonneg hP0.le w)
  have hzb := root_norm_le_of_coeff_bound (χ ψ) d hDPos (fun j => -χ (algebraMap L K (e j)))
    ((1 + B₁) * P ^ w * u) (mul_nonneg hFactorNonneg hu0) (by
      intro j h1 h2
      show ‖-χ (algebraMap L K (e j))‖ ≤ _
      rw [norm_neg]
      calc ‖χ (algebraMap L K (e j))‖ ≤ ((1 + B₁) * P ^ w) ^ j * μ := hRecBound j h1 h2
        _ ≤ ((1 + B₁) * P ^ w) ^ j * u ^ j := by
            apply mul_le_mul_of_nonneg_left _ (pow_nonneg hFactorNonneg j)
            rw [← hud]
            exact pow_le_pow_of_le_one hu0 hu1 h2
        _ = _ := (mul_pow _ _ _).symm) hz
  have hNormProd : χ (exists_conjugating F b) = ∏ l, (T - σ (b l)) := by
    unfold exists_conjugating
    rw [map_prod]
    exact Finset.prod_congr rfl fun l _ => map_sub χ _ _
  have hnz : ‖χ ψ‖ = ‖χ φ‖ * ρ ^ w * P ^ w := by
    rw [hψ, map_mul, map_pow, norm_mul, norm_pow, hNormProd, norm_prod,
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀), ← hRhoEq, mul_pow, mul_assoc]
  have hPowPos : 0 < P ^ w := pow_pos hP0 w
  have h1 : ‖χ φ‖ * ρ ^ w ≤ d * (1 + B₁) * u := by
    rw [hnz] at hzb
    have e' : (d : ℝ) * ((1 + B₁) * P ^ w * u) = (d * (1 + B₁) * u) * P ^ w := by ring
    rw [e'] at hzb
    exact le_of_mul_le_mul_right hzb hPowPos
  have hDLeN0Real : (d : ℝ) ≤ N₀ := by exact_mod_cast hDLeN0
  have hu' : u ≤ μ ^ (1 / (N₀ : ℝ)) := by
    apply Real.rpow_le_rpow_of_exponent_ge' hμ0 hμ1 (by positivity)
    rw [← one_div]
    exact one_div_le_one_div_of_le (by exact_mod_cast hDPos) hDLeN0Real
  calc ‖χ φ‖ * ρ ^ w ≤ d * (1 + B₁) * u := h1
    _ ≤ N₀ * (1 + B₁) * μ ^ (1 / (N₀ : ℝ)) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hDLeN0Real (by linarith)) hu' hu0 (by positivity)

end ArithmeticCore.BogomolovMiyaokaYauTheory.HodgeIndexProperty.DefectWitness
