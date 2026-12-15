/- Reading edition
Combines logarithmic inequalities and a quadratic height estimate to bound local Busemann
values uniformly for rational filtrations with sufficiently small fixed projections.
-/

module
public import P.Zeta.W.WeightedLocalBusemannHeightBound

@[expose] public section

noncomputable section

namespace ZetaTheory.ScalarExtensionEquiv.ConstantChoice

open AuxiliaryTheory AuxiliaryTheory.MetricCone AuxiliaryTheory.PrimeCoordinates ZeroEstimates.Field ZetaTheory.ScalarExtensionEquiv ZetaTheory.ScalarExtensionEquiv.Closed2
open scoped NNReal NumberField

namespace UnweightedHeightBounds

theorem log_one_add_le_two_mul_sqrt {w : ℝ} (hw : 0 ≤ w) : Real.log (1 + w) ≤ 2 * Real.sqrt w := by
  have h1 : 0 < Real.sqrt (1 + w) := Real.sqrt_pos.mpr (by linarith)
  have h2 : Real.log (1 + w) = 2 * Real.log (Real.sqrt (1 + w)) := by
    rw [Real.log_sqrt (by linarith)]
    ring
  have h3 := Real.log_le_sub_one_of_pos h1
  have h4 : Real.sqrt (1 + w) ≤ 1 + Real.sqrt w := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    nlinarith [Real.sq_sqrt hw, Real.sqrt_nonneg w]
  rw [h2]
  linarith

theorem log_one_add_sq_le_four_mul {w : ℝ} (hw : 0 ≤ w) : Real.log (1 + w) ^ 2 ≤ 4 * w := by
  have h1 := log_one_add_le_two_mul_sqrt hw
  have h0 : 0 ≤ Real.log (1 + w) := Real.log_nonneg (by linarith)
  have h2 : Real.log (1 + w) ^ 2 ≤ (2 * Real.sqrt w) ^ 2 := pow_le_pow_left₀ h0 h1 2
  have h3 : (2 * Real.sqrt w) ^ 2 = 4 * w := by
    rw [mul_pow, Real.sq_sqrt hw]
    ring
  linarith

theorem le_quadratic_growth_bound {C₀ supportedSet R leftEvent Λ b : ℝ} (hC₀ : 0 < C₀) (hOneLeK13 : 1 ≤ supportedSet) (hR : 1 ≤ R) (hBNonneg5 : 0 ≤ leftEvent)
    (hLambdaNonneg : 0 ≤ Λ) (hOneLeSum3 : 1 ≤ leftEvent + 1 + Λ)
    (hb : b ≤ 2 * supportedSet * (leftEvent + R * Λ + 1 + 2 * C₀ * supportedSet * R * Λ ^ 2) + (R + 8 * C₀ * supportedSet * R)) :
    b ≤ (12 * C₀ + 7) * supportedSet ^ 2 * R * (leftEvent + 1 + Λ) ^ 2 := by
  set a := leftEvent + 1 + Λ with ha
  have hAuxLeA : leftEvent ≤ a := by linarith only [ha, hLambdaNonneg]
  have hLambdaLeA : Λ ≤ a := by linarith only [ha, hBNonneg5]
  have hSizePos2 : 0 ≤ R := by linarith only [hR]
  have hKNonneg15 : 0 ≤ supportedSet := by linarith only [hOneLeK13]
  have ha0 : 0 ≤ a := by linarith only [hOneLeSum3]
  set q := supportedSet ^ 2 * R * a ^ 2 with hq
  have hA : a ≤ a ^ 2 := by nlinarith only [hOneLeSum3]
  have hcc : supportedSet ≤ supportedSet ^ 2 := by nlinarith only [hOneLeK13]
  have hm : supportedSet * a ≤ supportedSet ^ 2 * a ^ 2 := mul_le_mul hcc hA ha0 (sq_nonneg supportedSet)
  have hDSqASqLeQ : supportedSet ^ 2 * a ^ 2 ≤ q := by
    have e : q = (supportedSet ^ 2 * a ^ 2) * R := by rw [hq]; ring
    rw [e]
    exact le_mul_of_one_le_right (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hR
  have hca : supportedSet * a ≤ q := hm.trans hDSqASqLeQ
  have hRALeQ : supportedSet * R * a ≤ q := by
    have e1 : supportedSet * R * a = R * (supportedSet * a) := by ring
    have e2 : q = R * (supportedSet ^ 2 * a ^ 2) := by rw [hq]; ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left hm hSizePos2
  have t1 : supportedSet * leftEvent ≤ q := (mul_le_mul_of_nonneg_left hAuxLeA hKNonneg15).trans hca
  have t2 : supportedSet * R * Λ ≤ q := (mul_le_mul_of_nonneg_left hLambdaLeA (mul_nonneg hKNonneg15 hSizePos2)).trans hRALeQ
  have hDLeQ : supportedSet ≤ q := (le_mul_of_one_le_right hKNonneg15 hOneLeSum3).trans hca
  have hDSqRLambdaSqLeQ : supportedSet ^ 2 * R * Λ ^ 2 ≤ q :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hLambdaNonneg hLambdaLeA 2) (mul_nonneg (sq_nonneg _) hSizePos2)
  have hDRLeQ : supportedSet * R ≤ q := (le_mul_of_one_le_right (mul_nonneg hKNonneg15 hSizePos2) hOneLeSum3).trans hRALeQ
  have hRLeQ : R ≤ q := (le_mul_of_one_le_left hSizePos2 hOneLeK13).trans hDRLeQ
  have exists_field_ext_bound_of_finite_orbit := mul_le_mul_of_nonneg_left hDSqRLambdaSqLeQ hC₀.le
  have hMulC0 := mul_le_mul_of_nonneg_left hDRLeQ hC₀.le
  have e : 2 * supportedSet * (leftEvent + R * Λ + 1 + 2 * C₀ * supportedSet * R * Λ ^ 2) + (R + 8 * C₀ * supportedSet * R) =
      2 * (supportedSet * leftEvent) + 2 * (supportedSet * R * Λ) + 2 * supportedSet + 4 * (C₀ * (supportedSet ^ 2 * R * Λ ^ 2)) + R +
        8 * (C₀ * (supportedSet * R)) := by ring
  have e' : (12 * C₀ + 7) * supportedSet ^ 2 * R * a ^ 2 = 12 * (C₀ * q) + 7 * q := by rw [hq]; ring
  rw [e']
  rw [e] at hb
  linarith only [hb, t1, t2, hDLeQ, exists_field_ext_bound_of_finite_orbit, hRLeQ, hMulC0]

end UnweightedHeightBounds

open UnweightedHeightBounds in
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] in
theorem exists_uniform_busemann_bound : ∃ C : ℝ, 1 ≤ C ∧ ∀ (h : LocalExpansionData L) (supportedSet : ℝ) (m0 : ℕ), BoxEstimates h supportedSet m0 →
    ∀ (p : Place2 L) (s : SumProductState h p) (x : h.W.M.F) (R B length2 δ : ℝ), 1 ≤ R → 0 < δ → δ ≤ 1 →
      s.residueCount ≤ length2 → h.IsRat x R (B + R * Real.log (2 * R * (1 + h.logPrimeWeight p * length2) / δ)) →
      norm2 (fixedProj x) * (1 + h.logPrimeWeight p * length2) ≤ δ →
      (h.stageFactor p).b ((permutingSymmetry h.toExt).φ x) s.point2 ≤
        C * supportedSet ^ 2 * R * (max B 0 + 1 + Real.log (2 * R * (1 + length2) / δ)) ^ 2 := by
  obtain ⟨C₀, hC₀, H⟩ := exists_weighted_busemann_bound (L := L)
  refine ⟨12 * C₀ + 7, by linarith only [hC₀], ?_⟩
  intro h supportedSet m0 hL p s x R B length2 δ hR hδ hδ1 hlen hx hxAux
  set w := h.logPrimeWeight p with hwInv
  have hHundredLeD : 100 ≤ supportedSet := hL.hundred
  have hKNonneg15 : 0 ≤ supportedSet := by linarith only [hHundredLeD]
  have hSizePos2 : 0 ≤ R := by linarith only [hR]
  have hOneLeCardD : (1 : ℝ) ≤ Fintype.card h.D :=
    Nat.one_le_cast.mpr (Fintype.card_pos_iff.mpr h.b.index_nonempty)
  have hdc : (Fintype.card h.D : ℝ) ≤ supportedSet := hL.filtrationScore_le_genericInner
  have hP2 : (2 : ℝ) ≤ (p.1.P : ℕ) := by exact_mod_cast p.1.P.2.two_le
  have hLogTwoLeLogP : Real.log 2 ≤ Real.log (p.1.P : ℕ) := Real.log_le_log (by norm_num) hP2
  have hHalfLtLogTwo : (1 / 2 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith only [this]
  have hWEqLogDivCard : w = Real.log (p.1.P : ℕ) / Fintype.card h.D := rfl
  have hCardDPos : (0 : ℝ) < Fintype.card h.D := by linarith only [hOneLeCardD]
  have hw0 : 0 < w := by
    rw [hWEqLogDivCard]
    exact div_pos (by linarith only [hHalfLtLogTwo, hLogTwoLeLogP]) hCardDPos
  have hwc : 1 ≤ 2 * supportedSet * w := by
    rw [hWEqLogDivCard, mul_div_assoc', le_div_iff₀ hCardDPos]
    have := mul_le_mul_of_nonneg_left (le_of_lt (hHalfLtLogTwo.trans_le hLogTwoLeLogP)) hKNonneg15
    linarith only [this, hdc]
  have hlen0 : 0 ≤ s.residueCount := s.residue_count_nonneg
  have hLengthNonneg : 0 ≤ length2 := le_trans hlen0 hlen
  have hWMulNonneg : 0 ≤ w * length2 := mul_nonneg hw0.le hLengthNonneg
  have hWResNonneg : 0 ≤ w * s.residueCount := mul_nonneg hw0.le hlen0
  have hwl : w * s.residueCount ≤ w * length2 := mul_le_mul_of_nonneg_left hlen hw0.le
  have hProjNormMulLeOne : norm2 (fixedProj x) * (1 + w * s.residueCount) ≤ 1 := by
    have hProjNormNonneg : 0 ≤ norm2 (fixedProj x) := normOf_nonneg _
    have h2 : norm2 (fixedProj x) * (1 + w * s.residueCount) ≤ norm2 (fixedProj x) * (1 + w * length2) :=
      mul_le_mul_of_nonneg_left (by linarith only [hwl]) hProjNormNonneg
    linarith only [h2, hxAux, hδ1]
  have key := H h supportedSet m0 hL p s x R _ hx hR hProjNormMulLeOne
  set Λ := Real.log (2 * R * (1 + length2) / δ) with hLogEq7
  set ℓ := Real.log (1 + w) with hLogSplit
  set l1 := Real.log (2 * R * (1 + w * length2) / δ) with hEllDef2
  set logResidue := Real.log (2 * R * (1 + w * s.residueCount)) with hRoutingDef
  have hRLeMul : R ≤ R * (1 + length2) := le_mul_of_one_le_right hSizePos2 (by linarith only [hLengthNonneg])
  have hTwoLeRatio : 2 ≤ 2 * R * (1 + length2) / δ := by
    rw [le_div_iff₀ hδ]
    nlinarith only [hRLeMul, hδ1, hR]
  have hLambdaNonneg : 0 ≤ Λ := Real.log_nonneg (by linarith only [hTwoLeRatio])
  have hEllNonneg : 0 ≤ ℓ := Real.log_nonneg (by linarith only [hw0])
  have hEllLe : ℓ ≤ w := by
    have := Real.log_le_sub_one_of_pos (by linarith only [hw0] : (0 : ℝ) < 1 + w)
    linarith only [this]
  have hEllSqLeFourW : ℓ ^ 2 ≤ 4 * w := log_one_add_sq_le_four_mul hw0.le
  have hLengthLogArgPos : 0 < 2 * R * (1 + w * length2) := by nlinarith only [hWMulNonneg, hR]
  have hLogLeLambdaAddEll : l1 ≤ Λ + ℓ := by
    rw [hEllDef2, hLogEq7, hLogSplit, ← Real.log_mul (by linarith only [hTwoLeRatio]) (by linarith only [hw0])]
    apply Real.log_le_log (div_pos hLengthLogArgPos hδ)
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hδ]
    have : 0 ≤ 2 * R * (w + length2) := mul_nonneg (by linarith only [hR]) (by linarith only [hw0, hLengthNonneg])
    nlinarith only [this]
  have hOneLeResidueLogArg : 1 ≤ 2 * R * (1 + w * s.residueCount) := by
    have : 0 ≤ R * (w * s.residueCount) := mul_nonneg hSizePos2 hWResNonneg
    nlinarith only [this, hR]
  have hLogResidueNonneg : 0 ≤ logResidue := Real.log_nonneg hOneLeResidueLogArg
  have hLogResidueLe : logResidue ≤ l1 := by
    apply Real.log_le_log (by linarith only [hOneLeResidueLogArg])
    rw [le_div_iff₀ hδ]
    have h3 := mul_le_mul_of_nonneg_left hwl (by linarith only [hR] : (0 : ℝ) ≤ 2 * R)
    have h4 : 0 ≤ 2 * R * (1 + w * s.residueCount) * (1 - δ) :=
      mul_nonneg (by linarith only [hOneLeResidueLogArg]) (by linarith only [hδ1])
    nlinarith only [h3, h4]
  have hRoutingSq : logResidue ^ 2 ≤ 2 * Λ ^ 2 + 8 * w := by
    have h1 : logResidue ^ 2 ≤ (Λ + ℓ) ^ 2 := pow_le_pow_left₀ hLogResidueNonneg (hLogResidueLe.trans hLogLeLambdaAddEll) 2
    nlinarith only [h1, sq_nonneg (Λ - ℓ), hEllSqLeFourW]
  have hBLeMax : B ≤ max B 0 := le_max_left _ _
  have hBNonneg5 : 0 ≤ max B 0 := le_max_right _ _
  set b := (h.stageFactor p).b ((permutingSymmetry h.toExt).φ x) s.point2 with hBEq4
  have hC0Nonneg : 0 ≤ C₀ * supportedSet * R := mul_nonneg (mul_nonneg hC₀.le hKNonneg15) hSizePos2
  have hBoundSumNonneg : 0 ≤ max B 0 + R * Λ + 1 + 2 * C₀ * supportedSet * R * Λ ^ 2 := by
    have h1 : 0 ≤ R * Λ := mul_nonneg hSizePos2 hLambdaNonneg
    have h2 : 0 ≤ C₀ * supportedSet * R * Λ ^ 2 := mul_nonneg hC0Nonneg (sq_nonneg _)
    linarith only [h1, h2, hBNonneg5]
  have hwb : w * b ≤ (max B 0 + R * Λ + 1 + 2 * C₀ * supportedSet * R * Λ ^ 2) + w * (R + 8 * C₀ * supportedSet * R) := by
    have e1 : R * l1 ≤ R * Λ + R * w := by
      have h1 : l1 ≤ Λ + w := by linarith only [hLogLeLambdaAddEll, hEllLe]
      have h2 := mul_le_mul_of_nonneg_left h1 hSizePos2
      linarith only [h2, mul_add R Λ w]
    have e2 : C₀ * supportedSet * R * logResidue ^ 2 ≤ C₀ * supportedSet * R * (2 * Λ ^ 2 + 8 * w) :=
      mul_le_mul_of_nonneg_left hRoutingSq hC0Nonneg
    nlinarith only [key, e1, e2, hBLeMax]
  have hBUpper : b ≤ 2 * supportedSet * (max B 0 + R * Λ + 1 + 2 * C₀ * supportedSet * R * Λ ^ 2) + (R + 8 * C₀ * supportedSet * R) := by
    have h1 := le_mul_of_one_le_left hBoundSumNonneg hwc
    have h2 : w * b ≤ w * (2 * supportedSet * (max B 0 + R * Λ + 1 + 2 * C₀ * supportedSet * R * Λ ^ 2) +
        (R + 8 * C₀ * supportedSet * R)) := by nlinarith only [hwb, h1]
    exact le_of_mul_le_mul_left h2 hw0
  have hOneLeK13 : 1 ≤ supportedSet := by linarith only [hHundredLeD]
  have hOneLeSum3 : 1 ≤ max B 0 + 1 + Λ := by linarith only [hBNonneg5, hLambdaNonneg]
  exact le_quadratic_growth_bound hC₀ hOneLeK13 hR hBNonneg5 hLambdaNonneg hOneLeSum3 hBUpper

end ZetaTheory.ScalarExtensionEquiv.ConstantChoice
