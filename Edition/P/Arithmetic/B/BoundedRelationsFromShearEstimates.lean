/- Reading edition
Combines preservation of squarefreeness and normalized valuation loss under shear with
coefficient, Bézout and radical estimates to obtain bounded relation data.
-/

import P.Arithmetic.S.ShearedRelationDataSpecifications

noncomputable section
namespace ArithmeticCore.Gadget
open MvPolynomial NumberField Module ArithmeticCore.HeightElimination ArithmeticCore.F

namespace RelationDataFromShearAndBezout

variable {F : Type} [Field F] [NumberField F]

omit [NumberField F] in
theorem squarefree_map_shear (hA : ShearIdentities) (hS : ShearPreservesSquarefree) (j : 𝓞 F)
    (G : MvPolynomial (Fin 2) (𝓞 F)) (hG : Squarefree (map (algebraMap (𝓞 F) F) G)) :
    Squarefree (map (algebraMap (𝓞 F) F) (shearMatrix j G)) := by
  rw [(hA (𝓞 F) j G).2.2.2.1 F (algebraMap (𝓞 F) F)]
  exact hS F _ _ hG

theorem normalized_loss_shear_of_cross_mul (hSc : ProjectiveLossInvariance) (hTranslationInvariant2 : ShearLossInvariance) (q : ℕ)
    (G : MvPolynomial (Fin 2) (𝓞 F)) (hG : G.IsHomogeneous q) (a b num den : 𝓞 F) (j : ℕ) (hb : b ≠ 0)
    (hden : den ≠ 0) (hTranslatedCrossMul : (num - j * den) * b = den * a) :
    normalizedValuationLoss q (shearMatrix (j : 𝓞 F) G) num den = normalizedValuationLoss q G a b := by
  have h := hTranslationInvariant2 F q G j (num - j * den) den
  rw [sub_add_cancel] at h
  rw [h]
  exact hSc F q G a b (num - j * den) den hG hb hden hTranslatedCrossMul

theorem sheared_coeff_bound_nonneg (d q : ℕ) (B : ℝ) (hB : 0 ≤ B) :
    0 ≤ B + q * Real.log (2 * (d + q + 1)) + Real.log (q + 1) := by
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have h₁ : 0 ≤ Real.log (2 * ((d : ℝ) + q + 1)) := Real.log_nonneg (by linarith)
  have h₂ : 0 ≤ Real.log ((q : ℝ) + 1) := Real.log_nonneg (by linarith)
  positivity

end RelationDataFromShearAndBezout

open RelationDataFromShearAndBezout in
theorem bounded_relations_of_shear_estimates : RelationDataFromShearAndBezout := by
  intro hPAux hDiscr hA hS hSc hTranslationInvariant2 hFStep hSplitData hSplit hBezoutAux F _ _ q r G B a b hq hr hG hsq hB hcoeff hb signBit
  have hGNeZero : G ≠ 0 := by
    rintro rfl
    exact signBit (by simp [evalBinaryForm])
  obtain ⟨num, den, j, hTranslatedCrossMul, hden, hy, hlead, hCoeffEq, hCoeffSpec, hnum, hDenLog, hgcd⟩ :=
    hPAux F q G B a b hGNeZero hG hB hcoeff hb signBit
  have hG' : (shearMatrix (j : 𝓞 F) G).IsHomogeneous q := (hA (𝓞 F) (j : 𝓞 F) G).1 q hG
  have hDiscrBound := squarefree_map_shear hA hS (j : 𝓞 F) G hsq
  obtain ⟨shearedForm, du, hDeriv, hΔ, hdisc, hDeltaBounds⟩ :=
    hDiscr F q (shearMatrix (j : 𝓞 F) G) _ (by omega) hG' hDiscrBound hlead (sheared_coeff_bound_nonneg _ q B hB) hCoeffEq
  obtain ⟨ζ, α, s, hs, hZetaPow2, hZetaSpec10, hRootSpec, hα⟩ := hFStep F r (by omega) _ hy
  obtain ⟨u, n, y₂, hn, hNumAbs, hsplit, hSplitBound, hSplitSpec⟩ := hSplit F r hr _ hy
  obtain ⟨bezoutA, tb, M₀, hM, hBezout, hBezoutDen, hBezoutLog⟩ := hBezoutAux F num den hden
  have hSplitInst := hSplitData F q (shearMatrix (j : 𝓞 F) G) num den hden hy
  rw [normalized_loss_shear_of_cross_mul hSc hTranslationInvariant2 q G hG a b num den j hb hden hTranslatedCrossMul] at hSplitInst
  refine ⟨⟨num, den, j, ζ, α, s, u, n, y₂, bezoutA, tb, M₀, shearedForm, du, hDeriv⟩, ?_⟩
  exact
    { numEq := hTranslatedCrossMul
      controlled_approx_of_same_point := hZetaPow2
      split := hsplit
      exists_bounded_integral_representative := hBezout
      additional_joint_input_proof := hdisc
      hDenom6 := hden
      ySpec := hy
      nonzero3 := ⟨hs, hn, hM, hΔ⟩
      aeval_lead_ne_zero := hlead
      baseData20 := hG'
      coeff := hCoeffEq
      logHeightLe := hDeltaBounds
      placeBound2 := hCoeffSpec
      numLogLe := hnum
      denLogLe := hDenLog
      gcdLogLe := hgcd
      hLogScaleLe := hZetaSpec10
      zetaLogLe := hRootSpec
      betaLogLe2 := hα
      absLogLe := hNumAbs
      monomialBound := hSplitBound
      radicalLower := hSplitSpec
      radical := hSplitInst
      denIntLogLe := hBezoutDen
      auxLogLe := hBezoutLog }

end ArithmeticCore.Gadget
