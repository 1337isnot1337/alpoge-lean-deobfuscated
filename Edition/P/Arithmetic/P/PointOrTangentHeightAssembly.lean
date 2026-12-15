/- Reading edition
Combines the dual derivation, state bound, weighted reduction, size bounds and maximal
state results with an elementary linear inequality to derive the point-or-tangent height
bound from a weighted minor bound.
-/

import P.Arithmetic.Q.QuantitativeDescentStatementsPart2

noncomputable section
namespace ArithmeticCore.WeightedCopyFamily.QuantitativeMatrixDescent
open NumberField Height MvPolynomial Module HeightFunctions

namespace PointOrTangentAssembly

theorem log_abs_discr_nonneg32 (F : Type) [Field F] [NumberField F] : 0 ≤ Real.log |(discr F : ℝ)| := by
  apply Real.log_nonneg
  have h : (1 : ℤ) ≤ |discr F| := Int.one_le_abs (discr_ne_zero F)
  exact_mod_cast h

theorem coeff_height_nonneg {ι τ F : Type} [Fintype ι] [Field F] [NumberField F] (ρ : ι → MvPolynomial τ F) :
    0 ≤ coeffHeight2 ρ :=
  logHeight_nonneg _

theorem single_complement_iff_ne {τ : Type} {P : τ → Prop} (s : Fin 1 ≃ {t : τ // ¬ P t}) (t : τ) :
    P t ↔ t ≠ (s 0).1 := by
  constructor
  · intro h he
    exact (s 0).2 (he ▸ h)
  · intro h
    by_contra hP
    apply h
    have he := s.apply_symm_apply ⟨t, hP⟩
    rw [Subsingleton.elim (s.symm ⟨t, hP⟩) 0] at he
    exact (congrArg Subtype.val he).symm

theorem height_budget_combine_le {k U q a b hc hz P L bN bL cN cL : ℝ} (hc0 : 0 ≤ hc) (hhzNonneg : 0 ≤ hz) (hL : 0 ≤ L)
    (hk : k ≤ U) (haLeOne : a ≤ 1) (hab : a ≤ b) (hB : bN ≤ bL) (hC : cN ≤ cL) :
    k * hc + (q + 1) * hz + a * (hc + hz) + P + bN * L + cN ≤
      (q + 1 + b) * hz + (U + 1) * hc + P + bL * L + cL := by
  have h1 : k * hc ≤ U * hc := mul_le_mul_of_nonneg_right hk hc0
  have h2 : a * hc ≤ hc := mul_le_of_le_one_left hc0 haLeOne
  have h3 : a * hz ≤ b * hz := mul_le_mul_of_nonneg_right hab hhzNonneg
  have h4 : bN * L ≤ bL * L := mul_le_mul_of_nonneg_right hB hL
  linarith

end PointOrTangentAssembly

open PointOrTangentAssembly in
theorem point_or_tangent_assembly : PointOrTangentAssembly := by
  intro hDE hDVAux hGAux hStep hSat hUS hKSpec hBAux hFAux hSAux hMLe2 hMLeAux unitEdge 𝒟 e B C hGEstimate n ι τ F _ _ _ _ Λ ρ z hRelation hPrincipalSpec hι hτ hhom hΛ hHouseZero
  classical
  obtain ⟨hCard, hUSpec⟩ := hUS n ι τ F ρ hι hτ hhom
  obtain ⟨j, S, hJEq, hmax⟩ := hMLe2 _ F Sum.isLeft (Sum.elim (supportCoeffs ρ) z) e (expandedSystemSize n)
  obtain ⟨v, hvSpec⟩ := hDE _ F _ _ _ S
  have hJLe : j ≤ expandedSystemSize n := hJEq ▸ S.D.card_le_univ.trans hCard
  have hSizeLe : expandedSystemSize n ≤ iteratedTagCoordMap e (expandedSystemSize n) j := hSAux.1 _ _ _
  have hEvalZero31 : ∀ i, aeval (Sum.elim (supportCoeffs ρ) z) (universalRelation3 ρ i) = 0 := fun i =>
    (hKSpec ι τ F ρ z 0 i).1.trans (hHouseZero i)
  obtain ⟨htan, hNormSpec3⟩ := hMLeAux _ F Sum.isLeft _ e (expandedSystemSize n) j S v ι (universalRelation3 ρ) hvSpec hJEq hmax hUSpec hEvalZero31
  have hGBound := (hGAux unitEdge 𝒟 e B C hGEstimate _ F Sum.isLeft (Sum.elim (supportCoeffs ρ) z) _ S v (Sum.inr '' Λ) hvSpec
    (hPrincipalSpec.imp_right fun h => by rw [h, Set.image_empty]) (hCard.trans hSizeLe) hRelation
    (by rintro _ ⟨t, ht, rfl⟩; exact hΛ t ht)).resolve_left hNormSpec3
  by_cases hz : z = 0
  · left
    rw [hz, logHeight_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (add_nonneg (coeff_height_nonneg ρ) (Nat.cast_nonneg _))
  obtain ⟨q, s, hs0, hind, hStepSpec⟩ := hStep hDVAux _ τ F (supportCoeffs ρ) z _ S v Λ hvSpec hz
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · left
    have hiso := hSat _ τ F (supportCoeffs ρ) z _ S (s 0) (hCard.trans hSizeLe) hs0 (fun t => single_complement_iff_ne s t)
    refine hiso.trans (mul_le_mul_of_nonneg_right ?_ (add_nonneg (coeff_height_nonneg ρ) (Nat.cast_nonneg _)))
    exact_mod_cast hSAux.2.2.1 _ _ (hSAux.2.1 e _ j _ hJLe)
  · right
    refine ⟨q, fun k => v (.inr (s k.succ)) ∘ .inr, hq, ?_, hind, ?_⟩
    · intro k i
      have hNotMem : Sum.inr (s k.succ).1 ∉ S.D := (s k.succ).2
      have hDVSpec := (hDVAux _ F Sum.isLeft _ _ S v hvSpec).1 _ hNotMem rfl
      have h := (hKSpec ι τ F ρ z (v (.inr (s k.succ))) i).2 (fun k' => hDVSpec _ rfl)
      rw [htan _ hNotMem rfl i] at h
      exact h.symm
    · have hFBound := hFAux _ τ F (supportCoeffs ρ) z S.D q s
      obtain ⟨h1, h2, h3⟩ := hBAux _ τ F (supportCoeffs ρ) z Λ
      rw [Fintype.sum_bool, h1, h2, h3] at hGBound
      refine hStepSpec.trans (hGBound.trans ?_)
      have hκ : (Fintype.card (Σ i, (ρ i).support) : ℝ) ≤ expandedSystemSize n := by
        rw [Fintype.card_sum] at hCard
        exact_mod_cast (Nat.le_add_right _ _).trans hCard
      have hnN : (n : ℝ) ≤ iteratedTagCoordMap e (expandedSystemSize n) j := by
        exact_mod_cast (Nat.le_add_right n 3).trans ((hSAux.2.2.2.2 n).trans hSizeLe)
      have hab : (1 / (iteratedTagCoordMap e (expandedSystemSize n) j + 1) : ℝ) ≤ 1 / (n + 1) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      have haLeOne : (1 / (iteratedTagCoordMap e (expandedSystemSize n) j + 1) : ℝ) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith [(Nat.cast_nonneg (iteratedTagCoordMap e (expandedSystemSize n) j) : (0 : ℝ) ≤ _)]
      have hB : (B (iteratedTagCoordMap e (expandedSystemSize n) j) (finrank ℚ F) : ℝ) ≤ lift e B n (finrank ℚ F) := by
        exact_mod_cast hSAux.2.2.2.1 e B n _ j hJLe
      have hC : (C (iteratedTagCoordMap e (expandedSystemSize n) j) (finrank ℚ F) : ℝ) ≤ lift e C n (finrank ℚ F) := by
        exact_mod_cast hSAux.2.2.2.1 e C n _ j hJLe
      have key := height_budget_combine_le (q := q) (P := blockRadical (fun _ => ()) Λ z) (logHeight_nonneg (supportCoeffs ρ))
        (logHeight_nonneg z) (log_abs_discr_nonneg32 F) hκ haLeOne hab hB hC
      have hc : logHeight (supportCoeffs ρ) = coeffHeight2 ρ := rfl
      rw [hc] at key hFBound ⊢
      linarith

end ArithmeticCore.WeightedCopyFamily.QuantitativeMatrixDescent
