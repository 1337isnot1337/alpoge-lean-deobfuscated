/- Reading edition
Bounds several composite complexity quantities by iterates of a growth function and
combines them to prove the lower height transfer statement.
-/

import P.AbelianHeights.M.ModularThetaFormInterfaces
import P.Arithmetic.I.IterationBoundsForFramesAndRelationsPart2
import P.AdditionalResults.W.WeightedBaseFibreHeightComparison
import P.Periods.T.ThetaJetTranslationAndNonvanishing
import P.Periods.F.ForwardThetaTransformationsAndJets
import P.Periods.Q.QuadraticThetaJetsAndFrameDeterminants

noncomputable section
namespace ArithmeticCore.AbelianHeights2.VectorFiltrationSystem
open MvPolynomial ArithmeticCore.V.Vojta NumberField Height Module Fintype PeriodLatticeRealization HeightConstants Transcendence.K
open scoped Nat

namespace LowerHeightTransfer

variable {H : ℕ → ℕ} {b n x : ℕ} (h : Good H)
include h

theorem dependence_aux_le_iterate_74 (hx : x ≤ H^[n] b) : dependenceHeightBound x ≤ H^[n + 30] b := by
  unfold dependenceHeightBound
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact ArithmeticCore.Effective.TranscendenceBasisAlgSize.le_iterate_of_le_thousand h (by decide) (by omega)
    | apply ArithmeticCore.Effective.TranscendenceBasisAlgSize.dependence_degree_le_iterate h | apply ArithmeticCore.Effective.TranscendenceBasisAlgSize.dependence_aux_le_iterate_18 h
    | apply h.val_add_le | apply h.val_prod_le_add | apply h.twice_pow_le

theorem dependence_composite_le_iterate_97 (hx : x ≤ H^[n] b) : logHeightComparisonConstant x ≤ H^[n + 32] b := by
  unfold logHeightComparisonConstant
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | apply dependence_aux_le_iterate_74 h | apply ArithmeticCore.Effective.TranscendenceBasisAlgSize.dependence_aux_le_iterate_18 h
    | apply h.val_add_le | apply h.val_prod_le_add

end LowerHeightTransfer

theorem lowerHeightTransfer_holds : LowerHeightTransfer := by
  intro G G' hG hF g M k n A δ _ Φ hM h₄ hk hcov hsize e r hr hrSmall τ hτ
  obtain ⟨S, _, X, hA, decay, hSize, fibre, -, s, hX⟩ := hF g M k n A δ Φ hM h₄ hk hcov hsize
  have hMNeZero : M ≠ 0 := by
    have : 0 < reductionConstant g := by
      unfold reductionConstant
      positivity
    omega
  obtain ⟨ξ, hξ, h₀, h₁⟩ := hX τ hτ
  obtain ⟨c, hc, hl⟩ := hSize r hr
  obtain ⟨s', hReduced, hSmall, c', d', c₀, -, -, -, hf⟩ := X.reduce s ξ hξ
  obtain ⟨j, hj⟩ := hl s' hReduced hSmall
  have hFormNeZero : X.form s' hReduced j ≠ 0 := norm_pos_iff.1 ((mul_pos hc (Real.exp_pos _)).trans_le hj)
  have hΦ : Φ τ j ≠ 0 := by
    intro z
    have := congrFun hf j
    rw [h₁] at this
    simp only [z, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Pi.smul_apply,
      smul_eq_mul, pow_zero, mul_one] at this
    exact mul_ne_zero (pow_ne_zero _ c₀) hFormNeZero this.symm
  refine ⟨fun z => hΦ (congrFun z j), ?_⟩
  rintro L _ _ i y w ⟨κ, hy⟩ ⟨κ', hw⟩
  obtain ⟨χ, hχ, ne⟩ := exists_nonvanishing_quarter_cover theta_first_jet_translation_law exists_nonzero_theta_level_two hMNeZero h₄ hτ
  have hle : 4 ^ g ≤ 4 * k * (4 ^ g * (e + 1)) := by
    have : 1 ≤ 4 * k * (e + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
    calc 4 ^ g = 1 * 4 ^ g := (one_mul _).symm
      _ ≤ 4 * k * (e + 1) * 4 ^ g := Nat.mul_le_mul_right _ this
      _ = _ := by ring
  have card : Fintype.card (LayeredIndex (Fin g) 2) + (4 * k * (4 ^ g * (e + 1)) - 4 ^ g) = 4 * k * (4 ^ g * (e + 1)) := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ← mul_pow, Nat.reduceMul]
    omega
  have hRadiusSmall : ((4 ^ g * (e + 1) : ℕ) : ℝ) * (4 * r) < Real.pi / (32 * ((g + 1)! : ℝ)) := by
    push_cast
    linarith
  have key := X.logHeight_le_of_integral_bounded hA (decay χ hχ) (hSize r hr) hRadiusSmall card L i y 1 (w ^ 4) s ξ hξ κ 1
    ((n : ℂ) ^ 4 * κ' ^ 4) (h₀.trans hy) ((fibre s ξ).trans (funext fun _ => by simp))
    (h₁.trans (funext fun f => by simp [hw, mul_pow, mul_assoc])) fun c => by
      rw [h₀, theta_constant_eq_phase_mul_char hτ.1]
      exact mul_ne_zero (Complex.exp_ne_zero _) (ne c)
  have hC : (logHeightComparisonConstant (combinedSystemBound (G (g + M + A)) (4 * k) 0 (4 ^ g * (e + 1))) : ℝ) ≤
      G' (g + M + k + A + e) := by
    have g₀ := hG.1
    have a₁ : G (g + M + A) ≤ G^[4] (g + M + k + A + e) :=
      g₀.up (i := 1) (g₀.1 (by omega : g + M + A ≤ g + M + k + A + e)) (by norm_num)
    have a₂ : 4 * k ≤ G^[4] (g + M + k + A + e) :=
      g₀.val_prod_le_add (ArithmeticCore.Effective.TranscendenceBasisAlgSize.le_iterate_of_le_thousand g₀ (by norm_num) (by norm_num))
        ((by omega : k ≤ g + M + k + A + e).trans (g₀.le_growth_iterate 3 _))
    have a₃ : 4 ^ g * (e + 1) ≤ G^[4] (g + M + k + A + e) :=
      g₀.val_prod_le_add (g₀.twice_pow_le (ArithmeticCore.Effective.TranscendenceBasisAlgSize.le_iterate_of_le_thousand g₀ (by norm_num) (by norm_num))
          ((by omega : g ≤ g + M + k + A + e).trans (g₀.le_growth_iterate 2 _)))
        (g₀.val_add_le ((by omega : e ≤ g + M + k + A + e).trans (g₀.le_growth_iterate 2 _))
          (ArithmeticCore.Effective.TranscendenceBasisAlgSize.le_iterate_of_le_thousand g₀ (by norm_num) (by norm_num)))
    have a₄ := ArithmeticCore.Effective.TranscendenceBasisAlgSize.frame_four_arg_le_iterate_12 g₀ a₁ a₂ (Nat.zero_le _) a₃
    exact_mod_cast hG.le (LowerHeightTransfer.dependence_composite_le_iterate_97 g₀ a₄) (by norm_num)
  rw [logHeight_pow, Nat.cast_sub hle] at key
  simp only [CharP.cast_eq_zero, zero_mul, add_zero] at key
  push_cast at key
  have d : (0 : ℝ) ≤ finrank ℚ L := Nat.cast_nonneg _
  have Y := logHeight_nonneg y
  have P : (1 : ℝ) ≤ 4 ^ g := one_le_pow₀ (by norm_num)
  have u : (1 : ℝ) ≤ e + 1 := by linarith [(Nat.cast_nonneg e : (0 : ℝ) ≤ e)]
  generalize (4 : ℝ) ^ g = E at key P
  generalize (e : ℝ) + 1 = U at key u ⊢
  generalize (logHeightComparisonConstant (combinedSystemBound (G (g + M + A)) (4 * k) 0 (4 ^ g * (e + 1))) : ℝ) = C at key hC
  have q : (0 : ℝ) < 4 * E * U := mul_pos (by linarith) (by linarith)
  have v : ((k : ℝ) - 1 / U) * logHeight y * (4 * E * U) = 4 * k * (E * U) * logHeight y - 4 * E * logHeight y := by
    field_simp
  refine le_of_mul_le_mul_right ?_ q
  rw [v]
  have r₁ : C * finrank ℚ L ≤ 4 * E * U * (G' (g + M + k + A + e) * finrank ℚ L) := by
    have : (1 : ℝ) ≤ 4 * E * U := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hC d, mul_nonneg (Nat.cast_nonneg (α := ℝ) (G' (g + M + k + A + e))) d]
  nlinarith

end ArithmeticCore.AbelianHeights2.VectorFiltrationSystem
