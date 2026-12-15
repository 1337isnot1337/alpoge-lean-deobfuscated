/- Reading edition
Extracts divisorial forms from family conditions and shows that a projective height bound
with log power error implies the imported Bombieri–Lang type statement.
-/

import P.Arithmetic.M.MainExplicitBoundStatements
import P.Arithmetic.B.BoundedPresentationsOfLogForms
import P.Arithmetic.P.PairHeightTransferPreliminaries
import P.Vojta.B.BombieriLangFromChartHeightBounds

namespace ArithmeticCore.EffectiveTranscendence
open StatementData NumberField Module ArithmeticCore.V ArithmeticCore.ProofSteps ArithmeticCore.EffectiveHeights.LiftedPairHeightBounds

theorem is_divisorial_form_of_family {P : Pair} {m k t N : ℕ} {u : Fin t → P.K} {f : Fin N → P.K}
    (h : EffectiveHeights.IsGaussianWitness P m k u f) (i : Fin N) : IsDivisorialForm2 P m k (f i) := fun O b hO hx =>
  have ⟨I, h₁, h₂, h₃⟩ := h O b (fun q => hO.1 q) hx
  ⟨u ∘ I, h₁, h₂ i, h₃⟩

theorem is_divisorial_form_of_pair_form {P : Pair} {m k : ℕ} {f : P.K} (h : P.IsLogForm2 m k f) :
    IsDivisorialForm2 P m k f :=
  have ⟨_, _, _, _, _, _, _, hu⟩ := EffectiveHeights.log_form_bounded_presentation P m k 1 (fun _ => f) fun _ => h
  is_divisorial_form_of_family hu 0

theorem bombieri_lang_of_projective_bound {B : ℕ → ℕ}
    (h : ProjectiveHeightBound3 (fun g _ => B g) fun g d L => logPowerErrorBound (B g) d L) : SchemeSetting2.ImportedBombieriLang := by
  refine SchemeSetting2.bombieri_lang_of_chart_height (fun b => ∑ g ∈ Finset.range (b + 1), B g * (b + 1) ^ B g) ?_
  have le : ∀ g b, g ≤ b → B g * (b + 1) ^ B g ≤ ∑ g ∈ Finset.range (b + 1), B g * (b + 1) ^ B g := fun g b hg =>
    Finset.single_le_sum (f := fun g => B g * (b + 1) ^ B g) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hg))
  intro g k _ _ θ V b hb n m T f w t hθ hg ht hw hf hPowLe F _ _ _ x hx hxb
  refine (h g k θ V b hb n m T f hθ hg ht hw hf hPowLe F x hx hxb).imp
    (exceptional_mono ((Nat.le_mul_of_pos_right _ (by positivity)).trans (le g g le_rfl))) fun h => h.trans ?_
  have hL := log_abs_discr_nonneg36 F
  have hd : (1 : ℝ) ≤ finrank ℚ F := Nat.one_le_cast.2 finrank_pos
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (le g _ (Nat.le_add_right g _))) (by positivity))
  generalize finrank ℚ F = d at hd ⊢
  generalize Real.log |(discr F : ℝ)| = L at hL ⊢
  have hg₀ : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have h₁ : (1 + Real.log d) ^ B g ≤ (g + d + 1 : ℝ) ^ B g :=
    pow_le_pow_left₀ (add_nonneg zero_le_one (Real.log_nonneg hd))
      (by have := Real.log_le_self (zero_le_one.trans hd); linarith) _
  have h₂ : L / d ≤ (g + d + 1 : ℝ) ^ B g * L :=
    (div_le_self hL hd).trans (le_mul_of_one_le_left hL (one_le_pow₀ (by linarith)))
  simp only [logPowerErrorBound]
  push_cast
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)

end ArithmeticCore.EffectiveTranscendence
