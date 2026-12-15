/- Reading edition
Proves elementary facts about iterated growth functions and level divisibility, then
combines transfer, modularity and uniformity hypotheses to derive harmonic separation
together with height bounds at a combined level.
-/

import P.AbelianHeights.M.ModularThetaFormInterfaces
import P.Vojta.G.GrowthIterationAndJumpClosure
import P.Arithmetic.G.GrowthIterationBoundPredicates

noncomputable section
namespace ArithmeticCore.AbelianHeights2.VectorFiltrationSystem
open MvPolynomial ArithmeticCore.V.Vojta NumberField Height Module Fintype PeriodLatticeRealization HeightConstants
open scoped Nat

namespace SeparationHeightsReduction

variable {G : ℕ → ℕ}

theorem lift_iterate (h : Good G) {a : ℕ} (ha : 0 < a) : Lift G^[a] G^[a * 99] :=
  ⟨h.iterate ha, fun b => by rw [Function.iterate_mul]⟩

theorem iterate_le_of_single_lift {G' : ℕ → ℕ} (hIndexJ : IteratedLift 1 G G') {m : ℕ} (hm : m ≤ 10 ^ 9) (b : ℕ) :
    G^[m] b ≤ G' b :=
  (hIndexJ.1.iterate_le_jump (hIndexJ.1.up (hm.trans (hIndexJ.1.billion_le_growth_iterate_three b)) (by norm_num))).trans (hIndexJ.2 b)

theorem le_growth_iterate_of_le (h : Good G) {x b : ℕ} (hx : x ≤ b) (i : ℕ) : x ≤ G^[i] b :=
  hx.trans (h.le_growth_iterate i b)

theorem basic_companion {M₁ : ℕ → ℕ → ℕ} {N : ℕ → ℕ} {g n M : ℕ} (h₁ : 0 < M₁ g n) (hM : 0 < M)
    (hd : combinedLevel3 M₁ N g n ∣ M) : M₁ g n ∣ M ∧ 4 ∣ M ∧ reductionConstant g ≤ M ∧
      4 * (128 * 4 ^ g * (n + 1) * (g + 1)! * N g) ≤ M := by
  have hle := Nat.le_of_dvd hM hd
  unfold combinedLevel3 at hd hle
  refine ⟨(dvd_mul_right _ _).trans hd, ((dvd_mul_right 4 _).trans (dvd_mul_left _ _)).trans hd, ?_⟩
  have := Nat.le_mul_of_pos_left (4 * (reductionConstant g + 128 * 4 ^ g * (n + 1) * (g + 1)! * N g)) h₁
  generalize 128 * 4 ^ g * (n + 1) * (g + 1)! * N g = T at this hle ⊢
  generalize M₁ g n * (4 * (reductionConstant g + T)) = Z at this hle
  omega

end SeparationHeightsReduction

open SeparationHeightsReduction in
theorem separation_heights_assembly : SeparationHeightsReduction := by
  intro hF2 hCover hFAux hCoverSupport hSumAux M₁ N hCompat hGEstimate
  refine ⟨fun g n hg => ⟨Nat.mul_pos (hCompat g n hg).1 (by unfold reductionConstant; positivity),
    fun M hM hd => (hCompat g n hg).2 M hM ((dvd_mul_right _ _).trans hd)⟩, fun G G' hIndexJ => ?_⟩
  have h := hIndexJ.1
  have L₀ : Lift G G^[99] := ⟨h, fun _ => le_rfl⟩
  have L₁ : Lift G^[99] G^[99 * 99] := lift_iterate h (by norm_num)
  have hF := hF2 G G^[99] L₀
  have hS := hSumAux G G^[99] L₀
  refine ⟨fun g n hg => ⟨Nat.mul_pos (hCompat g n hg).1 (by unfold reductionConstant; positivity), ?_⟩,
    fun g n hg => ⟨Nat.mul_pos (hCompat g n hg).1 (by unfold reductionConstant; positivity), ?_⟩⟩
  · intro M hM hd τ hτ L _ _ i y hy s D hDProp
    obtain ⟨-, h₄, hBasicBound3, -⟩ := basic_companion (hCompat g n hg).1 hM hd
    rcases Nat.eq_zero_or_pos (D * (g + 1) + 2 * s) with hk | hk
    · have hs : s = 0 := by omega
      have hD : D = 0 := by
        have : D * (g + 1) = 0 := by omega
        simpa using this
      subst hs hD
      refine ⟨L, inferInstance, inferInstance, Algebra.id L, i, 1, RingHom.ext fun _ => rfl,
        ⟨1, funext fun q => by simp [harmonicProduct]⟩, ?_⟩
      unfold relativeLogHeight3
      simp only [logHeight_one, Module.finrank_self, Nat.cast_one, div_one]
      exact add_nonneg (mul_nonneg (by positivity) (logHeight_nonneg y)) (by positivity)
    · obtain ⟨L', _, _, _, i', w, hi, hw, hh⟩ := hCover G^[99] G^[99 * 99] L₁ hF g M (D * (g + 1) + 2 * s)
        (M ^ (g * D)) (G^[99] (g + M + s + D)) _ _ hBasicBound3 h₄ hk ((hCoverSupport g M hM h₄).2 s D) ((hS g M hM).2 s D)
        τ hτ L i y hy
      refine ⟨L', _, _, _, i', w, hi, hw, hh.trans (add_le_add (le_of_eq (by push_cast; ring))
        (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)))⟩
      have k₁ : D * (g + 1) + 2 * s ≤ G^[99] (g + n + M) :=
        h.up (h.val_add_le (h.val_prod_le_add (le_growth_iterate_of_le h (by omega) 3)
          (h.val_add_le (le_growth_iterate_of_le h (by omega) 2) (ArithmeticCore.Effective.TranscendenceBasisAlgSize.le_iterate_of_le_thousand h (by norm_num) (by norm_num))))
          (h.val_prod_le_add (ArithmeticCore.Effective.TranscendenceBasisAlgSize.le_iterate_of_le_thousand h (by norm_num) (by norm_num)) (le_growth_iterate_of_le h (by omega) 3)))
          (by norm_num)
      have k₂ : G^[99] (g + M + s + D) ≤ G^[99] (g + n + M) := h.iterate_growth_le_tower le_rfl (by omega)
      have k₃ : g + M + (D * (g + 1) + 2 * s) + G^[99] (g + M + s + D) ≤ G^[101] (g + n + M) :=
        h.val_add_le (h.up (h.val_add_le (le_growth_iterate_of_le h (by omega) 99) k₁) (by norm_num)) (h.up k₂ (by norm_num))
      exact_mod_cast (h.iterate_mono_step (99 * 99) k₃).trans (iterate_le_of_single_lift hIndexJ (by norm_num) _)
  · intro M hM hd τ hτ L _ _ i y hy
    obtain ⟨-, h₄, hBasicBound3, hN⟩ := basic_companion (hCompat g n hg).1 hM hd
    have hGResult := hGEstimate g M (by
      have : N g ≤ 128 * 4 ^ g * (n + 1) * (g + 1)! * N g :=
        Nat.le_mul_of_pos_left _ (by positivity)
      omega) h₄
    have hSmallBound : 4 ^ g * (n + 1 : ℝ) * (4 * (N g / M ^ 2 : ℝ)) < Real.pi / (32 * ((g + 1)! : ℝ)) := by
      have hM' : (0 : ℝ) < M := by exact_mod_cast hM
      have hf : (0 : ℝ) < ((g + 1)! : ℝ) := by exact_mod_cast Nat.factorial_pos _
      have hQ : ((128 * 4 ^ g * (n + 1) * (g + 1)! * N g : ℕ) : ℝ) ≤ (M : ℝ) ^ 2 := by
        exact_mod_cast (by omega : 128 * 4 ^ g * (n + 1) * (g + 1)! * N g ≤ M).trans
          (Nat.le_self_pow two_ne_zero M)
      push_cast at hQ
      rw [lt_div_iff₀ (by positivity)]
      have e₁ : 4 ^ g * (n + 1 : ℝ) * (4 * (N g / M ^ 2 : ℝ)) * (32 * ((g + 1)! : ℝ)) =
          128 * 4 ^ g * (n + 1 : ℝ) * ((g + 1)! : ℝ) * N g / M ^ 2 := by
        field_simp
        ring
      rw [e₁]
      calc _ ≤ (1 : ℝ) := (div_le_one (by positivity)).2 hQ
        _ < Real.pi := by linarith [Real.pi_gt_three]
    obtain ⟨hAuxBound, hLow⟩ := hFAux G^[99] G^[99 * 99] L₁ hF g M (g + 2) (M ^ g) (G^[99] (g + M)) _
      (gradientDet M) hBasicBound3 h₄ (by omega) (hCoverSupport g M hM h₄).1 (hS g M hM).1 n _ hGResult hSmallBound τ hτ
    intro D
    refine ⟨hAuxBound, fun w hw => ?_⟩
    refine (le_of_eq (by push_cast; ring)).trans ((hLow L i y w hy hw).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))))
    have k₁ : g + 2 ≤ G^[99] (g + n + M) :=
      h.up (i := 1) ((by omega : g + 2 ≤ g + n + M + 2).trans (h.add_two_le_growth _)) (by norm_num)
    have k₂ : G^[99] (g + M) ≤ G^[99] (g + n + M) := h.iterate_growth_le_tower le_rfl (by omega)
    have k₃ : g + M + (g + 2) + G^[99] (g + M) + n ≤ G^[102] (g + n + M) :=
      h.val_add_le (h.val_add_le (h.val_add_le (le_growth_iterate_of_le h (by omega) 99) k₁) (h.up k₂ (by norm_num)))
        (le_growth_iterate_of_le h (by omega) 101)
    exact_mod_cast (h.iterate_mono_step (99 * 99) k₃).trans (iterate_le_of_single_lift hIndexJ (by norm_num) _)

end ArithmeticCore.AbelianHeights2.VectorFiltrationSystem
