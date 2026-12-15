/- Reading edition
Bounds the scaled density between m divided by 2000 log m and m, then derives quartic
kernel estimates for finite sums and an aggregate size bound.
-/

module
public import P.AuxiliaryBounds.T.TilingProfilesAndDepthRatios

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
open ZeroEstimates.RectangleRepresentation

def scaledDensity (m : ℕ) : ℝ := rectangleScale (blockParam m) / (96 * profileHeightBound (blockParam m))

private theorem boxSize_bounds {m : ℕ} (hm : 12 ≤ m) :
    12 ≤ rectangleScale (blockParam m) ∧ rectangleScale (blockParam m) ≤ m ∧ 3 * m ≤ 4 * rectangleScale (blockParam m) := by
  unfold rectangleScale blockParam
  omega

private theorem one_lt_log_boxSize {m : ℕ} (hm : 12 ≤ m) : 1 < Real.log (rectangleScale (blockParam m)) := by
  have h12 : (12 : ℝ) ≤ rectangleScale (blockParam m) := by exact_mod_cast (boxSize_bounds hm).1
  rw [Real.lt_log_iff_exp_lt (by linarith)]
  have := Real.exp_one_lt_d9
  norm_num at this
  linarith

private theorem one_le_logFactor {m : ℕ} (hm : 12 ≤ m) : 1 ≤ profileHeightBound (blockParam m) := by
  unfold profileHeightBound
  linarith [one_lt_log_boxSize hm]

private theorem scaledDensity_nonneg {m : ℕ} (hm : 12 ≤ m) : 0 ≤ scaledDensity m := by
  unfold scaledDensity
  have := one_le_logFactor hm
  positivity

private theorem projectiveLevelBound_le (B₁ : ℕ) (c μ : ℝ) (hB : 1 ≤ rectangleScale B₁) :
    importedProjectiveLevelBound B₁ c μ ≤ rectangleScale B₁ := by
  unfold importedProjectiveLevelBound aboveThresholdCount
  refine max_le hB ?_
  exact (Finset.card_filter_le _ _).trans (Finset.card_range _).le

private theorem sum_range_succ_eq_Icc (f : ℕ → ℝ) (A : ℕ) :
    ∑ a ∈ Finset.range A, f (a + 1) = ∑ a ∈ Finset.Icc 1 A, f a := by
  induction A with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, Finset.sum_Icc_succ_top (by omega)]

private theorem two_le_reducedIndex {m : ℕ} (hm : 12 ≤ m) : 2 ≤ blockParam m := by
  unfold blockParam; omega

private theorem boxSize_two_le_and_le {m : ℕ} (hm : 12 ≤ m) :
    (2 : ℝ) ≤ rectangleScale (blockParam m) ∧ (rectangleScale (blockParam m) : ℝ) ≤ m := by
  have h1 : 2 ≤ rectangleScale (blockParam m) := by unfold rectangleScale blockParam; omega
  have h2 : rectangleScale (blockParam m) ≤ m := by unfold rectangleScale blockParam; omega
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

private theorem one_lt_logFactor {m : ℕ} (hm : 12 ≤ m) : 1 < profileHeightBound (blockParam m) := by
  unfold profileHeightBound
  have h2 := (boxSize_two_le_and_le hm).1
  have hl : Real.log 2 ≤ Real.log (rectangleScale (blockParam m)) := Real.log_le_log (by norm_num) h2
  have := Real.log_two_gt_d9
  linarith

private theorem cells_not_mem_both (g : ExtendedGridPoint) {x : ℝ} {i j : ℕ} (hij : i < j) (hi : x ∈ g.windowBand i)
    (hj : x ∈ g.windowBand j) : False := by
  simp only [ExtendedGridPoint.windowBand, Set.mem_Ioc] at hi hj
  have h1 : ((i : ℝ) + 1) * g.η ≤ (j : ℝ) * g.η :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hij) g.eta_pos.le
  have h2 : g.β * Real.exp (((i : ℝ) + 1) * g.η) ≤ g.β * Real.exp ((j : ℝ) * g.η) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h1) g.beta_pos.le
  linarith [hi.2, hj.1]

private theorem sum_indicator_le_of_cell_bound (g : ExtendedGridPoint) {x C : ℝ} (hC : 0 ≤ C) (S : ℕ → ℝ)
    (hS : ∀ i < g.K, x ∈ g.windowBand i → S i ≤ C) :
    ∑ i ∈ Finset.range g.K, S i * (g.windowBand i).indicator 1 x ≤ C := by
  by_cases hex : ∃ i ∈ Finset.range g.K, x ∈ g.windowBand i
  · obtain ⟨i, hi, hx⟩ := hex
    rw [Finset.sum_eq_single_of_mem i hi]
    · rw [Set.indicator_of_mem hx, Pi.one_apply, mul_one]
      exact hS i (Finset.mem_range.1 hi) hx
    · intro j _ hji
      have hxj : x ∉ g.windowBand j := by
        intro hxj
        rcases lt_or_gt_of_ne hji with h' | h'
        · exact cells_not_mem_both g h' hxj hx
        · exact cells_not_mem_both g h' hx hxj
      rw [Set.indicator_of_notMem hxj, mul_zero]
  · push Not at hex
    rw [Finset.sum_eq_zero]
    · exact hC
    · intro i hi
      rw [Set.indicator_of_notMem (hex i hi), mul_zero]

variable {g : ExtendedGridPoint} {L m A k : ℕ} {wd : ℝ} {r : ℕ → ℝ} {iA tA : ℕ → ℕ} (h : TilingParams g L m A k wd r iA tA)
include h

theorem scaledDensity_bounds : (m : ℝ) / (2000 * Real.log m) ≤ scaledDensity m ∧ scaledDensity m ≤ m := by
  have hm := h.m_ge
  obtain ⟨h12, hle, hThreeLe⟩ := boxSize_bounds hm
  have hTwelveLe : (12 : ℝ) ≤ rectangleScale (blockParam m) := by exact_mod_cast h12
  have hLeM : (rectangleScale (blockParam m) : ℝ) ≤ m := by exact_mod_cast hle
  have hThreeMLe : 3 * (m : ℝ) ≤ 4 * rectangleScale (blockParam m) := by exact_mod_cast hThreeLe
  have hAux := one_lt_log_boxSize hm
  have hLogLe : Real.log (rectangleScale (blockParam m)) ≤ Real.log m := Real.log_le_log (by linarith) hLeM
  have hm0 : (0 : ℝ) < m := by linarith
  unfold scaledDensity profileHeightBound
  constructor
  · have hLogPos : 0 < Real.log m := by linarith
    rw [div_le_div_iff₀ (by positivity)  (by positivity)]
    have h1 : (m : ℝ) * (96 * (6 * Real.log (rectangleScale (blockParam m)))) ≤
        m * (96 * (6 * Real.log m)) :=   by gcongr
    nlinarith [mul_le_mul_of_nonneg_right hThreeMLe (by linarith : (0 : ℝ) ≤ Real.log m)]
  · rw [div_le_iff₀ (by positivity)]
    nlinarith

theorem lower_sum_estimate {α : ℕ} (hα : α < A) {μ : ℝ} (hμ : 2 * g.scaledLevel2 L ≤ μ) :
    A * scaledDensity m * quarticKernel (μ / wd) - 100 * A ≤
      ∑ a ∈ Finset.range A, depthRatio m A wd (r α) a (r α * μ) := by
  have hm := h.m_ge
  have hA1 : (1 : ℝ) ≤ A := by exact_mod_cast h.hOneLeA4
  have hMLeA4 : (m : ℝ) ≤ A := by exact_mod_cast h.hMLeA
  have hVarPos := h.hWdPos2
  have hr := h.hRadiusMem α hα
  have hr0 : r α ≠ 0 := by have := hr.1; intro h0; rw [h0] at this; norm_num at this
  have hj : 0 < g.scaledLevel2 L := by
    unfold ExtendedGridPoint.scaledLevel2 ExtendedGridPoint.levelScale2; exact mul_pos g.beta_pos (Real.exp_pos _)
  have hy : 0 < μ / wd := div_pos (by linarith) hVarPos
  have hB := two_le_reducedIndex hm
  have hM := boxSize_two_le_and_le hm
  have hPos22 := one_lt_logFactor hm
  have hDepthBound := depth_grid_sum_error_le (B₁ := blockParam m) (A := A) hB (by have := h.hOneLeA4; omega) hy
  set M : ℝ := (rectangleScale (blockParam m) : ℝ) with hMDef
  set Ω : ℝ := profileHeightBound (blockParam m) with hOmegaDef
  set G : ℝ := quarticKernel (μ / wd) with hGEq2
  have hDepthRatioEq : ∀ a, depthRatio m A wd (r α) a (r α * μ) =
      depth (rectangleScale (blockParam m)) (heightGridLevel (blockParam m) A (a + 1)) (μ / wd) / (μ / wd) := by
    intro a
    unfold depthRatio
    rw [mul_div_mul_left μ wd hr0]
  simp_rw [hDepthRatioEq]
  rw [sum_range_succ_eq_Icc (fun a => depth (rectangleScale (blockParam m)) (heightGridLevel (blockParam m) A a) (μ / wd) / (μ / wd)) A]
  set S : ℝ := ∑ a ∈ Finset.Icc 1 A,
    depth (rectangleScale (blockParam m)) (heightGridLevel (blockParam m) A a) (μ / wd) / (μ / wd) with hS4
  have hMulMinLe : (1 + M * Ω / A) * min 1 (1 / (μ / wd)) ≤ 1 + M * Ω / A :=
    mul_le_of_le_one_right (by positivity) (min_le_left _ _)
  have h1 : M / 96 * G - (1 + M * Ω / A) ≤ Ω / A * S := by
    have := (abs_le.mp (hDepthBound.trans hMulMinLe)).1
    linarith
  have hOmegaGtZero : 0 < Ω := by linarith
  have hAPosReal : (0 : ℝ) < A := by linarith
  have hDivLe7 : (A : ℝ) / Ω ≤ A := div_le_self hAPosReal.le hPos22.le
  have key : (A : ℝ) * (M / (96 * Ω)) * G - A / Ω - M = (A / Ω) * (M / 96 * G - (1 + M * Ω / A)) := by
    field_simp
    ring
  have hSRescale : S = (A / Ω) * (Ω / A * S) := by field_simp
  have hk : scaledDensity m = M / (96 * Ω) := rfl
  rw [hk]
  calc (A : ℝ) * (M / (96 * Ω)) * G - 100 * A ≤ A * (M / (96 * Ω)) * G - A / Ω - M := by linarith
    _ = (A / Ω) * (M / 96 * G - (1 + M * Ω / A)) := key
    _ ≤ (A / Ω) * (Ω / A * S) := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = S := hSRescale.symm

theorem upper_sum_estimate {α : ℕ} (hα : α < A) {μ : ℝ} (hμ : 2 * g.scaledLevel2 L ≤ μ) :
    ∑ a ∈ Finset.range A, (tilingTower h α a hα).depthProfile (r α * μ) ≤
      A * scaledDensity m * quarticKernel (μ / wd) + 100 * A := by
  classical
  set B₁ := blockParam m with hBOneDef
  have hm := h.m_ge
  have hB₁ : 2 ≤ B₁ := by simp only [hBOneDef, blockParam]; omega
  have hmw : rectangleScale B₁ ≤ m := by simp only [hBOneDef, blockParam, rectangleScale]; omega
  have hTwelveLeM : 12 ≤ rectangleScale B₁ := by simp only [hBOneDef, blockParam, rectangleScale]; omega
  have hMLeA2 : rectangleScale B₁ ≤ A := hmw.trans h.hMLeA
  have hOneLeOmega : 1 ≤ profileHeightBound B₁ := by
    unfold profileHeightBound
    have h12 : (12 : ℝ) ≤ rectangleScale B₁ := by exact_mod_cast hTwelveLeM
    have he : Real.exp 1 ≤ rectangleScale B₁ := by have := Real.exp_one_lt_d9; linarith
    have := Real.log_le_log (Real.exp_pos 1) he
    rw [Real.log_exp] at this
    linarith
  have hPos22 : 0 < profileHeightBound B₁ := by linarith
  have hr := h.hRadiusMem α hα
  have hRAlphaPos : 0 < r α := by linarith [hr.1]
  have hβ := g.beta_pos
  have hη := g.eta_pos
  have hBetaLeGridValue : g.β ≤ g.scaledLevel2 L := by
    unfold ExtendedGridPoint.scaledLevel2 ExtendedGridPoint.levelScale2
    have : 1 ≤ Real.exp (L * g.η) := Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) hη.le)
    nlinarith
  have hMuPos : 0 < μ := by linarith
  have hxj : g.scaledLevel2 L < r α * μ := by nlinarith [hr.1]
  have hNotRMulMuLeBeta : ¬ r α * μ ≤ g.β := by linarith
  have hAPosReal : (0 : ℝ) < A := by exact_mod_cast h.hOneLeA4
  have hVarPos := h.hWdPos2
  have hypos : 0 < μ / wd := div_pos hMuPos hVarPos
  have hRatioValueNonneg : 0 ≤ quarticKernel (μ / wd) := quarticKernel_nonneg hypos
  have hRatioValueLeFour : quarticKernel (μ / wd) ≤ 4 := quarticKernel_le_four hypos
  have hMNonneg : (0 : ℝ) ≤ rectangleScale B₁ := Nat.cast_nonneg _
  have hKappaDef : scaledDensity m = rectangleScale B₁ / (96 * profileHeightBound B₁) := rfl
  have hKappaNonneg : 0 ≤ scaledDensity m := by rw [hKappaDef]; positivity
  have hKappaLeMDiv : scaledDensity m ≤ m / 96 := by
    rw [hKappaDef]
    have hMLeMReal : (rectangleScale B₁ : ℝ) ≤ m := by exact_mod_cast hmw
    calc (rectangleScale B₁ : ℝ) / (96 * profileHeightBound B₁) ≤ rectangleScale B₁ / 96 :=
          div_le_div_of_nonneg_left hMNonneg (by norm_num) (by linarith)
      _ ≤ m / 96 := by linarith
  have hUpperBoundNonneg : 0 ≤ A * scaledDensity m * quarticKernel (μ / wd) + 100 * A := by positivity
  simp only [TowerConstants2.depthProfile, hNotRMulMuLeBeta, ↓reduceIte]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul]
  refine sum_indicator_le_of_cell_bound g hUpperBoundNonneg _ ?_
  intro i _ hxi
  have hXiBounds := hxi
  simp only [ExtendedGridPoint.windowBand, Set.mem_Ioc] at hXiBounds
  have hLLeI : L ≤ i := by
    by_contra hc
    push Not at hc
    have h1 : ((i : ℝ) + 1) * g.η ≤ L * g.η :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hc) hη.le
    have h2 := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h1) hβ.le
    unfold ExtendedGridPoint.scaledLevel2 ExtendedGridPoint.levelScale2 at hxj
    linarith [hXiBounds.2]
  have hft : ∀ a, ((tilingTower h α a hα).hConstants2 i : ℝ) = truncatedGridLevel g L m A k wd (r α) (tA α) a i :=
    fun a => rfl
  simp only [hft, truncatedGridLevel, not_lt.2 hLLeI, ↓reduceIte, ← hBOneDef]
  by_cases hLe10 : i < tA α
  · simp only [hLe10, ↓reduceIte]
    set yi := g.β * Real.exp (i * g.η) / (r α * wd) with hyi
    have hrw : 0 < r α * wd := mul_pos hRAlphaPos hVarPos
    have hYiPos : 0 < yi := div_pos (mul_pos hβ (Real.exp_pos _)) hrw
    have hMuDivWdEq : μ / wd = r α * μ / (r α * wd) := (mul_div_mul_left μ wd hRAlphaPos.ne').symm
    have hYiLeRatio : yi ≤ μ / wd := by
      rw [hMuDivWdEq]; exact div_le_div_of_nonneg_right hXiBounds.1.le hrw.le
    have hRatioLeExpMulYi : μ / wd ≤ Real.exp g.η * yi := by
      rw [hMuDivWdEq, hyi, mul_div_assoc', ← mul_assoc, mul_comm (Real.exp g.η) g.β, mul_assoc, ← Real.exp_add]
      apply div_le_div_of_nonneg_right _ hrw.le
      have : (i : ℝ) * g.η + g.η = ((i : ℝ) + 1) * g.η := by ring
      rw [add_comm, this]; exact hXiBounds.2
    have hmono := monotone_mul_quarticKernel hYiLeRatio
    simp only at hmono
    have hYiValueLeExpMul : quarticKernel yi ≤ Real.exp g.η * quarticKernel (μ / wd) := by
      have h3 : μ / wd * quarticKernel (μ / wd) ≤ Real.exp g.η * yi * quarticKernel (μ / wd) :=
        mul_le_mul_of_nonneg_right hRatioLeExpMulYi hRatioValueNonneg
      have h4 : yi * quarticKernel yi ≤ yi * (Real.exp g.η * quarticKernel (μ / wd)) := by nlinarith
      exact le_of_mul_le_mul_left h4 hYiPos
    have hExpSubOneLe : Real.exp g.η - 1 ≤ 2 * g.η := by
      have := Real.abs_exp_sub_one_le (x := g.η) (by rw [abs_of_pos hη]; linarith [g.etaLe2])
      rw [abs_of_pos hη] at this
      exact (le_abs_self _).trans this
    have hYiValueAddBound : quarticKernel yi ≤ quarticKernel (μ / wd) + 8 * g.η := by
      have : (Real.exp g.η - 1) * quarticKernel (μ / wd) ≤ (2 * g.η) * 4 :=
        mul_le_mul hExpSubOneLe hRatioValueLeFour hRatioValueNonneg (by linarith)
      nlinarith
    rw [sum_range_succ_eq_Icc (fun a => (importedProjectiveLevelBound B₁ (heightGridLevel B₁ A a) yi : ℝ)) A]
    have hk := (abs_le.1 (integer_level_grid_sum_error_le hB₁ hMLeA2 hYiPos)).2
    set S := ∑ a ∈ Finset.Icc 1 A, (importedProjectiveLevelBound B₁ (heightGridLevel B₁ A a) yi : ℝ) with hS
    have hS1 : S ≤ A / profileHeightBound B₁ *
        (rectangleScale B₁ / 96 * quarticKernel yi + 7 * profileHeightBound B₁ + 1) := by
      have e : S = A / profileHeightBound B₁ * (profileHeightBound B₁ / A * S) := by
        field_simp
      rw [e]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have e1 : A / profileHeightBound B₁ * (rectangleScale B₁ / 96 * quarticKernel yi + 7 * profileHeightBound B₁ + 1) =
        A * scaledDensity m * quarticKernel yi + 7 * A + A / profileHeightBound B₁ := by
      rw [hKappaDef]; field_simp
    have e2 : (A : ℝ) / profileHeightBound B₁ ≤ A := div_le_self hAPosReal.le hOneLeOmega
    have hKappaMulEtaLeOne : scaledDensity m * (8 * g.η) ≤ 1 := by
      have := h.hMEtaLeOne
      calc scaledDensity m * (8 * g.η) ≤ m / 96 * (8 * g.η) :=
            mul_le_mul_of_nonneg_right hKappaLeMDiv (by linarith)
        _ ≤ 1 := by nlinarith
    have hScaledYiValueBound : A * scaledDensity m * quarticKernel yi ≤
        A * scaledDensity m * quarticKernel (μ / wd) + A * (scaledDensity m * (8 * g.η)) := by
      have := mul_le_mul_of_nonneg_left hYiValueAddBound (mul_nonneg hAPosReal.le hKappaNonneg)
      linarith
    have hScaledErrorLeA : A * (scaledDensity m * (8 * g.η)) ≤ A * 1 := mul_le_mul_of_nonneg_left hKappaMulEtaLeOne hAPosReal.le
    linarith
  · simp only [hLe10, ↓reduceIte, Nat.cast_zero, Finset.sum_const_zero]
    exact hUpperBoundNonneg

theorem sum_level_counts_le : ∑ a ∈ Finset.range A, (initialLevel m A k a : ℝ) ≤ 4 * A * scaledDensity m + 100 * A := by
  have hm := h.m_ge
  obtain ⟨h12, hle, -⟩ := boxSize_bounds hm
  have hB : 2 ≤ blockParam m := by unfold blockParam; omega
  have hMLeA3 : rectangleScale (blockParam m) ≤ A := hle.trans h.hMLeA
  have hMLeAReal : (rectangleScale (blockParam m) : ℝ) ≤ A := by exact_mod_cast hMLeA3
  have hPos22 := one_le_logFactor hm
  have hκ := scaledDensity_nonneg hm
  have hAPosReal : (0 : ℝ) < A := by exact_mod_cast h.hOneLeA4
  have hk : (0 : ℝ) < k := by exact_mod_cast h.k_pos
  set μs : ℝ := 1 / (2 * (k : ℝ)) with hSimplify2
  have hμs : 0 < μs := by positivity
  set f : ℕ → ℝ := fun a => (importedProjectiveLevelBound (blockParam m) (heightGridLevel (blockParam m) A a) μs : ℝ) with hf
  have hsplit : ∑ a ∈ Finset.range A, (initialLevel m A k a : ℝ) ≤ f 0 + ∑ a ∈ Finset.Icc 1 A, f a := by
    have hsub : Finset.range A ⊆ insert 0 (Finset.Icc 1 A) := by
      intro a ha
      simp only [Finset.mem_range] at ha
      simp only [Finset.mem_insert, Finset.mem_Icc]
      omega
    calc ∑ a ∈ Finset.range A, (initialLevel m A k a : ℝ) = ∑ a ∈ Finset.range A, f a := by
          simp only [hf, initialLevel, hSimplify2]
      _ ≤ ∑ a ∈ insert 0 (Finset.Icc 1 A), f a :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = f 0 + ∑ a ∈ Finset.Icc 1 A, f a := Finset.sum_insert (by simp)
  have hFZeroLeA : f 0 ≤ A := by
    have := projectiveLevelBound_le (blockParam m) (heightGridLevel (blockParam m) A 0) μs (by omega)
    have h' : (f 0 : ℝ) ≤ rectangleScale (blockParam m) := by simp only [hf]; exact_mod_cast this
    linarith
  have key := integer_level_grid_sum_error_le hB hMLeA3 hμs
  have hG := quarticKernel_le_four hμs
  set S := ∑ a ∈ Finset.Icc 1 A, f a with hS
  set Ω := profileHeightBound (blockParam m) with hOmegaDef
  have hOmegaGtZero : 0 < Ω := by linarith
  have hScaledSUpper : Ω / A * S ≤ rectangleScale (blockParam m) / 96 * quarticKernel μs + 7 * Ω + 1 := by
    have := (abs_le.mp key).2
    simp only [hS, hf]
    linarith
  have hSUpper : S ≤ A * scaledDensity m * quarticKernel μs + 7 * A + A / Ω := by
    have e1 : S = A / Ω * (Ω / A * S) := by field_simp
    have e2 : A / Ω * (rectangleScale (blockParam m) / 96 * quarticKernel μs + 7 * Ω + 1) =
        A * scaledDensity m * quarticKernel μs + 7 * A + A / Ω := by
      unfold scaledDensity
      rw [← hOmegaDef]
      field_simp
    rw [e1, ← e2]
    exact mul_le_mul_of_nonneg_left hScaledSUpper (by positivity)
  have hDivLe7 : (A : ℝ) / Ω ≤ A := div_le_self hAPosReal.le hPos22
  have hScaledValueLeFour : (A : ℝ) * scaledDensity m * quarticKernel μs ≤ A * scaledDensity m * 4 :=
    mul_le_mul_of_nonneg_left hG (by positivity)
  linarith

end ZeroEstimates
