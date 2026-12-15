/- Reading edition
Bounds a shifted correlation by a weighted sum of products of scheme values on separated
blocks plus an explicit error for breakpoints and gaps.
-/

module

public import P.Zeta.F.FrobeniusShiftedPairingSum
public import P.Zeta.G.GeometricBlockSpacingAndBreakpoints

@[expose] public section

noncomputable section

open MeasureTheory

namespace ZetaTheory.LogBlockApproximation

open BlockSpacing

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem shifted_correlation_le_block_sum (E : ZeroDensityData2 L) {a₀ : ℝ} (ha : 0 < a₀) {g : (L ≃ₐ[ℚ] L) → ℝ → ℝ} {n J : ℕ}
    {c : ZeroDensityData2.DepthProfile L} {s : (L ≃ₐ[ℚ] L) → Finset ℝ}
    (hg0 : ∀ σ u, 0 ≤ g σ u) (hgn : ∀ σ u, g σ u ≤ n)
    (hsupp : ∀ σ u, g σ u ≠ 0 →
      E.g.β < a₀ * Real.exp (-u) ∧ a₀ * Real.exp (-u) ≤ E.bandScale (E.index7 - E.m₁))
    (hs : ∀ σ, (s σ).card ≤ J)
    (hConstOffBreakpoints : ∀ σ u u', (∀ v ∈ s σ, v < min u u' ∨ max u u' < v) → g σ u = g σ u')
    (hLogInterval : ∀ σ j, j < E.index7 →
      (∀ v ∈ s σ, v < Real.log (a₀ / (E.bandScale j * Real.exp E.bandWidth)) ∨ Real.log (a₀ / E.bandScale j) < v) →
      ∀ μ ∈ E.bandSet j, g σ (Real.log (a₀ / μ)) = c σ j)
    {k : ℕ} (hk : 1 ≤ k) (τ : L ≃ₐ[ℚ] L) :
    ∫ μ in Set.Ioi 0, g τ (Real.log (a₀ / μ) - k * Real.log E.P) * g (E.Frame2 ^ k * τ) (Real.log (a₀ / μ)) ≤
      ∑ j ∈ (Finset.range E.index7).filter (fun j => j + k * E.m₁ < E.index7),
          E.bandWidth * E.bandScale j * (c (E.Frame2 ^ k * τ) j : ℝ) * c τ (j + k * E.m₁) +
        4 * (n : ℝ) ^ 2 * (E.bandScale (E.index7 - E.m₁) / (E.P : ℝ) ^ k) *
          ((J + 1) * E.bandWidth + 1 / ((E.N₁ : ℝ) - 1)) := by
  classical
  set F : L ≃ₐ[ℚ] L := E.Frame2 ^ k * τ with hF
  have hβ : 0 < E.g.β := E.g.betaPos
  have hη : 0 < E.g.η := E.g.etaPos
  have hN2 : (2 : ℝ) ≤ E.N₁ := by exact_mod_cast E.hFiberCondition
  have hN1 : 0 < (E.N₁ : ℝ) - 1 := by linarith
  have hFiveLeP : (5 : ℝ) ≤ E.P := by exact_mod_cast E.primeBound
  have hPPowPos : 0 < (E.P : ℝ) ^ k := pow_pos (by linarith) k
  have hlen : E.g.η ≤ E.bandWidth := by unfold ZeroDensityData2.bandWidth; nlinarith
  have hLenLe : E.bandWidth ≤ E.N₁ * E.g.η := by unfold ZeroDensityData2.bandWidth; nlinarith
  have hLenLeOne : E.bandWidth ≤ 1 := by have := E.hFiberEstimate; linarith
  have hlen0 : 0 < E.bandWidth := lt_of_lt_of_le hη hlen
  have hnNonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hGridPos := block_start_pos E
  set f : ℝ → ℝ := fun μ => g τ (Real.log (a₀ / μ) - k * Real.log E.P) * g F (Real.log (a₀ / μ)) with hProductEq3
  have hfLeSq : ∀ μ, f μ ≤ (n : ℝ) ^ 2 := fun μ => by
    rw [sq]; exact mul_le_mul (hgn _ _) (hgn _ _) (hg0 _ _) hnNonneg
  have hshift : ∀ μ, 0 < μ →
      Real.log (a₀ / μ) - k * Real.log E.P = Real.log (a₀ / ((E.P : ℝ) ^ k * μ)) := by
    intro μ hμ
    rw [Real.log_div ha.ne' hμ.ne', Real.log_div ha.ne' (mul_pos hPPowPos hμ).ne', Real.log_mul hPPowPos.ne' hμ.ne',
      Real.log_pow]
    ring
  have hinv : ∀ x, 0 < x → a₀ * Real.exp (-Real.log (a₀ / x)) = x := by
    intro x hx
    rw [Real.exp_neg, Real.exp_log (div_pos ha hx)]
    field_simp
  have hfSupport : ∀ μ, 0 < μ → f μ ≠ 0 → E.g.β < μ ∧ (E.P : ℝ) ^ k * μ ≤ E.bandScale (E.index7 - E.m₁) := by
    intro μ hμ hfNeZero
    have h1 : g τ (Real.log (a₀ / μ) - k * Real.log E.P) ≠ 0 := fun h => hfNeZero (by simp only [hProductEq3, h, zero_mul])
    have h2 : g F (Real.log (a₀ / μ)) ≠ 0 := fun h => hfNeZero (by simp only [hProductEq3, h, mul_zero])
    have s1 := (hsupp τ _ h1).2
    have s2 := (hsupp F _ h2).1
    rw [hshift μ hμ, hinv _ (by positivity)] at s1
    rw [hinv _ hμ] at s2
    exact ⟨s2, s1⟩
  have hBoundNonneg : 0 ≤ 4 * (n : ℝ) ^ 2 * (E.bandScale (E.index7 - E.m₁) / (E.P : ℝ) ^ k) *
      ((J + 1) * E.bandWidth + 1 / ((E.N₁ : ℝ) - 1)) :=
    mul_nonneg (mul_nonneg (by positivity) (div_nonneg (hGridPos _).le hPPowPos.le))
      (add_nonneg (mul_nonneg (by positivity) hlen0.le) (one_div_nonneg.2 hN1.le))
  have hFilteredSumNonneg : 0 ≤ ∑ j ∈ (Finset.range E.index7).filter (fun j => j + k * E.m₁ < E.index7),
      E.bandWidth * E.bandScale j * (c F j : ℝ) * c τ (j + k * E.m₁) :=
    Finset.sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (mul_nonneg hlen0.le (hGridPos j).le) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  have hStepMulEq : (k + 1) * E.m₁ = k * E.m₁ + E.m₁ := by ring
  have hEAux8 := E.hFiberRange
  by_cases hM : (k + 1) * E.m₁ ≤ E.index7
  swap
  · have hz : ∀ μ ∈ Set.Ioi (0 : ℝ), f μ = 0 := by
      intro μ hμ
      by_contra hfNeZero
      obtain ⟨h1, h2⟩ := hfSupport μ hμ hfNeZero
      have hlt : E.index7 - E.m₁ < 0 + k * E.m₁ := by
        rw [hStepMulEq] at hM; rw [zero_add]
        generalize k * E.m₁ = t at hM ⊢
        omega
      have h3 := block_start_lt_of_lt E hlt
      rw [block_start_add_mul_eq_pow_mul, block_start_zero] at h3
      have := mul_lt_mul_of_pos_left h1 hPPowPos
      linarith
    rw [setIntegral_eq_zero_of_forall_eq_zero hz]
    linarith

  set M := E.index7 - (k + 1) * E.m₁ with hMDef
  have hMk : M + k * E.m₁ = E.index7 - E.m₁ := by
    have h := hM
    rw [hStepMulEq] at h
    rw [hMDef, hStepMulEq]
    generalize k * E.m₁ = t at h ⊢
    omega
  have hMLeBound : M ≤ E.index7 := Nat.sub_le _ _
  set X := E.bandScale M with hX
  have hXPos : 0 < X := hGridPos M
  have hPPowMulXEq : (E.P : ℝ) ^ k * X = E.bandScale (E.index7 - E.m₁) := by rw [← hMk, block_start_add_mul_eq_pow_mul]
  have hDivPPowEqX : E.bandScale (E.index7 - E.m₁) / (E.P : ℝ) ^ k = X := by rw [← hPPowMulXEq]; field_simp
  rw [hDivPPowEqX]
  set avoidsWindow : (L ≃ₐ[ℚ] L) → ℕ → Prop := fun σ i => ∀ v ∈ s σ,
    v < Real.log (a₀ / (E.bandScale i * Real.exp E.bandWidth)) ∨ Real.log (a₀ / E.bandScale i) < v with hAvoidsWindowDef
  set G := (Finset.range M).filter (fun j => avoidsWindow F j ∧ avoidsWindow τ (j + k * E.m₁)) with hG
  set badSet := (Finset.range M).filter (fun j => ¬(avoidsWindow F j ∧ avoidsWindow τ (j + k * E.m₁))) with hIntermediate8
  have hShiftLt : ∀ j, j < M → j < E.index7 ∧ j + k * E.m₁ < E.index7 := by
    intro j hj
    have := Nat.sub_le E.index7 E.m₁
    have h2 := hMk
    generalize k * E.m₁ = t at h2 ⊢
    constructor <;> omega
  have hOneLtExpLen : 1 < Real.exp E.bandWidth := by linarith [Real.add_one_le_exp E.bandWidth]
  have hCardLeTwoJ : (badSet.card : ℝ) ≤ 2 * J := by
    have hc : badSet.card ≤ J + J :=
      (card_bad_shifted_intervals_le_add_card E ha (s F) (s τ) (k * E.m₁) M).trans (add_le_add (hs F) (hs τ))
    have : (badSet.card : ℝ) ≤ ((J + J : ℕ) : ℝ) := by exact_mod_cast hc
    push_cast at this; linarith
  have hCountLeN : ∀ j ∈ G, (c F j : ℝ) ≤ n ∧ (c τ (j + k * E.m₁) : ℝ) ≤ n := by
    intro j hj
    obtain ⟨hIndexLtM, hAvoidsF, hAvoidsTau⟩ := Finset.mem_filter.1 hj
    obtain ⟨hj1, hj2⟩ := hShiftLt j (Finset.mem_range.1 hIndexLtM)
    have hmem : ∀ i, E.bandScale i * Real.exp E.bandWidth ∈ E.bandSet i := fun i => by
      rw [block_eq_Ioc]
      exact ⟨by have := mul_lt_mul_of_pos_left hOneLtExpLen (hGridPos i); linarith, le_rfl⟩
    exact ⟨by rw [← hLogInterval F j hj1 hAvoidsF _ (hmem j)]; exact hgn _ _,
      by rw [← hLogInterval τ _ hj2 hAvoidsTau _ (hmem _)]; exact hgn _ _⟩

  have hind : ∀ a b C : ℝ, Integrable ((Set.Ioc a b).indicator (fun _ : ℝ => C)) := fun a b C =>
    (integrableOn_const (hs := measure_Ioc_lt_top.ne)).integrable_indicator measurableSet_Ioc
  have hIntegralIndicatorConst : ∀ a b C : ℝ, a ≤ b → ∫ x, (Set.Ioc a b).indicator (fun _ : ℝ => C) x = (b - a) * C :=
    fun a b C hab => by
      rw [integral_indicator_const _ measurableSet_Ioc, Real.volume_real_Ioc_of_le hab, smul_eq_mul]
  have hpe : ∀ j, E.bandScale j ≤ E.bandScale j * Real.exp E.bandWidth := fun j => by
    have := mul_le_mul_of_nonneg_left hOneLtExpLen.le (hGridPos j).le
    linarith
  have hGridStepLe : ∀ j, E.bandScale j * Real.exp E.bandWidth ≤ E.bandScale (j + 1) := fun j => by
    rw [block_start_succ]
    have h3 : 1 ≤ Real.exp E.g.η := by linarith [Real.add_one_le_exp E.g.η]
    have := mul_le_mul_of_nonneg_left h3 (mul_pos (hGridPos j) (Real.exp_pos E.bandWidth)).le
    linarith
  set S1 : ℝ → ℝ := fun μ => ∑ j ∈ G, (Set.Ioc (E.bandScale j) (E.bandScale j * Real.exp E.bandWidth)).indicator
    (fun _ => (c F j : ℝ) * c τ (j + k * E.m₁)) μ with hS1
  set badSum : ℝ → ℝ := fun μ => ∑ j ∈ badSet, (Set.Ioc (E.bandScale j) (E.bandScale j * Real.exp E.bandWidth)).indicator
    (fun _ => (n : ℝ) ^ 2) μ with hS2
  set gapSum : ℝ → ℝ := fun μ => ∑ j ∈ Finset.range M,
    (Set.Ioc (E.bandScale j * Real.exp E.bandWidth) (E.bandScale (j + 1))).indicator (fun _ => (n : ℝ) ^ 2) μ with hSBound
  have hFirstSumNonneg : ∀ μ, 0 ≤ S1 μ := fun μ => Finset.sum_nonneg fun j _ =>
    Set.indicator_nonneg (fun _ _ => by positivity) _
  have hBadSumNonneg : ∀ μ, 0 ≤ badSum μ := fun μ => Finset.sum_nonneg fun j _ =>
    Set.indicator_nonneg (fun _ _ => by positivity) _
  have hGapSumNonneg : ∀ μ, 0 ≤ gapSum μ := fun μ => Finset.sum_nonneg fun j _ =>
    Set.indicator_nonneg (fun _ _ => by positivity) _
  have hFirstSumIntegrable2 : Integrable S1 := integrable_finset_sum _ fun j _ => hind _ _ _
  have hFirstSumIntegrable : Integrable badSum := integrable_finset_sum _ fun j _ => hind _ _ _
  have hSecondSumIntegrable : Integrable gapSum := integrable_finset_sum _ fun j _ => hind _ _ _
  have hfLeSums : ∀ μ, 0 < μ → f μ ≤ S1 μ + badSum μ + gapSum μ := by
    intro μ hμ
    by_cases hfNeZero : f μ = 0
    · rw [hfNeZero]; linarith [hFirstSumNonneg μ, hBadSumNonneg μ, hGapSumNonneg μ]
    obtain ⟨hBetaLtMu, hMulMuLe⟩ := hfSupport μ hμ hfNeZero
    have hMuLeX : μ ≤ X := by
      rw [← hPPowMulXEq] at hMulMuLe
      exact le_of_mul_le_mul_left hMulMuLe hPPowPos
    have hMNeZero : M ≠ 0 := by
      intro h0
      have : X = E.g.β := by rw [hX, h0, block_start_zero]
      linarith
    have hex : ∃ i, μ ≤ E.bandScale (i + 1) :=
      ⟨M - 1, by rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hMNeZero)]; exact hMuLeX⟩
    have hj1 : μ ≤ E.bandScale (Nat.find hex + 1) := Nat.find_spec hex
    have hj0 : E.bandScale (Nat.find hex) < μ := by
      rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
      · rw [h0, block_start_zero]; exact hBetaLtMu
      · have := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
        rw [Nat.sub_add_cancel hpos] at this
        exact lt_of_not_ge this
    have hIndexLtM : Nat.find hex < M := by
      have := Nat.find_min' hex (show μ ≤ E.bandScale (M - 1 + 1) by
        rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hMNeZero)]; exact hMuLeX)
      omega
    set j := Nat.find hex with hjDef2
    have hjMemRange : j ∈ Finset.range M := Finset.mem_range.2 hIndexLtM
    by_cases hBounds2 : μ ≤ E.bandScale j * Real.exp E.bandWidth
    · have hI : μ ∈ Set.Ioc (E.bandScale j) (E.bandScale j * Real.exp E.bandWidth) := ⟨hj0, hBounds2⟩
      by_cases hgd : avoidsWindow F j ∧ avoidsWindow τ (j + k * E.m₁)
      · have hjMemG : j ∈ G := Finset.mem_filter.2 ⟨hjMemRange, hgd⟩
        obtain ⟨hjLower, hjUpper⟩ := hShiftLt j hIndexLtM
        have e1 : g F (Real.log (a₀ / μ)) = c F j :=
          hLogInterval F j hjLower hgd.1 μ (by rw [block_eq_Ioc]; exact hI)
        have hI' : (E.P : ℝ) ^ k * μ ∈ E.bandSet (j + k * E.m₁) := by
          rw [block_eq_Ioc, block_start_add_mul_eq_pow_mul]
          exact ⟨mul_lt_mul_of_pos_left hj0 hPPowPos, by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hBounds2 hPPowPos.le⟩
        have e2 : g τ (Real.log (a₀ / μ) - k * Real.log E.P) = c τ (j + k * E.m₁) := by
          rw [hshift μ hμ]; exact hLogInterval τ _ hjUpper hgd.2 _ hI'
        have hfμ : f μ = (c F j : ℝ) * c τ (j + k * E.m₁) := by
          simp only [hProductEq3, e1, e2]; ring
        have hle : f μ ≤ S1 μ := by
          rw [hfμ, hS1]
          calc (c F j : ℝ) * c τ (j + k * E.m₁)
              = (Set.Ioc (E.bandScale j) (E.bandScale j * Real.exp E.bandWidth)).indicator
                  (fun _ => (c F j : ℝ) * c τ (j + k * E.m₁)) μ := by rw [Set.indicator_of_mem hI]
            _ ≤ _ := Finset.single_le_sum (f := fun i => (Set.Ioc (E.bandScale i)
                  (E.bandScale i * Real.exp E.bandWidth)).indicator (fun _ => (c F i : ℝ) * c τ (i + k * E.m₁)) μ)
                (fun i _ => Set.indicator_nonneg (fun _ _ => by positivity) _) hjMemG
        linarith [hBadSumNonneg μ, hGapSumNonneg μ]
      · have hjMemBad : j ∈ badSet := Finset.mem_filter.2 ⟨hjMemRange, hgd⟩
        have hle : (n : ℝ) ^ 2 ≤ badSum μ := by
          rw [hS2]
          calc (n : ℝ) ^ 2 = (Set.Ioc (E.bandScale j) (E.bandScale j * Real.exp E.bandWidth)).indicator
                  (fun _ => (n : ℝ) ^ 2) μ := by rw [Set.indicator_of_mem hI]
            _ ≤ _ := Finset.single_le_sum (f := fun i => (Set.Ioc (E.bandScale i)
                  (E.bandScale i * Real.exp E.bandWidth)).indicator (fun _ => (n : ℝ) ^ 2) μ)
                (fun i _ => Set.indicator_nonneg (fun _ _ => by positivity) _) hjMemBad
        linarith [hfLeSq μ, hFirstSumNonneg μ, hGapSumNonneg μ]
    · have hMuMemGap : μ ∈ Set.Ioc (E.bandScale j * Real.exp E.bandWidth) (E.bandScale (j + 1)) := ⟨lt_of_not_ge hBounds2, hj1⟩
      have hle : (n : ℝ) ^ 2 ≤ gapSum μ := by
        rw [hSBound]
        calc (n : ℝ) ^ 2 = (Set.Ioc (E.bandScale j * Real.exp E.bandWidth) (E.bandScale (j + 1))).indicator
                (fun _ => (n : ℝ) ^ 2) μ := by rw [Set.indicator_of_mem hMuMemGap]
          _ ≤ _ := Finset.single_le_sum (f := fun i => (Set.Ioc (E.bandScale i * Real.exp E.bandWidth)
                (E.bandScale (i + 1))).indicator (fun _ => (n : ℝ) ^ 2) μ)
              (fun i _ => Set.indicator_nonneg (fun _ _ => by positivity) _) hjMemRange
      linarith [hfLeSq μ, hFirstSumNonneg μ, hBadSumNonneg μ]

  have hfNonneg : ∀ μ, 0 ≤ f μ := fun μ => mul_nonneg (hg0 _ _) (hg0 _ _)
  have hTotalSumIntegrable : Integrable (fun μ => S1 μ + badSum μ + gapSum μ) := (hFirstSumIntegrable2.add hFirstSumIntegrable).add hSecondSumIntegrable
  have hIntFLeIntSum : ∫ μ in Set.Ioi 0, f μ ≤ ∫ μ in Set.Ioi 0, (S1 μ + badSum μ + gapSum μ) :=
    integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => hfNonneg μ) hTotalSumIntegrable.integrableOn
      (ae_restrict_of_forall_mem measurableSet_Ioi fun μ hμ => hfLeSums μ hμ)
  have hIntIoiLeInt : ∫ μ in Set.Ioi 0, (S1 μ + badSum μ + gapSum μ) ≤ ∫ μ, (S1 μ + badSum μ + gapSum μ) :=
    setIntegral_le_integral hTotalSumIntegrable
      (Filter.Eventually.of_forall fun μ => by
        show (0 : ℝ) ≤ S1 μ + badSum μ + gapSum μ
        linarith [hFirstSumNonneg μ, hBadSumNonneg μ, hGapSumNonneg μ])
  have hsplit : ∫ μ, (S1 μ + badSum μ + gapSum μ) = (∫ μ, S1 μ) + (∫ μ, badSum μ) + ∫ μ, gapSum μ := by
    have e1 := integral_add (hFirstSumIntegrable2.add hFirstSumIntegrable) hSecondSumIntegrable
    have e2 := integral_add hFirstSumIntegrable2 hFirstSumIntegrable
    simp only [Pi.add_apply] at e1 e2
    rw [e1, e2]
  have hI1 : ∫ μ, S1 μ = ∑ j ∈ G, (E.bandScale j * Real.exp E.bandWidth - E.bandScale j) *
      ((c F j : ℝ) * c τ (j + k * E.m₁)) := by
    simp only [hS1]
    rw [integral_finset_sum _ fun j _ => hind _ _ _]
    exact Finset.sum_congr rfl fun j _ => hIntegralIndicatorConst _ _ _ (hpe j)
  have hI2 : ∫ μ, badSum μ = ∑ j ∈ badSet, (E.bandScale j * Real.exp E.bandWidth - E.bandScale j) * (n : ℝ) ^ 2 := by
    simp only [hS2]
    rw [integral_finset_sum _ fun j _ => hind _ _ _]
    exact Finset.sum_congr rfl fun j _ => hIntegralIndicatorConst _ _ _ (hpe j)
  have hIntGapSumEq : ∫ μ, gapSum μ = ∑ j ∈ Finset.range M,
      (E.bandScale (j + 1) - E.bandScale j * Real.exp E.bandWidth) * (n : ℝ) ^ 2 := by
    simp only [hSBound]
    rw [integral_finset_sum _ fun j _ => hind _ _ _]
    exact Finset.sum_congr rfl fun j _ => hIntegralIndicatorConst _ _ _ (hGridStepLe j)
  set gridSum := ∑ j ∈ Finset.range M, E.bandScale j with hS3
  have hGridSumNonneg : 0 ≤ gridSum := Finset.sum_nonneg fun j _ => (hGridPos j).le
  have hTelescopeEq : (Real.exp E.bandWidth * Real.exp E.g.η - 1) * gridSum = X - E.g.β := block_start_sum_telescopes E M
  have hr : E.N₁ * E.g.η ≤ Real.exp E.bandWidth * Real.exp E.g.η - 1 := by
    rw [← Real.exp_add]
    have e : E.bandWidth + E.g.η = E.N₁ * E.g.η := by unfold ZeroDensityData2.bandWidth; ring
    have := Real.add_one_le_exp (E.bandWidth + E.g.η)
    linarith
  have hScaledGridSumLeX : (E.N₁ : ℝ) * E.g.η * gridSum ≤ X := by
    have := mul_le_mul_of_nonneg_right hr hGridSumNonneg
    linarith
  have hEtaGridSumLe : E.g.η * gridSum ≤ X / ((E.N₁ : ℝ) - 1) := by
    rw [le_div_iff₀ hN1]
    have h0 := mul_nonneg hη.le hGridSumNonneg
    have e : E.g.η * gridSum * ((E.N₁ : ℝ) - 1) = (E.N₁ : ℝ) * E.g.η * gridSum - E.g.η * gridSum := by ring
    rw [e]
    linarith
  have hExpSubOneLe : Real.exp E.bandWidth - 1 ≤ E.bandWidth + E.bandWidth ^ 2 := by
    have := Real.abs_exp_sub_one_sub_id_le (x := E.bandWidth) (by rw [abs_of_pos hlen0]; exact hLenLeOne)
    linarith [le_abs_self (Real.exp E.bandWidth - 1 - E.bandWidth)]

  have hGoodSumLe : ∑ j ∈ G, (E.bandScale j * Real.exp E.bandWidth - E.bandScale j) * ((c F j : ℝ) * c τ (j + k * E.m₁)) ≤
      ∑ j ∈ (Finset.range E.index7).filter (fun j => j + k * E.m₁ < E.index7),
        E.bandWidth * E.bandScale j * (c F j : ℝ) * c τ (j + k * E.m₁) + (n : ℝ) ^ 2 * X * E.bandWidth := by
    have hper : ∀ j ∈ G, (E.bandScale j * Real.exp E.bandWidth - E.bandScale j) * ((c F j : ℝ) * c τ (j + k * E.m₁)) ≤
        E.bandWidth * E.bandScale j * (c F j : ℝ) * c τ (j + k * E.m₁) + E.bandWidth ^ 2 * (n : ℝ) ^ 2 * E.bandScale j := by
      intro j hj
      obtain ⟨h1, h2⟩ := hCountLeN j hj
      have ha' := (hGridPos j).le
      have hcc : (c F j : ℝ) * c τ (j + k * E.m₁) ≤ (n : ℝ) ^ 2 := by
        rw [sq]; exact mul_le_mul h1 h2 (Nat.cast_nonneg _) hnNonneg
      have hCountProdNonneg : 0 ≤ (c F j : ℝ) * c τ (j + k * E.m₁) := by positivity
      have hMulLe35 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hExpSubOneLe ha') hCountProdNonneg
      have complement_mul_add := mul_le_mul_of_nonneg_left hcc (mul_nonneg (sq_nonneg E.bandWidth) ha')
      linarith
    have hsub : G ⊆ (Finset.range E.index7).filter (fun j => j + k * E.m₁ < E.index7) := by
      intro j hj
      obtain ⟨hIndexLtM, -⟩ := Finset.mem_filter.1 hj
      obtain ⟨h1, h2⟩ := hShiftLt j (Finset.mem_range.1 hIndexLtM)
      exact Finset.mem_filter.2 ⟨Finset.mem_range.2 h1, h2⟩
    have hs1 := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ =>
      mul_nonneg (mul_nonneg (mul_nonneg hlen0.le (hGridPos j).le) (Nat.cast_nonneg (c F j)))
        (Nat.cast_nonneg (c τ (j + k * E.m₁))))
    have hGoodGridSumLe : ∑ j ∈ G, E.bandScale j ≤ gridSum :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun j _ _ => (hGridPos j).le)
    have hLenSqGridSumLe : E.bandWidth ^ 2 * gridSum ≤ E.bandWidth * X := by
      have a0 := mul_le_mul_of_nonneg_right hLenLe hGridSumNonneg
      have a1 := mul_le_mul_of_nonneg_left a0 hlen0.le
      have a2 := mul_le_mul_of_nonneg_left hScaledGridSumLeX hlen0.le
      linarith
    have hMulLenSqNSqLe := mul_le_mul_of_nonneg_left hGoodGridSumLe (mul_nonneg (sq_nonneg E.bandWidth) (sq_nonneg (n : ℝ)))
    have hMulNSqLe := mul_le_mul_of_nonneg_left hLenSqGridSumLe (sq_nonneg (n : ℝ))
    calc _ ≤ ∑ j ∈ G, (E.bandWidth * E.bandScale j * (c F j : ℝ) * c τ (j + k * E.m₁) +
            E.bandWidth ^ 2 * (n : ℝ) ^ 2 * E.bandScale j) := Finset.sum_le_sum hper
      _ = ∑ j ∈ G, E.bandWidth * E.bandScale j * (c F j : ℝ) * c τ (j + k * E.m₁) +
            E.bandWidth ^ 2 * (n : ℝ) ^ 2 * ∑ j ∈ G, E.bandScale j := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ _ := by linarith
  have hBadSumLe : ∑ j ∈ badSet, (E.bandScale j * Real.exp E.bandWidth - E.bandScale j) * (n : ℝ) ^ 2 ≤
      2 * J * (2 * E.bandWidth * X * (n : ℝ) ^ 2) := by
    have hBadTermNonneg : 0 ≤ 2 * E.bandWidth * X * (n : ℝ) ^ 2 :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hlen0.le) hXPos.le) (sq_nonneg _)
    have hper : ∀ j ∈ badSet, (E.bandScale j * Real.exp E.bandWidth - E.bandScale j) * (n : ℝ) ^ 2 ≤
        2 * E.bandWidth * X * (n : ℝ) ^ 2 := by
      intro j hj
      have hIndexLtM := Finset.mem_range.1 (Finset.mem_filter.1 hj).1
      have hGridLeX : E.bandScale j ≤ X := block_start_le_of_le E hIndexLtM.le
      have hMulLe35 := mul_le_mul_of_nonneg_left hExpSubOneLe (hGridPos j).le
      have hsq : E.bandWidth ^ 2 ≤ E.bandWidth := by
        have := mul_le_mul_of_nonneg_left hLenLeOne hlen0.le
        linarith
      have complement_mul_add : E.bandScale j * (E.bandWidth + E.bandWidth ^ 2) ≤ X * (2 * E.bandWidth) :=
        mul_le_mul hGridLeX (by linarith) (add_nonneg hlen0.le (sq_nonneg _)) hXPos.le
      have hGridStepDiffLe : E.bandScale j * Real.exp E.bandWidth - E.bandScale j ≤ 2 * E.bandWidth * X := by linarith
      exact mul_le_mul_of_nonneg_right hGridStepDiffLe (sq_nonneg _)
    calc _ ≤ ∑ _j ∈ badSet, 2 * E.bandWidth * X * (n : ℝ) ^ 2 := Finset.sum_le_sum hper
      _ = badSet.card * (2 * E.bandWidth * X * (n : ℝ) ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hCardLeTwoJ hBadTermNonneg
  have hGapSumLe : ∑ j ∈ Finset.range M, (E.bandScale (j + 1) - E.bandScale j * Real.exp E.bandWidth) * (n : ℝ) ^ 2 ≤
      (n : ℝ) ^ 2 * (X / ((E.N₁ : ℝ) - 1) + E.bandWidth * X) := by
    have hper : ∀ j ∈ Finset.range M, (E.bandScale (j + 1) - E.bandScale j * Real.exp E.bandWidth) * (n : ℝ) ^ 2 ≤
        E.g.η * (Real.exp E.bandWidth * Real.exp E.g.η) * (n : ℝ) ^ 2 * E.bandScale j := by
      intro j _
      have h4 : 0 < E.bandScale j * Real.exp E.bandWidth := mul_pos (hGridPos j) (Real.exp_pos _)
      have q := mul_le_mul_of_nonneg_left (exp_sub_one_le_mul_exp E.g.η) h4.le
      have q' : E.bandScale (j + 1) - E.bandScale j * Real.exp E.bandWidth ≤
          E.g.η * (Real.exp E.bandWidth * Real.exp E.g.η) * E.bandScale j := by
        rw [block_start_succ]; linarith
      have := mul_le_mul_of_nonneg_right q' (sq_nonneg (n : ℝ))
      linarith
    have hsum : ∑ j ∈ Finset.range M, E.g.η * (Real.exp E.bandWidth * Real.exp E.g.η) * (n : ℝ) ^ 2 * E.bandScale j =
        E.g.η * (Real.exp E.bandWidth * Real.exp E.g.η) * (n : ℝ) ^ 2 * gridSum := by
      rw [hS3, Finset.mul_sum]
    have hrS : (Real.exp E.bandWidth * Real.exp E.g.η) * gridSum ≤ gridSum + X := by linarith
    have hEtaXLeLenX : E.g.η * X ≤ E.bandWidth * X := mul_le_mul_of_nonneg_right hlen hXPos.le
    have c1 := mul_le_mul_of_nonneg_left hrS (mul_nonneg hη.le (sq_nonneg (n : ℝ)))
    have c2 := mul_le_mul_of_nonneg_left (add_le_add hEtaGridSumLe hEtaXLeLenX) (sq_nonneg (n : ℝ))
    calc _ ≤ _ := Finset.sum_le_sum hper
      _ = _ := hsum
      _ ≤ _ := by linarith
  have hNSqXLenNonneg : 0 ≤ (n : ℝ) ^ 2 * X * E.bandWidth := mul_nonneg (mul_nonneg (sq_nonneg _) hXPos.le) hlen0.le
  have hNSqXDivNonneg : 0 ≤ (n : ℝ) ^ 2 * (X / ((E.N₁ : ℝ) - 1)) :=
    mul_nonneg (sq_nonneg _) (div_nonneg hXPos.le hN1.le)
  have hq3 : X / ((E.N₁ : ℝ) - 1) = X * (1 / ((E.N₁ : ℝ) - 1)) := by ring
  calc ∫ μ in Set.Ioi 0, f μ ≤ ∫ μ, (S1 μ + badSum μ + gapSum μ) := hIntFLeIntSum.trans hIntIoiLeInt
    _ = _ := by rw [hsplit, hI1, hI2, hIntGapSumEq]
    _ ≤ _ := by rw [hq3] at hGapSumLe hNSqXDivNonneg; linarith

end ZetaTheory.LogBlockApproximation
