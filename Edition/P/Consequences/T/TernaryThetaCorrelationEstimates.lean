/- Reading edition
Combines positivity and unary theta concentration estimates to control ternary theta
correlations, separating the cases where the acting matrix has zero or nonzero lower-left
entry.
-/

module
public import P.Consequences.T.TernaryThetaWeilInnerProducts
public import P.Consequences.U.UnaryThetaNearOrthogonality
public import P.Consequences.U.UnaryThetaCorrelationHighInTheCusp

@[expose] public section

namespace ArithmeticResults

open Real UpperHalfPlane Matrix
open scoped MatrixGroups

open ThetaTensorEstimates

variable {p : ℕ} [Fact p.Prime]


private theorem theta_weighted_square_sum_pos (hG : UnaryThetaNearOrthogonality) (hp : hugePrimeThreshold ≤ p) {n : ℕ}
    (hn : n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19) {κ : (Fin 3 → ℤ) → ℤ} (hκ : IsTernaryThetaKernel n κ) {τ : ℍ}
    (hτ : τ ∈ ModularGroup.fd) (hy : log p ^ 20 ≤ τ.im) :
    0 < ∑ c, (kernelOnResidues κ c : ℝ) ^ 2 * (∏ i, finiteL2Norm (unaryThetaComponent (p := p) (c i) τ)) ^ 2 := by
  obtain ⟨c0, hc0⟩ := exists_kernel_value_ne_zero hn hκ
  have hs : (kernelOnResidues κ c0 : ℝ) ^ 2 = 1 := by
    rcases kernel_value_sq_zero_or_one hκ c0 with h | h
    · exact absurd (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h) hc0
    · exact_mod_cast h
  have hpos : 0 < ∏ i, finiteL2Norm (unaryThetaComponent (p := p) (c0 i) τ) :=
    Finset.prod_pos fun i _ => Real.sqrt_pos.2 ((hG p τ hp hτ hy).1 (c0 i))
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum
    (f := fun c => (kernelOnResidues κ c : ℝ) ^ 2 * (∏ i, finiteL2Norm (unaryThetaComponent (p := p) (c i) τ)) ^ 2)
    (fun c _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.mem_univ c0))
  rw [hs, one_mul]
  exact pow_pos hpos 2

private theorem theta_weighted_norm_sum_sq_le (κ : (Fin 3 → ℤ) → ℤ) (τ : ℍ) :
    (∑ c, |(kernelOnResidues κ c : ℝ)| * ∏ i, finiteL2Norm (unaryThetaComponent (p := p) (c i) τ)) ^ 2 ≤
      48 ^ 3 * ∑ c, (kernelOnResidues κ c : ℝ) ^ 2 * (∏ i, finiteL2Norm (unaryThetaComponent (p := p) (c i) τ)) ^ 2 := by
  have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
    (f := fun c : Fin 3 → ZMod 48 =>
      |(kernelOnResidues κ c : ℝ)| * ∏ i, finiteL2Norm (unaryThetaComponent (p := p) (c i) τ))
  have hcard : ((Finset.univ : Finset (Fin 3 → ZMod 48)).card : ℝ) = 48 ^ 3 := by
    rw [Finset.card_univ, Fintype.card_pi, Finset.prod_const, ZMod.card, Finset.card_univ,
      Fintype.card_fin]
    norm_num
  rw [hcard] at h
  refine h.trans (le_of_eq ?_)
  congr 1
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [mul_pow, sq_abs]

private theorem theta_correlation_upper_triangular (hCLe12 : UnaryThetaSmallOrderCorrelationBound) (hp : hugePrimeThreshold ≤ p) {n : ℕ}
    (hn : n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19) {κ : (Fin 3 → ℤ) → ℤ} (hκ : IsTernaryThetaKernel n κ)
    {ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ} (hρ : IsWeilRepresentation ρ) {τ : ℍ}
    (hτ : τ ∈ ModularGroup.fd) (hy : log p ^ 20 ≤ τ.im) {g : SL(2, ZMod p)} (hAux2 : g 1 0 = 0)
    (haAux6 : g 0 0 ^ 2 = -1) :
    ‖hermitianSum (tensorAction ρ g (thetaComponent κ τ)) (thetaComponent κ τ)‖ ≤
      (log p)⁻¹ *
        (∑ c, |(kernelOnResidues κ c : ℝ)| * ∏ i, finiteL2Norm (unaryThetaComponent (p := p) (c i) τ)) ^ 2 := by
  have hFifth := five_le_of_huge hp
  have h2 := two_ne_zero_of_five_le2 hFifth
  have hA7 : g 0 0 ≠ 1 := fun h => h2 (by rw [h] at haAux6; linear_combination haAux6)
  have hg00NeNegOne : g 0 0 ≠ -1 := fun h => h2 (by rw [h] at haAux6; linear_combination haAux6)
  have ha0 : g 0 0 ≠ 0 := fun h => by
    rw [h] at haAux6
    exact one_ne_zero (by linear_combination haAux6 : (1 : ZMod p) = 0)
  have hL : 0 ≤ (log p)⁻¹ := inv_nonneg.2 (Real.log_natCast_nonneg p)
  refine triple_inner_sum_le_of_pointwise hκ ρ g τ _ fun c c' hc _ => ?_
  have hcNeZero : c ≠ 0 := fun h => hc (h ▸ kernel_value_zero_at_origin hn hκ)
  obtain ⟨i0, hiBound3⟩ : ∃ i0, c i0 ≠ 0 := by
    by_contra h
    push Not at h
    exact hcNeZero (funext h)
  have hb : ∀ i, ‖hermitianSum (ρ g *ᵥ unaryThetaComponent (c i) τ) (unaryThetaComponent (c' i) τ)‖ ≤
      (if i = i0 then (log p)⁻¹ else 1) *
        (finiteL2Norm (unaryThetaComponent (p := p) (c i) τ) * finiteL2Norm (unaryThetaComponent (p := p) (c' i) τ)) := by
    intro i
    refine (weil_upper_triangular_inner_bound hρ g hAux2 _ _).trans ?_
    split_ifs with hi
    · subst hi
      have := hCLe12 p τ (g 0 0) hp hτ hy hA7 hg00NeNegOne ⟨2, by simp, Or.inr haAux6⟩ (c i) (c' i) hiBound3
      unfold finiteL2Norm
      calc _ ≤ _ := this
        _ = _ := by ring
    · rw [one_mul]
      exact dilated_norm_sum_le_l2_mul_l2 _ ha0 _ _
  have hProdBound := norm_prod_le_prod_bounds (fun i => by split_ifs <;> [exact hL; exact zero_le_one])
    (fun i => Real.sqrt_nonneg _) (fun i => Real.sqrt_nonneg _) hb
  rw [Finset.prod_ite_eq' Finset.univ i0 (fun _ => (log p)⁻¹)] at hProdBound
  simp only [Finset.mem_univ, if_true] at hProdBound
  exact hProdBound

private theorem theta_correlation_of_unary_bounds (hU : UnaryThetaConcentrationBounds) (hp : hugePrimeThreshold ≤ p) {n : ℕ}
    {κ : (Fin 3 → ℤ) → ℤ} (hκ : IsTernaryThetaKernel n κ) {ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ}
    (hρ : IsWeilRepresentation ρ) {τ : ℍ} (hτ : τ ∈ ModularGroup.fd) {g : SL(2, ZMod p)} (hAux2 : g 1 0 ≠ 0)
    {s : ℝ} (hs0 : 0 ≤ s)
    (hs : ∀ c c' : ZMod 48, ‖hermitianSum (ρ g *ᵥ unaryThetaComponent c τ) (unaryThetaComponent c' τ)‖ ≤
      s * (finiteL2Norm (unaryThetaComponent (p := p) c τ) * finiteL2Norm (unaryThetaComponent (p := p) c' τ))) :
    ‖hermitianSum (tensorAction ρ g (thetaComponent κ τ)) (thetaComponent κ τ)‖ ≤
      100 * (1 + √(p / τ.im)) / √p * s ^ 2 *
        (∑ c, |(kernelOnResidues κ c : ℝ)| * ∏ i, finiteL2Norm (unaryThetaComponent (p := p) (c i) τ)) ^ 2 := by
  set e := 100 * (1 + √(p / τ.im)) / √p
  have he : 0 ≤ e := by positivity
  refine triple_inner_sum_le_of_pointwise hκ ρ g τ _ fun c c' _ _ => ?_
  have hb : ∀ i, ‖hermitianSum (ρ g *ᵥ unaryThetaComponent (c i) τ) (unaryThetaComponent (c' i) τ)‖ ≤
      (if i = 0 then e else s) *
        (finiteL2Norm (unaryThetaComponent (p := p) (c i) τ) * finiteL2Norm (unaryThetaComponent (p := p) (c' i) τ)) := by
    intro i
    split_ifs
    · exact weil_theta_inner_of_lower_ne_zero hU hρ hp hτ g hAux2 _ _
    · exact hs _ _
  have hProdBound := norm_prod_le_prod_bounds (fun i => by split_ifs <;> assumption)
    (fun i => Real.sqrt_nonneg _) (fun i => Real.sqrt_nonneg _) hb
  have hm : ∏ i : Fin 3, (if i = 0 then e else s) = e * s ^ 2 := by
    simp only [Fin.prod_univ_three]
    simp
    ring
  rw [hm] at hProdBound
  exact hProdBound

private theorem theta_estimate_of_correlation_bounds (hG : UnaryThetaNearOrthogonality) (hCLe12 : UnaryThetaSmallOrderCorrelationBound) :
    SplitCuspNonvanishingOfEstimates := by
  intro hMainApp hW hU p n _ κ ρ J a b c τ hp0 hn hκ hρ hRhoEstimate hθ hc ha hb haJ hNotMem2 ha0 hNonneg6 hτ hy hS
  have hFifth : 5 ≤ p := five_le_of_huge hp0
  have hL : (2 : ℝ) ^ 150 ≤ log p := log_ge_two_pow_150 hp0
  have h2p := two_div_le_inv_log hp0
  have hpf : ∀ _ : Unit, hugePrimeThreshold ≤ p := fun _ => hp0
  clear hp0
  have hLower2 : 0 < log p := lt_of_lt_of_le (by positivity) hL
  have hDPos := theta_weighted_square_sum_pos hG (hpf ()) hn hκ hτ hy
  have hThetaNorm := theta_weighted_norm_sum_sq_le (p := p) κ τ
  have hEstimate47 := theta_norm_sum_bound hG (hpf ()) hκ ρ hτ hy
  have hTRpow : ∀ g ∈ cartanNormalizer J, g 1 0 = 0 → g ≠ 1 → g ≠ -1 →
      ‖hermitianSum (tensorAction ρ g (thetaComponent κ τ)) (thetaComponent κ τ)‖ ≤
        (log p)⁻¹ * (∑ c, |(kernelOnResidues κ c : ℝ)| * ∏ i, finiteL2Norm (unaryThetaComponent (p := p) (c i) τ)) ^ 2 :=
    fun g hgEq2 hAux2 h1 h2 => theta_correlation_upper_triangular hCLe12 (hpf ()) hn hκ hρ hτ hy hAux2
      (upper_triangular_sq_neg_one hFifth hc haJ hNotMem2 ha0 hNonneg6 hgEq2 hAux2 h1 h2)
  have hKr : ∀ g : SL(2, ZMod p), g 1 0 ≠ 0 → ∀ s : ℝ, 0 ≤ s →
      (∀ c c' : ZMod 48, ‖hermitianSum (ρ g *ᵥ unaryThetaComponent c τ) (unaryThetaComponent c' τ)‖ ≤
        s * (finiteL2Norm (unaryThetaComponent (p := p) c τ) * finiteL2Norm (unaryThetaComponent (p := p) c' τ))) →
      ‖hermitianSum (tensorAction ρ g (thetaComponent κ τ)) (thetaComponent κ τ)‖ ≤
        100 * (1 + √(p / τ.im)) / √p * s ^ 2 *
          (∑ c, |(kernelOnResidues κ c : ℝ)| * ∏ i, finiteL2Norm (unaryThetaComponent (p := p) (c i) τ)) ^ 2 :=
    fun g hAux2 s hs0 hs => theta_correlation_of_unary_bounds hU (hpf ()) hκ hρ hτ hAux2 hs0 hs
  have hPreliminary : ∀ g : SL(2, ZMod p), g 1 0 ≠ 0 → ∀ c c' : ZMod 48,
      ‖hermitianSum (ρ g *ᵥ unaryThetaComponent c τ) (unaryThetaComponent c' τ)‖ ≤
        100 * (1 + √(p / τ.im)) / √p *
          (finiteL2Norm (unaryThetaComponent (p := p) c τ) * finiteL2Norm (unaryThetaComponent (p := p) c' τ)) :=
    fun g hAux2 c c' => weil_theta_inner_of_lower_ne_zero hU hρ (hpf ()) hτ g hAux2 c c'
  have hLow4 := fun hyp : τ.im ≤ (p : ℝ) ^ (9 / 10 : ℝ) => small_height_error_le_inv_log (hpf ()) hy hyp
  have hHigh := fun hyp : (p : ℝ) ^ (9 / 10 : ℝ) < τ.im => large_height_error_le_inv_log (hpf ()) hyp
  have he0 : 0 ≤ 100 * (1 + √(p / τ.im)) / √p := by positivity
  generalize (∑ c, |(kernelOnResidues κ c : ℝ)| * ∏ i, finiteL2Norm (unaryThetaComponent (p := p) (c i) τ)) = S1
    at hThetaNorm hEstimate47 hTRpow hKr
  generalize (∑ c, (kernelOnResidues κ c : ℝ) ^ 2 * (∏ i, finiteL2Norm (unaryThetaComponent (p := p) (c i) τ)) ^ 2) = D
    at hDPos hThetaNorm hEstimate47
  generalize 100 * (1 + √(p / τ.im)) / √p = e at hKr hPreliminary hLow4 hHigh he0
  set θ := thetaComponent (p := p) κ τ with hThetaDef
  set N := cartanNormalizer J with hN
  set X : SL(2, ZMod p) → ℂ := fun g => hermitianSum (tensorAction ρ g θ) θ with hX
  have key : ∑ g ∈ N, X g = 0 := by
    rw [hX, ← inner_average_eq_normalizer_sum, hS]
    simp [hermitianSum]
  have hOneMemN : (1 : SL(2, ZMod p)) ∈ N := by simp [N, cartanNormalizer]
  have hRhoMulLe3 : (-1 : SL(2, ZMod p)) ∈ N := by simp [N, cartanNormalizer]
  have hNonzero : (1 : SL(2, ZMod p)) ≠ -1 := sl_two_one_ne_neg_one (by omega)
  have hX1 : X 1 = ((finiteL2Norm θ ^ 2 : ℝ) : ℂ) := by simp only [X, tensor_action_one, hermitian_sum_self_eq_norm_sq]
  have hXNegOne : X (-1) = ((finiteL2Norm θ ^ 2 : ℝ) : ℂ) := by simp only [X]; rw [hθ, hermitian_sum_self_eq_norm_sq]
  set R := (N.erase 1).erase (-1) with hR
  have hsum : ∑ g ∈ N, X g = X 1 + X (-1) + ∑ g ∈ R, X g := by
    rw [← Finset.add_sum_erase N X hOneMemN,
      ← Finset.add_sum_erase (N.erase 1) X (Finset.mem_erase.2 ⟨hNonzero.symm, hRhoMulLe3⟩)]
    ring
  have hMemRange3 : ∀ g ∈ R, g ∈ N ∧ g ≠ 1 ∧ g ≠ -1 := by
    intro g hg
    simp only [R, Finset.mem_erase] at hg
    exact ⟨hg.2.2, hg.2.1, hg.1⟩
  have hLogTwo3 : 0 ≤ finiteL2Norm θ := Real.sqrt_nonneg _
  have h2 : 2 * finiteL2Norm θ ^ 2 ≤ ∑ g ∈ R, ‖X g‖ := by
    have hc : (((2 * finiteL2Norm θ ^ 2 : ℝ)) : ℂ) = -∑ g ∈ R, X g := by
      rw [hsum, hX1, hXNegOne] at key
      push_cast at key ⊢
      linear_combination key
    have h := congrArg norm hc
    rw [norm_neg, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg zero_le_two (sq_nonneg _))] at h
    rw [h]
    exact norm_sum_le _ _
  rw [← Finset.sum_filter_add_sum_filter_not R (fun g => g 1 0 = 0)] at h2
  have hSOneLower3 : 0 ≤ S1 ^ 2 := sq_nonneg _
  have hL3 : 0 ≤ (log p)⁻¹ := inv_nonneg.2 hLower2.le
  have hT : ∑ g ∈ R.filter (fun g => g 1 0 = 0), ‖X g‖ ≤ 2 * ((log p)⁻¹ * S1 ^ 2) := by
    have hcard : (R.filter fun g => g 1 0 = 0).card ≤ 2 := by
      refine le_trans (Finset.card_le_card ?_) (card_upper_triangular_nontrivial_le_two hFifth hc haJ hNotMem2 ha0 hNonneg6)
      intro g hg
      simp only [Finset.mem_filter] at hg ⊢
      obtain ⟨hgEq2, h1, h2⟩ := hMemRange3 g hg.1
      exact ⟨hgEq2, hg.2, h1, h2⟩
    have hbound : ∀ g ∈ R.filter (fun g => g 1 0 = 0), ‖X g‖ ≤ (log p)⁻¹ * S1 ^ 2 := by
      intro g hg
      simp only [Finset.mem_filter] at hg
      obtain ⟨hgEq2, hg1, hgNeNegOne⟩ := hMemRange3 g hg.1
      exact hTRpow g hgEq2 hg.2 hg1 hgNeNegOne
    calc _ ≤ (R.filter fun g => g 1 0 = 0).card • ((log p)⁻¹ * S1 ^ 2) :=
          Finset.sum_le_card_nsmul _ _ _ hbound
      _ ≤ 2 * ((log p)⁻¹ * S1 ^ 2) := by
        rw [nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (mul_nonneg hL3 hSOneLower3)
  have hK : ∑ g ∈ R.filter (fun g => ¬ g 1 0 = 0), ‖X g‖ ≤ 1 / log p * S1 ^ 2 := by
    by_cases hyp : τ.im ≤ (p : ℝ) ^ (9 / 10 : ℝ)
    · have hbound : ∀ g ∈ R.filter (fun g => ¬ g 1 0 = 0), ‖X g‖ ≤
          e * (((shortPairCount τ.im g : ℝ) + 2 / (p : ℝ) ^ 7) / p) * S1 ^ 2 := by
        intro g hg
        simp only [Finset.mem_filter] at hg
        have hA : 0 ≤ ((shortPairCount τ.im g : ℝ) + 2 / (p : ℝ) ^ 7) / p := by positivity
        have h := hKr g hg.2 _ (Real.sqrt_nonneg (((shortPairCount τ.im g : ℝ) + 2 / (p : ℝ) ^ 7) / p))
          fun c c' => by
          have hll :
              0 ≤ finiteL2Norm (unaryThetaComponent (p := p) c τ) * finiteL2Norm (unaryThetaComponent (p := p) c' τ) :=
            mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
          calc _ ≤ √(((shortPairCount τ.im g : ℝ) + 2 / (p : ℝ) ^ 7) / p *
                (finiteL2Norm (unaryThetaComponent (p := p) c τ) *
                  finiteL2Norm (unaryThetaComponent (p := p) c' τ)) ^ 2) :=
                Real.le_sqrt_of_sq_le (by
                  rw [mul_pow (finiteL2Norm _)]
                  exact weil_theta_inner_bound hW hU hρ (hpf ()) hτ hyp g c c')
            _ = _ := by rw [Real.sqrt_mul hA, Real.sqrt_sq hll]
        rw [Real.sq_sqrt hA] at h
        exact h
      calc _ ≤ ∑ g ∈ R.filter (fun g => ¬ g 1 0 = 0),
            e * (((shortPairCount τ.im g : ℝ) + 2 / (p : ℝ) ^ 7) / p) * S1 ^ 2 := Finset.sum_le_sum hbound
        _ ≤ ∑ g ∈ N, e * (((shortPairCount τ.im g : ℝ) + 2 / (p : ℝ) ^ 7) / p) * S1 ^ 2 := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun g _ _ => by positivity
          intro g hg
          exact (hMemRange3 g (Finset.mem_filter.1 hg).1).1
        _ = e * ((∑ g ∈ N, (shortPairCount τ.im g : ℝ) + N.card * (2 / (p : ℝ) ^ 7)) / p) * S1 ^ 2 := by
          rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_div, Finset.sum_add_distrib,
            Finset.sum_const, nsmul_eq_mul]
        _ ≤ e * ((10 ^ 11 * p * log p ^ 6 + 2 * p * (2 / (p : ℝ) ^ 7)) / p) * S1 ^ 2 := by
          gcongr
          · exact normalizer_short_pair_sum_le hMainApp (hpf ()) hc haJ hNotMem2 ha0 hNonneg6 hy hyp
          · exact_mod_cast card_normalizer_le_two_mul hFifth hc haJ hNotMem2 ha0 hNonneg6
        _ ≤ 1 / log p * S1 ^ 2 := mul_le_mul_of_nonneg_right (hLow4 hyp) hSOneLower3
    · push Not at hyp
      have hbound : ∀ g ∈ R.filter (fun g => ¬ g 1 0 = 0), ‖X g‖ ≤ e ^ 3 * S1 ^ 2 := by
        intro g hg
        simp only [Finset.mem_filter] at hg
        have h := hKr g hg.2 e he0 (hPreliminary g hg.2)
        calc _ ≤ _ := h
          _ = _ := by ring
      have hcard : ((R.filter fun g => ¬ g 1 0 = 0).card : ℝ) ≤ 2 * p := by
        have := (Finset.card_le_card (s := R.filter fun g => ¬ g 1 0 = 0) (t := N)
          (fun g hg => (hMemRange3 g (Finset.mem_filter.1 hg).1).1)).trans
          (card_normalizer_le_two_mul hFifth hc haJ hNotMem2 ha0 hNonneg6)
        exact_mod_cast this
      calc _ ≤ (R.filter fun g => ¬ g 1 0 = 0).card • (e ^ 3 * S1 ^ 2) :=
            Finset.sum_le_card_nsmul _ _ _ hbound
        _ ≤ 2 * p * (e ^ 3 * S1 ^ 2) := by
          rw [nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right hcard (mul_nonneg (pow_nonneg he0 3) hSOneLower3)
        _ = 2 * p * e ^ 3 * S1 ^ 2 := by ring
        _ ≤ 1 / log p * S1 ^ 2 := mul_le_mul_of_nonneg_right (hHigh hyp) hSOneLower3
  have hfin : 2 * D ≤ 5 / log p * S1 ^ 2 := by
    have h3 : 2 * (p : ℝ)⁻¹ * S1 ^ 2 ≤ 1 / log p * S1 ^ 2 := by
      rw [← div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right h2p hSOneLower3
    have h4 : 2 * ((log p)⁻¹ * S1 ^ 2) = 2 * (1 / log p * S1 ^ 2) := by rw [one_div]
    have h5 : 5 / log p * S1 ^ 2 = 5 * (1 / log p * S1 ^ 2) := by ring
    nlinarith
  have h6 : 5 / log p * S1 ^ 2 ≤ 5 / log p * (48 ^ 3 * D) :=
    mul_le_mul_of_nonneg_left hThetaNorm (div_nonneg (by norm_num) hLower2.le)
  have h7 : 5 / log p * (48 ^ 3 * D) < 2 * D := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hLower2]
    have : (5 : ℝ) * 48 ^ 3 < 2 * 2 ^ 150 := by norm_num
    nlinarith
  linarith


theorem ternary_theta_correlation_estimate : SplitCuspNonvanishingOfEstimates :=
  theta_estimate_of_correlation_bounds unary_theta_near_orthogonality unary_theta_cusp_correlation_bound

end ArithmeticResults
