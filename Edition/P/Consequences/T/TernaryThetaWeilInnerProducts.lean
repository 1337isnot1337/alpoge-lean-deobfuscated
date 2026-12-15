/- Reading edition
Bounds inner products between Weil representation images of unary theta components and
controls weighted sums of triple products over residues where a ternary theta kernel is
nonzero, including ambiguity function norm bounds.
-/

module
public import P.Consequences.N.NormalizerShortVectorPairSum
public import P.Consequences.T.TernaryThetaTensorEstimates
public import P.Consequences.U.UnaryThetaCorrelationHypotheses

@[expose] public section

namespace ArithmeticResults.ThetaTensorEstimates

open Real UpperHalfPlane Matrix
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime]

theorem norm_ambiguity_le_sq_norm (φ : ZMod p → ℂ) (s t : ZMod p) : ‖ambiguityFunction φ s t‖ ≤ finiteL2Norm φ ^ 2 := by
  unfold ambiguityFunction
  refine (norm_sum_le _ _).trans ?_
  have h1 : ∀ x, ‖φ (x + s) * (starRingEnd ℂ) (φ x) * scaledAddChar (-(2 * x + s) * t)‖ =
      ‖φ (x + s)‖ * ‖φ x‖ := by
    intro x
    rw [norm_mul, norm_mul, Complex.norm_conj, norm_scaled_add_char, mul_one]
  simp only [h1]
  refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans (le_of_eq ?_)
  have hs : ∑ x : ZMod p, ‖φ (x + s)‖ ^ 2 = ∑ x, ‖φ x‖ ^ 2 :=
    Fintype.sum_equiv (Equiv.addRight s) _ _ fun x => rfl
  rw [hs, finiteL2Norm, sq]

theorem weil_theta_inner_bound (hW : MatrixCoefficientAmbiguityBound) (hU : UnaryThetaConcentrationBounds)
    {ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ} (hρ : IsWeilRepresentation ρ) (hp : hugePrimeThreshold ≤ p)
    {τ : ℍ} (hτ : τ ∈ ModularGroup.fd) (hy : τ.im ≤ (p : ℝ) ^ (9 / 10 : ℝ)) (g : SL(2, ZMod p))
    (c c' : ZMod 48) :
    ‖hermitianSum (ρ g *ᵥ unaryThetaComponent (p := p) c τ) (unaryThetaComponent (p := p) c' τ)‖ ^ 2 ≤
      ((shortPairCount τ.im g : ℝ) + 2 / (p : ℝ) ^ 7) / p *
        (finiteL2Norm (unaryThetaComponent (p := p) c τ) ^ 2 * finiteL2Norm (unaryThetaComponent (p := p) c' τ) ^ 2) := by
  classical
  set u := unaryThetaComponent (p := p) c τ with hu
  set u' := unaryThetaComponent (p := p) c' τ with hu'
  have hFiveLeP : 5 ≤ p := five_le_of_huge hp
  have hA : ∀ φ : ZMod p → ℂ, (∑ x, ‖φ x‖ ^ 2) = finiteL2Norm φ ^ 2 := fun φ =>
    (Real.sq_sqrt (Finset.sum_nonneg fun _ _ => by positivity)).symm
  have hpos : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hPairingBound := hW p ρ hFiveLeP hρ g u u'
  have heq : hermitianSum (ρ g *ᵥ u) u' = star u' ⬝ᵥ (ρ g *ᵥ u) := by
    unfold hermitianSum dotProduct
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Pi.star_apply, Complex.star_def, mul_comm]
  have hNormUSqNonneg : 0 ≤ finiteL2Norm u ^ 2 := by positivity
  have hNormUPrimeSqNonneg : 0 ≤ finiteL2Norm u' ^ 2 := by positivity
  have hProdNonneg : 0 ≤ finiteL2Norm u ^ 2 * finiteL2Norm u' ^ 2 := mul_nonneg hNormUSqNonneg hNormUPrimeSqNonneg
  have hq : (0 : ℝ) < (p : ℝ) ^ 9 := by positivity
  have hScaledProdLe : finiteL2Norm u ^ 2 * finiteL2Norm u' ^ 2 * (1 / (p : ℝ) ^ 9) ≤
      finiteL2Norm u ^ 2 * finiteL2Norm u' ^ 2 * (2 / (p : ℝ) ^ 9) :=
    mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by norm_num) hq.le) hProdNonneg
  have hTwoDivNonneg : (0 : ℝ) ≤ 2 / (p : ℝ) ^ 9 := by positivity
  have hAmbiguityProdLe : ∀ v : Fin 2 → ZMod p,
      ‖ambiguityFunction u (v 1) (v 0)‖ * ‖ambiguityFunction u' ((g.1 *ᵥ v) 1) ((g.1 *ᵥ v) 0)‖ ≤
        finiteL2Norm u ^ 2 * finiteL2Norm u' ^ 2 *
          ((if HasShortLift p τ.im v ∧ HasShortLift p τ.im (g.1 *ᵥ v) then 1 else 0) + 2 / (p : ℝ) ^ 9) := by
    intro v
    have hb1 := (hU p c τ hp hτ).2 hy (v 1) (v 0)
    have hb2 := (hU p c' τ hp hτ).2 hy ((g.1 *ᵥ v) 1) ((g.1 *ᵥ v) 0)
    rw [hA u] at hb1
    rw [hA u'] at hb2
    have hAmbiguityU := norm_ambiguity_le_sq_norm u (v 1) (v 0)
    have hAmbiguityUPrime := norm_ambiguity_le_sq_norm u' ((g.1 *ᵥ v) 1) ((g.1 *ᵥ v) 0)
    have n1 := norm_nonneg (ambiguityFunction u (v 1) (v 0))
    have hNormNonneg := norm_nonneg (ambiguityFunction u' ((g.1 *ᵥ v) 1) ((g.1 *ᵥ v) 0))
    by_cases h : HasShortLift p τ.im v ∧ HasShortLift p τ.im (g.1 *ᵥ v)
    · rw [if_pos h]
      calc _ ≤ finiteL2Norm u ^ 2 * finiteL2Norm u' ^ 2 := mul_le_mul hAmbiguityU hAmbiguityUPrime hNormNonneg hNormUSqNonneg
        _ ≤ _ := le_mul_of_one_le_right hProdNonneg (by linarith)
    · rw [if_neg h, zero_add]
      rcases not_and_or.1 h with h1 | h1
      · have hAmbiguityULe : ‖ambiguityFunction u (v 1) (v 0)‖ ≤ finiteL2Norm u ^ 2 / (p : ℝ) ^ 9 := hb1.resolve_right h1
        calc _ ≤ finiteL2Norm u ^ 2 / (p : ℝ) ^ 9 * finiteL2Norm u' ^ 2 := mul_le_mul hAmbiguityULe hAmbiguityUPrime hNormNonneg (by positivity)
          _ = finiteL2Norm u ^ 2 * finiteL2Norm u' ^ 2 * (1 / (p : ℝ) ^ 9) := by ring
          _ ≤ _ := hScaledProdLe
      · have hb2' : ‖ambiguityFunction u' ((g.1 *ᵥ v) 1) ((g.1 *ᵥ v) 0)‖ ≤ finiteL2Norm u' ^ 2 / (p : ℝ) ^ 9 :=
          hb2.resolve_right h1
        calc _ ≤ finiteL2Norm u ^ 2 * (finiteL2Norm u' ^ 2 / (p : ℝ) ^ 9) := mul_le_mul hAmbiguityU hb2' hNormNonneg hNormUSqNonneg
          _ = finiteL2Norm u ^ 2 * finiteL2Norm u' ^ 2 * (1 / (p : ℝ) ^ 9) := by ring
          _ ≤ _ := hScaledProdLe
  have hsum : ∑ v : Fin 2 → ZMod p,
      ‖ambiguityFunction u (v 1) (v 0)‖ * ‖ambiguityFunction u' ((g.1 *ᵥ v) 1) ((g.1 *ᵥ v) 0)‖ ≤
        finiteL2Norm u ^ 2 * finiteL2Norm u' ^ 2 * ((shortPairCount τ.im g : ℝ) + 2 / (p : ℝ) ^ 7) := by
    refine (Finset.sum_le_sum fun v _ => hAmbiguityProdLe v).trans (le_of_eq ?_)
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
    congr 2
    · rw [shortPairCount, Finset.card_filter]
      push_cast
      rfl
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin,
        nsmul_eq_mul]
      push_cast
      field_simp
  rw [div_mul_eq_mul_div, le_div_iff₀ hpos, heq]
  calc ‖star u' ⬝ᵥ (ρ g *ᵥ u)‖ ^ 2 * p = p * ‖star u' ⬝ᵥ (ρ g *ᵥ u)‖ ^ 2 := by ring
    _ ≤ _ := hPairingBound.trans hsum
    _ = _ := by ring

theorem weil_theta_inner_of_lower_ne_zero (hU : UnaryThetaConcentrationBounds) {ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ}
    (hρ : IsWeilRepresentation ρ) (hp : hugePrimeThreshold ≤ p) {τ : ℍ} (hτ : τ ∈ ModularGroup.fd)
    (g : SL(2, ZMod p)) (hg : g 1 0 ≠ 0) (c c' : ZMod 48) :
    ‖hermitianSum (ρ g *ᵥ unaryThetaComponent (p := p) c τ) (unaryThetaComponent (p := p) c' τ)‖ ≤
      100 * (1 + √(p / τ.im)) / √p * (finiteL2Norm (unaryThetaComponent (p := p) c τ) * finiteL2Norm (unaryThetaComponent (p := p) c' τ)) := by
  set K : ℝ := 100 * (1 + √(p / τ.im)) with hKDef
  have hK : 0 ≤ K := by positivity
  have h1 := sum_norm_le_sqrt_mul_l2_norm (unaryThetaComponent (p := p) c τ) K hK ((hU p c τ hp hτ).1)
  have h2 := sum_norm_le_sqrt_mul_l2_norm (unaryThetaComponent (p := p) c' τ) K hK ((hU p c' τ hp hτ).1)
  have h3 := weil_inner_bound_lowerLeft_ne_zero hρ g hg (unaryThetaComponent (p := p) c τ) (unaryThetaComponent (p := p) c' τ)
  have hp0 : 0 < √(p : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast (Fact.out : p.Prime).pos)
  have hNormNonneg2 : 0 ≤ finiteL2Norm (unaryThetaComponent (p := p) c' τ) := Real.sqrt_nonneg _
  have hs1 : 0 ≤ ∑ x, ‖unaryThetaComponent (p := p) c' τ x‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have h4 : (∑ x, ‖unaryThetaComponent (p := p) c τ x‖) * ∑ x, ‖unaryThetaComponent (p := p) c' τ x‖ ≤
      K * (finiteL2Norm (unaryThetaComponent (p := p) c τ) * finiteL2Norm (unaryThetaComponent (p := p) c' τ)) := by
    calc _ ≤ (√K * finiteL2Norm (unaryThetaComponent (p := p) c τ)) * (√K * finiteL2Norm (unaryThetaComponent (p := p) c' τ)) :=
          mul_le_mul h1 h2 hs1 (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      _ = (√K * √K) * (finiteL2Norm (unaryThetaComponent (p := p) c τ) * finiteL2Norm (unaryThetaComponent (p := p) c' τ)) := by ring
      _ = _ := by rw [Real.mul_self_sqrt hK]
  rw [div_mul_eq_mul_div, le_div_iff₀ hp0]
  linarith


theorem kernel_value_sq_zero_or_one {n : ℕ} {κ : (Fin 3 → ℤ) → ℤ} (hκ : IsTernaryThetaKernel n κ) (c : Fin 3 → ZMod 48) :
    kernelOnResidues κ c ^ 2 = 0 ∨ kernelOnResidues κ c ^ 2 = 1 := by
  unfold kernelOnResidues
  rw [hκ.1]
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem abs_kernel_value_eq_sq {n : ℕ} {κ : (Fin 3 → ℤ) → ℤ} (hκ : IsTernaryThetaKernel n κ) (c : Fin 3 → ZMod 48) :
    |(kernelOnResidues κ c : ℝ)| = (kernelOnResidues κ c : ℝ) ^ 2 := by
  rcases kernel_value_sq_zero_or_one hκ c with h | h
  · have h0 : kernelOnResidues κ c = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h
    simp [h0]
  · have h1 : (kernelOnResidues κ c : ℝ) ^ 2 = 1 := by exact_mod_cast h
    rw [h1]
    have : |(kernelOnResidues κ c : ℝ)| ^ 2 = 1 := by rw [sq_abs, h1]
    nlinarith [abs_nonneg (kernelOnResidues κ c : ℝ)]

theorem kernel_value_zero_at_origin {n : ℕ} (hn : n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19) {κ : (Fin 3 → ℤ) → ℤ}
    (hκ : IsTernaryThetaKernel n κ) : kernelOnResidues κ 0 = 0 := by
  have h := hκ.1 (fun _ => 0)
  have hNonzero : ¬ ((6 : ℤ) ∣ ∑ i, (fun _ : Fin 3 => (0 : ℤ)) i ∧
      (fun _ : Fin 3 => (0 : ℤ)) ⬝ᵥ (fun _ => 0) ≡ 2 * n [ZMOD 48]) := by
    rintro ⟨-, h2⟩
    simp only [dotProduct, mul_zero, Finset.sum_const_zero] at h2
    rcases hn with rfl | rfl | rfl | rfl <;> revert h2 <;> decide
  rw [if_neg hNonzero] at h
  have h0 : κ (fun _ => 0) = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h
  unfold kernelOnResidues
  simpa using h0

theorem exists_kernel_value_ne_zero {n : ℕ} (hn : n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19) {κ : (Fin 3 → ℤ) → ℤ}
    (hκ : IsTernaryThetaKernel n κ) : ∃ c, kernelOnResidues κ c ≠ 0 := by
  have key : ∀ v : Fin 3 → ℤ, (6 : ℤ) ∣ ∑ i, v i → v ⬝ᵥ v ≡ 2 * n [ZMOD 48] →
      ∃ c, kernelOnResidues κ c ≠ 0 := by
    intro v h1 h2
    refine ⟨fun i => (v i : ZMod 48), ?_⟩
    rw [kernelMod48_eq_kernel hκ]
    intro h0
    have h := hκ.1 v
    rw [if_pos ⟨h1, h2⟩, h0] at h
    norm_num at h
  rcases hn with rfl | rfl | rfl | rfl
  · exact key ![1, -1, 0] (by decide) (by decide)
  · exact key ![3, 2, 1] (by decide) (by decide)
  · exact key ![-4, 3, 1] (by decide) (by decide)
  · exact key ![-5, 3, 2] (by decide) (by decide)

theorem norm_prod_le_prod_bounds {z : Fin 3 → ℂ} {m x x' : Fin 3 → ℝ} (hm : ∀ i, 0 ≤ m i)
    (hx : ∀ i, 0 ≤ x i) (hx' : ∀ i, 0 ≤ x' i) (h : ∀ i, ‖z i‖ ≤ m i * (x i * x' i)) :
    ‖∏ i, z i‖ ≤ (∏ i, m i) * ((∏ i, x i) * ∏ i, x' i) := by
  rw [norm_prod, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => h i

theorem inner_average_eq_normalizer_sum (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (φ ψ : (Fin 3 → ZMod p) → ℂ) :
    hermitianSum (averageOverNormalizer ρ J φ) ψ = ∑ g ∈ cartanNormalizer J, hermitianSum (tensorAction ρ g φ) ψ := by
  unfold hermitianSum averageOverNormalizer
  simp only [Finset.sum_apply, Finset.sum_mul]
  exact Finset.sum_comm

theorem triple_inner_sum_le_of_pointwise {n : ℕ} {κ : (Fin 3 → ℤ) → ℤ} (hκ : IsTernaryThetaKernel n κ)
    (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (g : SL(2, ZMod p)) (τ : ℍ) (M : ℝ)
    (hM : ∀ c c' : Fin 3 → ZMod 48, kernelOnResidues κ c ≠ 0 → kernelOnResidues κ c' ≠ 0 →
      ‖∏ i, hermitianSum (ρ g *ᵥ unaryThetaComponent (c i) τ) (unaryThetaComponent (c' i) τ)‖ ≤
        M * ((∏ i, finiteL2Norm (unaryThetaComponent (p := p) (c i) τ)) * ∏ i, finiteL2Norm (unaryThetaComponent (p := p) (c' i) τ))) :
    ‖hermitianSum (tensorAction ρ g (thetaComponent κ τ)) (thetaComponent κ τ)‖ ≤
      M * (∑ c, |(kernelOnResidues κ c : ℝ)| * ∏ i, finiteL2Norm (unaryThetaComponent (p := p) (c i) τ)) ^ 2 := by
  rw [inner_tensor_theta_eq_double_sum hκ, sq, Finset.sum_mul_sum, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => ?_)
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c' _ => ?_)
  rw [norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_intCast]
  by_cases h0 : kernelOnResidues κ c = 0
  · simp [h0]
  by_cases hSignZero : kernelOnResidues κ c' = 0
  · simp [hSignZero]
  calc |(kernelOnResidues κ c : ℝ)| * |(kernelOnResidues κ c' : ℝ)| *
        ‖∏ i, hermitianSum (ρ g *ᵥ unaryThetaComponent (c i) τ) (unaryThetaComponent (c' i) τ)‖ ≤
      |(kernelOnResidues κ c : ℝ)| * |(kernelOnResidues κ c' : ℝ)| *
        (M * ((∏ i, finiteL2Norm (unaryThetaComponent (p := p) (c i) τ)) * ∏ i, finiteL2Norm (unaryThetaComponent (p := p) (c' i) τ))) :=
        mul_le_mul_of_nonneg_left (hM c c' h0 hSignZero) (by positivity)
    _ = _ := by ring

theorem theta_norm_sum_bound (hG : UnaryThetaNearOrthogonality) (hp : hugePrimeThreshold ≤ p) {n : ℕ}
    {κ : (Fin 3 → ℤ) → ℤ} (hκ : IsTernaryThetaKernel n κ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    {τ : ℍ} (hτ : τ ∈ ModularGroup.fd) (hy : log p ^ 20 ≤ τ.im) :
    (∑ c, (kernelOnResidues κ c : ℝ) ^ 2 * (∏ i, finiteL2Norm (unaryThetaComponent (p := p) (c i) τ)) ^ 2) -
        (p : ℝ)⁻¹ * (∑ c, |(kernelOnResidues κ c : ℝ)| * ∏ i, finiteL2Norm (unaryThetaComponent (p := p) (c i) τ)) ^ 2 ≤
      finiteL2Norm (thetaComponent (p := p) κ τ) ^ 2 := by
  set normProduct : (Fin 3 → ZMod 48) → ℝ := fun c => ∏ i, finiteL2Norm (unaryThetaComponent (p := p) (c i) τ)
  set T : (Fin 3 → ZMod 48) → (Fin 3 → ZMod 48) → ℂ := fun c c' =>
    (kernelOnResidues κ c : ℂ) * (kernelOnResidues κ c' : ℂ) * ∏ i, hermitianSum (unaryThetaComponent (p := p) (c i) τ) (unaryThetaComponent (c' i) τ)
  have hPairingExpand : hermitianSum (thetaComponent (p := p) κ τ) (thetaComponent (p := p) κ τ) = ∑ c, ∑ c', T c c' := by
    have h := inner_tensor_theta_eq_double_sum hκ ρ 1 τ
    rw [tensor_action_one] at h
    rw [h]
    simp only [map_one, one_mulVec, T]
  have hdiag : ∀ c, T c c = (((kernelOnResidues κ c : ℝ) ^ 2 * normProduct c ^ 2 : ℝ) : ℂ) := by
    intro c
    simp only [T, normProduct, hermitian_sum_self_eq_norm_sq]
    push_cast
    rw [Finset.prod_pow]
    ring
  have hoff : ∀ c c', c' ≠ c → ‖T c c'‖ ≤ (p : ℝ)⁻¹ * (|(kernelOnResidues κ c : ℝ)| * normProduct c * (|(kernelOnResidues κ c' : ℝ)| * normProduct c')) := by
    intro c c' hNonzero
    obtain ⟨i0, hCoordNe⟩ : ∃ i0, c i0 ≠ c' i0 := by
      by_contra h
      push_neg at h
      exact hNonzero (funext h).symm
    have hb : ∀ i, ‖hermitianSum (unaryThetaComponent (p := p) (c i) τ) (unaryThetaComponent (c' i) τ)‖ ≤
        (if i = i0 then (p : ℝ)⁻¹ else 1) *
          (finiteL2Norm (unaryThetaComponent (p := p) (c i) τ) * finiteL2Norm (unaryThetaComponent (p := p) (c' i) τ)) := by
      intro i
      split_ifs with hi
      · subst hi
        have := (hG p τ hp hτ hy).2 (c i) (c' i) hCoordNe
        unfold hermitianSum finiteL2Norm
        calc _ ≤ _ := this
          _ = _ := by ring
      · rw [one_mul]; exact norm_inner_le_l2_mul_l2 _ _
    have hCaseBound := norm_prod_le_prod_bounds (fun i => by split_ifs <;> positivity)
      (fun i => Real.sqrt_nonneg _) (fun i => Real.sqrt_nonneg _) hb
    rw [Finset.prod_ite_eq' Finset.univ i0 (fun _ => (p : ℝ)⁻¹)] at hCaseBound
    simp only [Finset.mem_univ, if_true] at hCaseBound
    simp only [T, norm_mul, Complex.norm_intCast, normProduct]
    calc |(kernelOnResidues κ c : ℝ)| * |(kernelOnResidues κ c' : ℝ)| *
          ‖∏ i, hermitianSum (unaryThetaComponent (p := p) (c i) τ) (unaryThetaComponent (c' i) τ)‖ ≤
        |(kernelOnResidues κ c : ℝ)| * |(kernelOnResidues κ c' : ℝ)| * ((p : ℝ)⁻¹ *
          ((∏ i, finiteL2Norm (unaryThetaComponent (p := p) (c i) τ)) * ∏ i, finiteL2Norm (unaryThetaComponent (p := p) (c' i) τ))) :=
          mul_le_mul_of_nonneg_left hCaseBound (by positivity)
      _ = _ := by ring
  set R : (Fin 3 → ZMod 48) → (Fin 3 → ZMod 48) → ℂ := fun c c' => if c' = c then 0 else T c c'
  have hsplit : ∑ c, ∑ c', T c c' = ∑ c, T c c + ∑ c, ∑ c', R c c' := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    have : ∀ c', T c c' = (if c' = c then T c c else 0) + R c c' := by
      intro c'
      simp only [R]
      split_ifs with h
      · subst h; ring
      · ring
    rw [Finset.sum_congr rfl fun c' _ => this c', Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp
  have hR : ‖∑ c, ∑ c', R c c'‖ ≤ (p : ℝ)⁻¹ * (∑ c, |(kernelOnResidues κ c : ℝ)| * normProduct c) ^ 2 := by
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => ?_)
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun c' _ => ?_
    simp only [R]
    split_ifs with h
    · have : 0 ≤ normProduct c := Finset.prod_nonneg fun i _ => Real.sqrt_nonneg _
      have : 0 ≤ normProduct c' := Finset.prod_nonneg fun i _ => Real.sqrt_nonneg _
      rw [norm_zero]
      positivity
    · exact hoff c c' h
  have hNormSqRe : finiteL2Norm (thetaComponent (p := p) κ τ) ^ 2 = (hermitianSum (thetaComponent (p := p) κ τ) (thetaComponent κ τ)).re := by
    rw [hermitian_sum_self_eq_norm_sq, Complex.ofReal_re]
  have hd : (∑ c, T c c).re = ∑ c, (kernelOnResidues κ c : ℝ) ^ 2 * normProduct c ^ 2 := by
    simp only [hdiag]
    rw [← Complex.ofReal_sum, Complex.ofReal_re]
  rw [hNormSqRe, hPairingExpand, hsplit, Complex.add_re, hd]
  have h2 := Complex.abs_re_le_norm (∑ c, ∑ c', R c c')
  have h3 := neg_abs_le (∑ c, ∑ c', R c c').re
  simp only [normProduct] at hR ⊢
  linarith

end ArithmeticResults.ThetaTensorEstimates
