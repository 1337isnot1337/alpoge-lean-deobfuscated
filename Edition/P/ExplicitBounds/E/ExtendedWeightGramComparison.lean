/- Reading edition
Uses zero-extension identities for the block minimum Gram form and pointwise weighted-mass
bounds to construct extended weight vectors whose Gram pairing with chain weights
dominates the scaled weighted mass.
-/

import P.ExplicitBounds.B.BlockGramDistanceEstimates

open scoped NNReal BigOperators
noncomputable section
namespace ArithBounds.InfiniteDepthScaling
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ArithmeticCore
open ArithmeticCore.G (SignedDigitExpansion IsPlaneNorm)
open Function

section Extend

variable {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} {σ σ' : Type} [Fintype σ] [Fintype σ']

private theorem sum_extend_zero_mul {f : σ → σ'} (hf : Injective f) (g : σ → ℝ≥0)
    (F : σ' → ℝ) : ∑ x, ((extend f g 0 x : ℝ≥0) : ℝ) * F x = ∑ p, (g p : ℝ) * F (f p) := by
  refine (Fintype.sum_of_injective f hf _ _ (fun x hx => ?_) fun p => ?_).symm
  · simp [extend_apply' _ _ _ hx]
  · rw [hf.extend_apply]

private theorem gramForm_extend_left [DecidableEq σ'] (S : PrimeFrameData d n) {f : σ → σ'} (hf : Injective
    f)
    (w : σ × Fin n → ℝ≥0) (b : σ' × Fin n → ℝ) :
    TowerApproximation2.blockGramForm S (fun x => ((extend (Prod.map f id) w 0 x : ℝ≥0) : ℝ)) b =
      ∑ p, (w p : ℝ) * ∑ y, blockMinGram σ' n S.κ (Prod.map f id p) y * b y := by
  simp_rw [TowerApproximation2.blockGramForm, mul_assoc, ← Finset.mul_sum]
  exact sum_extend_zero_mul (hf.prodMap injective_id) w _

private theorem gramNorm_extend_zero [DecidableEq σ] [DecidableEq σ'] (S : PrimeFrameData d n) {f : σ → σ'}
    (hf : Injective f) (w : σ × Fin n → ℝ≥0) :
    TowerApproximation2.coefficientDistance S (extend (Prod.map f id) w 0) 0 = TowerApproximation2.coefficientDistance S w 0 := by
  simp only [TowerApproximation2.coefficientDistance, Pi.zero_apply, NNReal.coe_zero, sub_zero]
  rw [gramForm_extend_left S hf, TowerApproximation2.blockGramForm]
  refine congrArg _ (Finset.sum_congr rfl fun p _ => ?_)
  simp_rw [mul_comm (blockMinGram σ' n S.κ _ _), sum_extend_zero_mul (hf.prodMap injective_id),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [blockMinGram, Prod.map_fst, Prod.map_snd, id_eq, hf.eq_iff]
  ring

end Extend

variable {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : ScaleParameters d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

omit [Fintype ι] [DecidableEq ι] in
private theorem weightedMass_eq_sum_prod {σ : Type} [Fintype σ] (z : σ → ℝ)
    (a : σ × Fin n → ℝ≥0) :
    K.weightedMass z a = ∑ p, (a p : ℝ) * (((p.2 : ℕ) + 1) * K.level.κ * z p.1) := by
  simp only [ScaleParameters.weightedMass, EffectiveMixedShimuraModelForm.mass2, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

omit [Fintype ι] [DecidableEq ι] in
private theorem mul_kappa_mul_scale_le (h : K.NumericalBounds3) {m z : ℝ} (hm : m ≤ K.Q)
    (hZero : 0 ≤ z) (hz : z ≤ 5 / 2 * (K.J / (K.Q : ℝ) ^ 12)) :
    m * K.level.κ * z ≤ K.lambdaScale ^ 2 * (K.J / (K.Q : ℝ) ^ 11) := by
  have hKappaPos := K.level.hKappaNonneg
  have hκ : K.level.κ ≤ 2 / 5 * K.lambdaScale ^ 2 := h.hKBound6.2.1.trans h.hKBound6.2.2
  have hQ := h.qpow_pos
  calc m * K.level.κ * z
      ≤ K.Q * (2 / 5 * K.lambdaScale ^ 2) * (5 / 2 * (K.J / (K.Q : ℝ) ^ 12)) := by gcongr
    _ = K.lambdaScale ^ 2 * ((K.Q : ℝ) ^ 1 * (K.J / (K.Q : ℝ) ^ 12)) := by ring
    _ = _ := by rw [h.q_pow_mul_div_q_pow K.J (a := 1) (i := 11) (j := 12) rfl]

private theorem wt_weightedMass_term_le_gram (h : K.NumericalBounds3) (hs : DepthWeightBounds K dep τ) {ℓ : ℝ}
    (hℓ : K.chainSpacing - K.J / (K.Q : ℝ) ^ 60 ≤ ℓ) (s t : SignedDigitExpansion dep → ℝ≥0) (p : IsPlaneNorm dep × Fin n) :
    (G.wt dep s t p : ℝ) * (((p.2 : ℕ) + 1) * K.level.κ * extendedFrameSize K dep (endpointIndex K dep τ p.1)) ≤
      ℓ * ((G.wt dep s t p : ℝ) * ∑ y, blockMinGram (ExtendedFrameIndex K dep) n K.level.κ
          (Prod.map (endpointIndex K dep τ) id p) y * (baseWeight2 K dep τ y : ℝ)) +
        (G.wt dep s t p : ℝ) * (K.lambdaScale ^ 2 * (K.J / (K.Q : ℝ) ^ 11)) := by
  obtain ⟨⟨β, b⟩, j⟩ := p
  set S := ∑ y, blockMinGram (ExtendedFrameIndex K dep) n K.level.κ
    (Prod.map (endpointIndex K dep τ) id ((β, b), j)) y * (baseWeight2 K dep τ y : ℝ)
  have hκ := K.level.hKappaNonneg
  have hIndexJ := h.j_pos.le
  have hEstimate2 : ∀ x y, 0 ≤ blockMinGram (ExtendedFrameIndex K dep) n K.level.κ x y := fun x y => by
    unfold blockMinGram; split_ifs <;> positivity
  have hS : 0 ≤ S := Finset.sum_nonneg fun y _ => mul_nonneg (hEstimate2 _ _) (baseWeight2 K dep τ y).2
  have hL : K.J / (K.Q : ℝ) ^ 60 ≤ K.chainSpacing :=
    div_le_div_of_nonneg_left hIndexJ (h.q_pow_pos 13) (h.q_pow_mono (by norm_num))
  have hEllNonneg : 0 ≤ ℓ := by linarith
  by_cases hj : (j : ℕ) = G.SignedDigitExpansion.depth3 β
  swap
  · simp [G.wt, hj]
  suffices key : (((j : ℕ) : ℝ) + 1) * K.level.κ * extendedFrameSize K dep (endpointIndex K dep τ (β, b)) ≤
      ℓ * S + K.lambdaScale ^ 2 * (K.J / (K.Q : ℝ) ^ 11) by
    exact (mul_le_mul_of_nonneg_left key (G.wt dep s t ((β, b), j)).coe_nonneg).trans_eq (by ring)
  have hm : ((j : ℕ) : ℝ) + 1 ≤ K.Q := le_trans (by exact_mod_cast j.isLt) h.n_le_q_real
  obtain ⟨hXZero, hP0, hSMemP, hWNeZero, hW⟩ := h.nested_growth_le_nine_iterates
  cases b with
  | true =>
    have hc := mul_kappa_mul_scale_le h hm hXZero (by linarith)
    exact le_add_of_nonneg_of_le (mul_nonneg hEllNonneg hS) hc
  | false =>
    obtain ⟨-, hr, -⟩ := stepCount_bounds hs (G.SignedDigitExpansion.slot β)
    have hr' : (chainLength2 K τ (G.SignedDigitExpansion.slot β) : ℝ) ≤ (K.Q : ℝ) ^ 13 + 1 := by exact_mod_cast hr
    set r : ℝ := (chainLength2 K τ (G.SignedDigitExpansion.slot β) : ℝ)
    have hr0 : 0 ≤ r := Nat.cast_nonneg _
    have hPointwise : (((j : ℕ) : ℝ) + 1) * K.level.κ * r ≤ S := by
      refine le_of_eq_of_le ?_ (Finset.single_le_sum (fun y _ => mul_nonneg (hEstimate2 _ y)
        (baseWeight2 K dep τ y).2) (Finset.mem_univ (endpointIndex K dep τ (β, false), j)))
      simp [chainWeight_embed_false hs, blockMinGram, depthWeight, hj, r]
    have hz : K.errorTerm + r * (K.J / (K.Q : ℝ) ^ 60) ≤ 5 / 2 * (K.J / (K.Q : ℝ) ^ 12) := by
      have hR5 : r ≤ 2 * (K.Q : ℝ) ^ 13 := by
        linarith [h.one_le_q_pow_real 13]
      have hNatBound : r * (K.J / (K.Q : ℝ) ^ 60) ≤ 2 * (K.J / (K.Q : ℝ) ^ 47) := by
        rw [← h.q_pow_mul_div_q_pow K.J (a := 13) (i := 47) (j := 60) rfl, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right hR5 (div_nonneg hIndexJ (h.q_pow_pos 60).le)
      linarith [h.hundred_mul_div_q_pow_le hIndexJ (i := 12) (j := 47) (by norm_num)]
    have hAevalZero2 : 0 ≤ K.errorTerm := by linarith [div_nonneg hIndexJ (h.q_pow_pos 12).le]
    have hc := mul_kappa_mul_scale_le h hm (by positivity) hz
    have hEllS := mul_le_mul hℓ hPointwise (by positivity) hEllNonneg
    rw [show extendedFrameSize K dep (endpointIndex K dep τ (β, false)) = K.errorTerm + r * K.chainSpacing from
      scaleAt_chainIndex β hr]
    nlinarith

theorem exists_extended_wt_gram_lower_bound (h : K.NumericalBounds3) (hs : DepthWeightBounds K dep τ) (N : ℕ)
    (s t : SignedDigitExpansion dep → ℝ≥0) (ℓ : ℝ) (hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1)
    (hℓ : K.chainSpacing - K.J / (K.Q : ℝ) ^ 60 ≤ ℓ) :
    ∃ a : ExtendedFrameIndex K dep × Fin n → ℝ≥0,
      (∀ α j, a (endpointIndex K dep τ α, j) = ((N : ℝ≥0) • G.wt dep s t) (α, j)) ∧
      (∀ x, x.1 ∉ Set.range (endpointIndex K dep τ) → a x = 0) ∧
      TowerApproximation2.coefficientDistance K.level a 0 ≤ N * (K.Q * K.lambdaScale) ∧
      N * (K.weightedMass (extendedFrameSize K dep ∘ endpointIndex K dep τ) (G.wt dep s t) -
          2 * K.heightError 10 * K.lambdaScale * K.J) ≤
        ℓ * TowerApproximation2.blockGramForm K.level
            (fun x => (a x : ℝ)) fun x => (baseWeight2 K dep τ x : ℝ) := by
  have hf := embed_injective hs
  obtain ⟨hgd, hsum⟩ := gramNorm_and_sum_scaledWt_le h hs N s t hst
  refine ⟨extend (Prod.map (endpointIndex K dep τ) id) ((N : ℝ≥0) • G.wt dep s t)
    (0 : ExtendedFrameIndex K dep × Fin n → ℝ≥0),
    fun α j => (hf.prodMap injective_id).extend_apply _ _ (α, j),
    fun x hx => extend_apply' _ _ _ fun ⟨p, hp⟩ => hx ⟨p.1, congrArg Prod.fst hp⟩, ?_, ?_⟩
  · rw [gramNorm_extend_zero K.level hf]
    refine hgd.trans (mul_le_mul_of_nonneg_left ?_ N.cast_nonneg)
    nlinarith [mul_pos h.qpow_pos h.lambda_pos]
  · rw [gramForm_extend_left K.level hf, weightedMass_eq_sum_prod]
    have hc : K.lambdaScale ^ 2 * (K.J / (K.Q : ℝ) ^ 11) * (2 * K.Q) =
        2 * K.heightError 10 * K.lambdaScale * K.J := by
      have := h.qpow_pos.ne'
      rw [K.scaled_lambda_eq_div_pow]
      field_simp
    have hle := Finset.sum_le_sum fun p (_ : p ∈ Finset.univ) => wt_weightedMass_term_le_gram h hs hℓ s t p
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul] at hle
    have hMass := mul_le_mul_of_nonneg_left hsum (by have := h.j_pos; positivity :
      0 ≤ K.lambdaScale ^ 2 * (K.J / (K.Q : ℝ) ^ 11))
    rw [← hc]
    simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, NNReal.coe_natCast, comp_apply,
      mul_assoc, ← Finset.mul_sum] at hle ⊢
    nlinarith [mul_le_mul_of_nonneg_left hle N.cast_nonneg,
      mul_le_mul_of_nonneg_left hMass N.cast_nonneg]

end ArithBounds.InfiniteDepthScaling
