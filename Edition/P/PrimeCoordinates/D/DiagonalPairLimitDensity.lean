/- Reading edition
Defines the limiting density and limiting slope map of optimal diagonal pair scores over
Frobenius powers, and proves Lipschitz dependence on weights, an upper bound and scaling
by p.
-/

module

public import P.PrimeCoordinates.J.JetPairsAndDiagonalScoreRigidity
import P.PrimeCoordinates.F.FrobeniusScaledDiagonalScoreLimits

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
section Real
variable {p : ℕ} [Fact p.Prime]
theorem exists_limit_density (N : Finset (OnePoint (ZMod p))) (ω : OnePoint (ZMod p) → ℝ≥0) :
    ∃ (δ : ℝ≥0) (φ : OnePoint (ZMod p) → OnePoint (ZMod p)), ∀ f g : ℕ → (ZMod p)[X],
      (∀ e, IsMaximizingPair (wt p ω e) N (f e) (g e)) →
      Tendsto (fun e => (diagonalPairScore (wt p ω e) N (f e) (g e) : ℝ) / p ^ e) atTop (𝓝 δ) ∧
        (0 < δ → ∀ᶠ e in atTop, projectivePairEval (f e) (g e) = φ) := by
  obtain ⟨δ, hδ⟩ := FiberCount.exists_normalized_max_score_limit ω N
  obtain ⟨φ, hφ⟩ : ∃ φ : OnePoint (ZMod p) → OnePoint (ZMod p), 0 < δ → ∀ f g : ℕ → (ZMod p)[X],
      (∀ e, IsMaximizingPair (wt p ω e) N (f e) (g e)) → ∀ᶠ e in atTop, projectivePairEval (f e) (g e) = φ := by
    by_cases h0 : 0 < δ
    · exact (FiberCount.exists_stable_eval_of_pos_limit ω hδ (NNReal.coe_pos.2 h0)).imp fun _ h _ => h
    · exact ⟨id, fun h => absurd h h0⟩
  exact ⟨δ, φ, fun f g hb => ⟨hδ.congr fun e => by rw [FiberCount.maxDiagonalScore_eq_of_maximizing (hb e)], (hφ · f g hb)⟩⟩
def limitDensity (N : Finset (OnePoint (ZMod p))) (ω : OnePoint (ZMod p) → ℝ≥0) : ℝ≥0 :=
  (exists_limit_density N ω).choose
def limitSlopeMap (N : Finset (OnePoint (ZMod p))) (ω : OnePoint (ZMod p) → ℝ≥0) :
    OnePoint (ZMod p) → OnePoint (ZMod p) :=
  (exists_limit_density N ω).choose_spec.choose
abbrev uniformLimitDensity (N : Finset (OnePoint (ZMod p))) (ω : ℝ≥0) : ℝ≥0 := limitDensity N fun _ => ω
abbrev squareInterp (N : Finset (OnePoint (ZMod p))) (ω : ℝ≥0) : OnePoint (ZMod p) → OnePoint (ZMod p) :=
  limitSlopeMap N fun _ => ω
variable (N : Finset (OnePoint (ZMod p))) (ω ω' : OnePoint (ZMod p) → ℝ≥0)
theorem limitDensity_spec (f g : ℕ → (ZMod p)[X]) (h : ∀ e, IsMaximizingPair (wt p ω e) N (f e) (g e)) :
    Tendsto (fun e => (diagonalPairScore (wt p ω e) N (f e) (g e) : ℝ) / p ^ e) atTop (𝓝 (limitDensity N ω)) ∧
      (0 < limitDensity N ω → ∀ᶠ e in atTop, projectivePairEval (f e) (g e) = limitSlopeMap N ω) :=
  (exists_limit_density N ω).choose_spec.choose_spec f g h
private theorem tendsto_minCount_limitDensity :
    Tendsto (fun e => (FiberCount.maxDiagonalScore (wt p ω e) N : ℝ) / p ^ e) atTop (𝓝 (limitDensity N ω)) := by
  obtain ⟨F, G, hb⟩ := FiberCount.exists_maximizing_pair_seq ω N
  exact (limitDensity_spec N ω F G hb).1.congr fun e => by rw [FiberCount.maxDiagonalScore_eq_of_maximizing (hb e)]
theorem limitDensity_of_coprime {f g : (ZMod p)[X]} (h : IsCoprime f g) {δ : ℝ} (hδ : 0 < δ)
    (hl : Tendsto (fun e => (diagonalPairScore (wt p ω e) N (expand _ (p ^ e) f) (expand _ (p ^ e) g) : ℝ) /
      p ^ e) atTop (𝓝 δ)) : (limitDensity N ω : ℝ) = δ ∧ limitSlopeMap N ω = projectivePairEval f g := by
  have hc : ∀ e, IsCoprime (expand (ZMod p) (p ^ e) f) (expand _ (p ^ e) g) := fun e =>
    h.map (expand (ZMod p) (p ^ e)).toRingHom
  have hpos : ∀ᶠ e in atTop, 0 < diagonalPairScore (wt p ω e) N (expand _ (p ^ e) f) (expand _ (p ^ e) g) :=
    (hl.eventually_const_lt hδ).mono fun e he => by
      exact_mod_cast (div_pos_iff_of_pos_right (FiberCount.prime_pow_real_pos e)).1 he
  have hd : (limitDensity N ω : ℝ) = δ := by
    refine tendsto_nhds_unique (tendsto_minCount_limitDensity N ω) (hl.congr' (hpos.mono fun e he => ?_))
    dsimp only
    rw [FiberCount.maxDiagonalScore_eq_of_maximizing (FiberCount.maximizingPair_of_score_pos (FiberCount.even_wt ω e) (hc e) he)]
  obtain ⟨F, G, hb⟩ := FiberCount.exists_maximizing_pair_seq ω N
  have hφ := (limitDensity_spec N ω F G hb).2 (by rw [← NNReal.coe_pos, hd]; exact hδ)
  obtain ⟨e, he, hp⟩ := (hφ.and hpos).exists
  refine ⟨hd, ?_⟩
  rw [← he, FiberCount.eval_eq_of_positive_score (FiberCount.even_wt ω e) (hb e) (hc e) hp,
    FiberCount.projectivePairEval_expand_prime_pow]
private theorem sum_abs_div_pow_eq_int_sum_div (a a' : OnePoint (ZMod p) → ℕ) (e : ℕ) :
    ∑ v ∈ N, |(a v : ℝ) / p ^ e - (a' v : ℝ) / p ^ e| =
      ((∑ v ∈ N, |(a v : ℤ) - a' v| : ℤ) : ℝ) / p ^ e := by
  push_cast
  simp_rw [Finset.sum_div, ← sub_div, abs_div, abs_of_pos (FiberCount.prime_pow_real_pos e)]
theorem limitDensity_lipschitz : |(limitDensity N ω : ℝ) - limitDensity N ω'| ≤ ∑ v ∈ N, |(ω v : ℝ) - ω' v| := by
  refine le_of_tendsto_of_tendsto' ((tendsto_minCount_limitDensity N ω).sub (tendsto_minCount_limitDensity N ω')).abs
    (FiberCount.tendsto_sum_abs_normalized_wt_diff ω ω') fun e => ?_
  simpa only [add_zero] using
    FiberCount.normalized_max_score_diff_le (N := N) (FiberCount.even_wt ω' e) (FiberCount.even_wt ω e) e 0
theorem limitDensity_of_slope_ne (h : limitSlopeMap N ω ≠ limitSlopeMap N ω') :
    min (limitDensity N ω) (limitDensity N ω') = 0 ∨
      (limitDensity N ω : ℝ) + limitDensity N ω' ≤ ∑ v ∈ N, |(ω v : ℝ) - ω' v| := by
  refine or_iff_not_imp_left.2 fun h0 => ?_
  obtain ⟨h1, h2⟩ := lt_min_iff.1 (pos_iff_ne_zero.2 h0)
  obtain ⟨F, G, hb⟩ := FiberCount.exists_maximizing_pair_seq ω N
  obtain ⟨F', G', hb'⟩ := FiberCount.exists_maximizing_pair_seq ω' N
  have ev := ((limitDensity_spec N ω F G hb).2 h1).and ((limitDensity_spec N ω' F' G' hb').2 h2)
  refine le_of_tendsto_of_tendsto ((tendsto_minCount_limitDensity N ω).add (tendsto_minCount_limitDensity N ω'))
    (FiberCount.tendsto_sum_abs_normalized_wt_diff ω ω') (ev.mono fun e ⟨e1, e2⟩ => ?_)
  have h3 := (FiberCount.eval_eq_or_score_le_neg_max (FiberCount.even_wt ω' e) (hb' e) (hb e).1).resolve_left
    (by rw [e1, e2]; exact h.symm)
  have h4 := (abs_le.1 (abs_diagonal_score_sub_le (wt p ω e) (wt p ω' e) N (F e) (G e))).2
  dsimp only
  rw [sum_abs_div_pow_eq_int_sum_div, FiberCount.maxDiagonalScore_eq_of_maximizing (hb e), FiberCount.maxDiagonalScore_eq_of_maximizing (hb' e), ← add_div]
  refine div_le_div_of_nonneg_right ?_ (FiberCount.prime_pow_real_pos e).le
  exact_mod_cast (by linarith : diagonalPairScore (wt p ω e) N (F e) (G e) +
    diagonalPairScore (wt p ω' e) N (F' e) (G' e) ≤ ∑ v ∈ N, |(wt p ω e v : ℤ) - wt p ω' e v|)
theorem limitDensity_le_sum : limitDensity N ω ≤ ∑ v ∈ N, ω v := by
  obtain ⟨F, G, hb⟩ := FiberCount.exists_maximizing_pair_seq ω N
  rw [← NNReal.coe_le_coe, NNReal.coe_sum]
  refine le_of_tendsto_of_tendsto' (tendsto_minCount_limitDensity N ω)
    (tendsto_finsetSum N fun v _ => FiberCount.tendsto_normalized_wt ω v) fun e => ?_
  rw [FiberCount.maxDiagonalScore_eq_of_maximizing (hb e), ← Finset.sum_div]
  refine div_le_div_of_nonneg_right ?_ (FiberCount.prime_pow_real_pos e).le
  exact_mod_cast FiberCount.diagonalPairScore_le_sum_weights (wt p ω e) N (F e) (G e)
theorem limitDensity_mul_prime : limitDensity N (fun v => p * ω v) = p * limitDensity N ω ∧
    (0 < limitDensity N ω → limitSlopeMap N (fun v => p * ω v) = limitSlopeMap N ω) := by
  have h1 : (limitDensity N (fun v => p * ω v) : ℝ) = p * limitDensity N ω := by
    refine tendsto_nhds_unique (tendsto_minCount_limitDensity N _)
      ((((tendsto_minCount_limitDensity N ω).comp (tendsto_add_atTop_nat 1)).const_mul (p : ℝ)).congr fun e => ?_)
    simp only [Function.comp_apply, FiberCount.wt_mul_prime, pow_succ']
    rw [mul_div_assoc', mul_div_mul_left _ _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)]
  refine ⟨by exact_mod_cast h1, fun h0 => ?_⟩
  obtain ⟨F, G, hb⟩ := FiberCount.exists_maximizing_pair_seq ω N
  have hb1 : ∀ e, IsMaximizingPair (wt p (fun v => p * ω v) e) N (F (e + 1)) (G (e + 1)) := fun e => by
    rw [FiberCount.wt_mul_prime]; exact hb (e + 1)
  have hpos : 0 < limitDensity N (fun v => p * ω v) := by
    rw [← NNReal.coe_pos, h1]
    exact mul_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) (NNReal.coe_pos.2 h0)
  obtain ⟨e, he1, hShiftedEstimate⟩ := (((limitDensity_spec N _ (F <| · + 1) (G <| · + 1) hb1).2 hpos).and
    ((tendsto_add_atTop_nat 1).eventually ((limitDensity_spec N ω F G hb).2 h0))).exists
  exact he1.symm.trans hShiftedEstimate
end Real
end AuxiliaryTheory.PrimeCoordinates
