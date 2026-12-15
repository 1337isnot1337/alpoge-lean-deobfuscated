/- Reading edition
Defines even rounded weights 2⌊pᵉω/2⌋ and shows they divided by pᵉ tend to ω. Uses
maximizing pairs to compute the limiting density, gives N·min(ω,2−ω)−2 when positive,
proves continuity, and treats card 2 and 3.
-/

module
public import P.PrimeCoordinates.D.DiagonalPairLimitDensity
public import P.PrimeCoordinates.F.FrobeniusReductionOfPairScores
public import P.PrimeCoordinates.M.MobiusInvolutionOnZeroTwoThree

@[expose] public section

open Filter Topology Polynomial
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.Congruence3

def level2 (p : ℕ) (ω : ℝ≥0) (e : ℕ) : ℕ := 2 * ⌊(p : ℝ≥0) ^ e * ω / 2⌋₊

theorem wt_const_eq (p : ℕ) (ω : ℝ≥0) (e : ℕ) : wt p (fun _ => ω) e = fun _ => level2 p ω e := rfl

theorem even_roundedWeight (p : ℕ) (ω : ℝ≥0) (e : ℕ) : Even (level2 p ω e) := even_two_mul _

theorem roundedWeight_le_scaled (p : ℕ) (ω : ℝ≥0) (e : ℕ) : (level2 p ω e : ℝ) ≤ p ^ e * ω := by
  have h := NNReal.coe_le_coe.2 (Nat.floor_le (a := (p : ℝ≥0) ^ e * ω / 2) (by positivity))
  push_cast at h
  unfold level2
  push_cast
  linarith

theorem scaled_lt_roundedWeight_add_two (p : ℕ) (ω : ℝ≥0) (e : ℕ) : (p : ℝ) ^ e * ω < level2 p ω e + 2 := by
  have h := NNReal.coe_lt_coe.2 (Nat.lt_floor_add_one ((p : ℝ≥0) ^ e * ω / 2))
  push_cast at h
  unfold level2
  push_cast
  linarith

variable {p : ℕ} [Fact p.Prime]

theorem prime_pow_real_pos2 (e : ℕ) : (0 : ℝ) < (p : ℝ) ^ e := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) e

theorem tendsto_const_div_prime_pow (c : ℝ) : Tendsto (fun e : ℕ => c / (p : ℝ) ^ e) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop
      (tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast (Fact.out : p.Prime).one_lt))

theorem tendsto_roundedWeight_div_prime_pow (ω : ℝ≥0) : Tendsto (fun e => (level2 p ω e : ℝ) / (p : ℝ) ^ e) atTop (𝓝 ω) := by
  have hl : Tendsto (fun e : ℕ => (ω : ℝ) - 2 / (p : ℝ) ^ e) atTop (𝓝 ω) := by
    simpa using (tendsto_const_nhds (x := (ω : ℝ))).sub (tendsto_const_div_prime_pow (p := p) 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds (fun e => ?_) (fun e => ?_)
  · have hp := prime_pow_real_pos2 (p := p) e
    rw [le_div_iff₀ hp, sub_mul, div_mul_cancel₀ _ hp.ne']
    linarith [scaled_lt_roundedWeight_add_two p ω e]
  · rw [div_le_iff₀ (prime_pow_real_pos2 e)]
    linarith [roundedWeight_le_scaled p ω e]

variable (N : Finset (OnePoint (ZMod p))) (ω : ℝ≥0)

theorem exists_maximizing_pair_seq : ∃ f g : ℕ → (ZMod p)[X], ∀ e, IsMaximizingPair (fun _ => level2 p ω e) N (f e) (g e) := by
  choose f g h using fun e => exists_maximizing_nonneg (fun _ => level2 p ω e) (fun _ => even_roundedWeight p ω e) N
  exact ⟨f, g, fun e => (h e).1⟩

private theorem maximizing_pair_scores_tendsto {f g : ℕ → (ZMod p)[X]} (h : ∀ e, IsMaximizingPair (fun _ => level2 p ω e) N (f e) (g e)) :
    Tendsto (fun e => (diagonalPairScore (fun _ => level2 p ω e) N (f e) (g e) : ℝ) / p ^ e) atTop (𝓝 (uniformLimitDensity N ω)) ∧
      (0 < uniformLimitDensity N ω → ∀ᶠ e in atTop, projectivePairEval (f e) (g e) = squareInterp N ω) := by
  simpa only [wt_const_eq] using limitDensity_spec N (fun _ => ω) f g fun e => by
    rw [wt_const_eq]
    exact h e

theorem asymptoticScore_le_of_pair_bound {b c : ℝ} (h : ∀ (e : ℕ) (f g : (ZMod p)[X]), IsCoprime f g →
    (diagonalPairScore (fun _ => level2 p ω e) N f g : ℝ) ≤ b * p ^ e + c) : (uniformLimitDensity N ω : ℝ) ≤ b := by
  obtain ⟨f, g, hfg⟩ := exists_maximizing_pair_seq N ω
  have hu : Tendsto (fun e : ℕ => b + c / (p : ℝ) ^ e) atTop (𝓝 b) := by
    simpa using tendsto_const_nhds.add (tendsto_const_div_prime_pow (p := p) c)
  refine le_of_tendsto_of_tendsto' (maximizing_pair_scores_tendsto N ω hfg).1 hu fun e => ?_
  have hp := prime_pow_real_pos2 (p := p) e
  rw [div_le_iff₀ hp, add_mul, div_mul_cancel₀ _ hp.ne']
  linarith [h e (f e) (g e) (hfg e).1]

theorem score_and_eval_of_positive_formula (h : 0 < N.card * min (ω : ℝ) (2 - ω) - 2) :
    (uniformLimitDensity N ω : ℝ) = N.card * min (ω : ℝ) (2 - ω) - 2 ∧ squareInterp N ω = id := by
  have key : ∀ e : ℕ,
      (diagonalPairScore (wt p (fun _ => ω) e) N (expand _ (p ^ e) (1 : (ZMod p)[X]))
          (expand _ (p ^ e) X) : ℝ) / p ^ e =
        N.card * min ((level2 p ω e : ℝ) / p ^ e) (2 - (level2 p ω e : ℝ) / p ^ e) - 2 := fun e => by
    have hp := prime_pow_real_pos2 (p := p) e
    have h2 : (2 : ℝ) - level2 p ω e / p ^ e = (2 * p ^ e - level2 p ω e) / p ^ e := by field_simp
    rw [wt_const_eq, map_one, expand_X, diagonalScore_one_X_prime_pow, h2, min_div_div_right hp.le]
    push_cast
    field_simp
  have hl := ((((tendsto_roundedWeight_div_prime_pow (p := p) ω).min (tendsto_const_nhds.sub (tendsto_roundedWeight_div_prime_pow ω))).const_mul
    (N.card : ℝ)).sub_const 2).congr fun e => (key e).symm
  have := limitDensity_of_coprime N (fun _ => ω) (f := 1) (g := X) isCoprime_one_left h hl
  exact ⟨this.1, this.2.trans (by simpa using projectivePairEval_one_X_prime_pow (p := p) 0)⟩

theorem continuous_asymptoticScore : Continuous fun ω : ℝ≥0 => (uniformLimitDensity N ω : ℝ) := by
  refine (LipschitzWith.of_dist_le_mul (K := (N.card : ℝ≥0)) fun x y => ?_).continuous
  rw [Real.dist_eq, NNReal.dist_eq]
  simpa [Finset.sum_const, nsmul_eq_mul] using limitDensity_lipschitz N (fun _ => x) (fun _ => y)

theorem asymptoticScore_eq_on_closed_interval {u v : ℝ≥0} (huv : u < v)
    (h : ∀ x ∈ Set.Ioo u v, 0 < N.card * min (x : ℝ) (2 - x) - 2) (hω : ω ∈ Set.Icc u v) :
    (uniformLimitDensity N ω : ℝ) = N.card * min (ω : ℝ) (2 - ω) - 2 := by
  have heq :
      Set.EqOn (fun x : ℝ≥0 => (uniformLimitDensity N x : ℝ)) (fun x => N.card * min (x : ℝ) (2 - x) - 2)
          (Set.Ioo u v) :=
    fun x hx => (score_and_eval_of_positive_formula N x (h x hx)).1
  have hc := heq.closure (continuous_asymptoticScore N)
    ((continuous_const.mul
      (NNReal.continuous_coe.min (continuous_const.sub NNReal.continuous_coe))).sub continuous_const)
  rw [closure_Ioo huv.ne] at hc
  exact hc hω

theorem asymptoticScore_eq_zero_of_card_two (h2 : N.card = 2) : (uniformLimitDensity N ω : ℝ) = 0 := by
  refine le_antisymm (asymptoticScore_le_of_pair_bound N ω (b := 0) (c := 0) fun e f g hfg => ?_)
      (NNReal.coe_nonneg _)
  simpa using (Int.cast_le (R := ℝ)).2 (diagonalScore_nonpos_of_card_two (level2 p ω e) h2 hfg)

theorem asymptoticScore_eq_of_weight_le_one (h₁ : 2 ≤ (N.card : ℝ) * ω) (h₂ : ω ≤ 1) : (uniformLimitDensity N ω : ℝ) = N.card * ω - 2 := by
  have h₂' : (ω : ℝ) ≤ 1 := h₂
  have hOmegaNonneg : (0 : ℝ) ≤ ω := ω.2
  rcases Nat.lt_or_ge N.card 3 with hc | hc
  · have hc' : (N.card : ℝ) ≤ 2 := by exact_mod_cast Nat.lt_succ_iff.1 hc
    have : 2 ≤ N.card := by exact_mod_cast (show (2 : ℝ) ≤ N.card by nlinarith)
    have h2 : N.card = 2 := by omega
    rw [h2] at h₁ ⊢
    rw [asymptoticScore_eq_zero_of_card_two N ω h2]
    push_cast at h₁ ⊢
    linarith
  · have hk : (3 : ℝ) ≤ N.card := by exact_mod_cast hc
    have hu1 : (2 / N.card : ℝ≥0) < 1 := by
      rw [← NNReal.coe_lt_coe]; push_cast; rw [div_lt_one (by linarith)]; linarith
    have hx : ∀ x ∈ Set.Ioo (2 / N.card : ℝ≥0) 1, 0 < N.card * min (x : ℝ) (2 - x) - 2 := by
      rintro x ⟨hx1, hx2⟩
      rw [← NNReal.coe_lt_coe] at hx1 hx2
      push_cast at hx1 hx2
      rw [div_lt_iff₀ (by linarith)] at hx1
      rw [min_eq_left (by linarith)]; linarith
    have hω : ω ∈ Set.Icc (2 / N.card : ℝ≥0) 1 := by
      refine ⟨?_, h₂⟩
      rw [← NNReal.coe_le_coe]; push_cast; rw [div_le_iff₀ (by linarith)]; linarith
    rw [asymptoticScore_eq_on_closed_interval N ω hu1 hx hω, min_eq_left (by linarith)]

theorem asymptoticScore_card_three_upper (h3 : N.card = 3) (h₁ : 1 ≤ ω) (h₂ : 3 * ω ≤ 4) : (uniformLimitDensity N ω : ℝ) = 4 - 3 * ω := by
  have h₁' : (1 : ℝ) ≤ ω := h₁
  have h₂' : 3 * (ω : ℝ) ≤ 4 := by exact_mod_cast h₂
  have huv : (1 : ℝ≥0) < 4 / 3 := by
    rw [← NNReal.coe_lt_coe]
    push_cast
    norm_num
  have hx : ∀ x ∈ Set.Ioo (1 : ℝ≥0) (4 / 3), 0 < N.card * min (x : ℝ) (2 - x) - 2 := by
    rintro x ⟨hx1, hx2⟩
    rw [← NNReal.coe_lt_coe] at hx1 hx2
    push_cast at hx1 hx2
    rw [h3, min_eq_right (by linarith)]; push_cast; linarith
  have hω : ω ∈ Set.Icc (1 : ℝ≥0) (4 / 3) := by
    refine ⟨h₁, ?_⟩
    rw [← NNReal.coe_le_coe]
    push_cast
    linarith
  rw [asymptoticScore_eq_on_closed_interval N ω huv hx hω, h3, min_eq_right (by linarith)]
  push_cast
  ring

theorem roundedWeight_gap_le_six (h : ∀ i : ℤ, ¬ (2 * (p : ℝ) ^ i < 3 * ω ∧ 3 * (ω : ℝ) < 4 * (p : ℝ) ^ i)) {e j : ℕ}
    (hj : 2 * p ^ j < 3 * level2 p ω e) : 4 * (p : ℝ) ^ j - 3 * level2 p ω e ≤ 6 := by
  have hpe := prime_pow_real_pos2 (p := p) e
  have hj' : 2 * (p : ℝ) ^ j < 3 * level2 p ω e := by exact_mod_cast hj
  have h1 := roundedWeight_le_scaled p ω e
  have h2 := scaled_lt_roundedWeight_add_two p ω e
  by_contra hc
  refine h ((j : ℤ) - e) ?_
  rw [zpow_sub₀ (Nat.cast_pos.2 (Fact.out : p.Prime).pos).ne', zpow_natCast, zpow_natCast,
    ← mul_div_assoc, ← mul_div_assoc, div_lt_iff₀ hpe, lt_div_iff₀ hpe]
  constructor <;> nlinarith

theorem asymptoticScore_le_of_no_pow_window (h3 : N.card = 3)
    (h : ∀ i : ℤ, ¬ (2 * (p : ℝ) ^ i < 3 * ω ∧ 3 * (ω : ℝ) < 4 * (p : ℝ) ^ i)) : (uniformLimitDensity N ω : ℝ) ≤ 3 * ω / 5 := by
  refine asymptoticScore_le_of_pair_bound N ω (c := 6) fun e f g hfg => ?_
  have hL := roundedWeight_le_scaled p ω e
  have h0 : (0 : ℝ) ≤ 3 * ω / 5 * p ^ e := by positivity
  rcases three_point_score_le_or_frobenius (level2 p ω e) h3 hfg with h5 | ⟨j, rfl, hj, -⟩
  · have : (5 : ℝ) * diagonalPairScore (fun _ => level2 p ω e) N f g ≤ 3 * level2 p ω e := by exact_mod_cast h5
    nlinarith
  · have ht :=
      (three_point_score_mul_X_pow_le (level2 p ω e) h3 (pow_ne_zero j (Fact.out : p.Prime).ne_zero) hfg).trans
      (min_le_right _ _)
    have : (diagonalPairScore (fun _ => level2 p ω e) N f (f * X ^ p ^ j) : ℝ)
        ≤ 4 * (p : ℝ) ^ j - 3 * level2 p ω e := by
      exact_mod_cast ht
    linarith [roundedWeight_gap_le_six ω h hj]

theorem exists_positive_pair_of_score_pos (h : 0 < uniformLimitDensity N ω) : ∃ (a : ℕ) (f g : (ZMod p)[X]), Even a ∧ IsCoprime f g ∧
    0 < diagonalPairScore (fun _ => a) N f g ∧ projectivePairEval f g = squareInterp N ω := by
  obtain ⟨f, g, hfg⟩ := exists_maximizing_pair_seq N ω
  obtain ⟨ht, hEventually⟩ := maximizing_pair_scores_tendsto N ω hfg
  obtain ⟨e, he, hESpec⟩ := ((ht.eventually_const_lt (NNReal.coe_pos.2 h)).and (hEventually h)).exists
  refine ⟨level2 p ω e, f e, g e, even_roundedWeight p ω e, (hfg e).1, ?_, hESpec⟩
  exact_mod_cast (div_pos_iff_of_pos_right (prime_pow_real_pos2 e)).1 he

end AuxiliaryTheory.PrimeCoordinates.Congruence3
