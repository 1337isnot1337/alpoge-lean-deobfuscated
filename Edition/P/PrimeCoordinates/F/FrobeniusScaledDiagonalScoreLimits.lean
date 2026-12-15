/- Reading edition
Studies how maximal diagonal pair scores scale under Frobenius expansion by p powers,
proves normalized maximal scores converge as rounded weights approach real weights, and
shows projective evaluations of maximizers eventually stabilize.
-/

module
public import P.PrimeCoordinates.D.DiagonalPairScoreMaximization

@[expose] public section

open Filter Topology Polynomial
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.FiberCount

variable {p : ℕ} [Fact p.Prime] {N : Finset (OnePoint (ZMod p))} {a a' : OnePoint (ZMod p) → ℕ}
  {f g : (ZMod p)[X]}

private theorem exists_maximizing_pair {k : Type} [Field k] (a : OnePoint k → ℕ) (N : Finset (OnePoint k)) :
    ∃ f g : k[X], IsMaximizingPair a N f g := by
  set S := {x | ∃ f g : k[X], IsCoprime f g ∧ diagonalPairScore a N f g = x}
  have hSNonempty : S.Nonempty := ⟨_, 1, 0, isCoprime_one_left, rfl⟩
  have hSBddAbove : BddAbove S := ⟨_, by rintro _ ⟨f, g, -, rfl⟩; exact diagonalPairScore_le_sum_weights a N f g⟩
  obtain ⟨f, g, hc, hfg⟩ := Int.csSup_mem hSNonempty hSBddAbove
  exact ⟨f, g, hc, fun f' g' h' => hfg ▸ le_csSup hSBddAbove ⟨f', g', h', rfl⟩⟩

section BasicProperties
theorem diagonalPairScore_expand_prime_pow (a : OnePoint (ZMod p) → ℕ) (N : Finset (OnePoint (ZMod p))) (f g : (ZMod p)[X])
    (j : ℕ) : diagonalPairScore (fun v => p ^ j * a v) N (expand _ (p ^ j) f) (expand _ (p ^ j) g) =
      p ^ j * diagonalPairScore a N f g := by
  induction j with
  | zero => simp [expand_one]
  | succ j ih => simp [pow_succ', mul_assoc, expand_mul, diagonalPairScore_expand_prime, ih]

theorem projectivePairEval_expand_prime_pow (f g : (ZMod p)[X]) (j : ℕ) :
    projectivePairEval (expand _ (p ^ j) f) (expand _ (p ^ j) g) = projectivePairEval f g := by
  induction j with
  | zero => simp [expand_one]
  | succ j ih => simp [pow_succ', expand_mul, projectivePairEval_expand_prime, ih]

theorem maximizingPair_expand_prime_pow (ha : ∀ v, Even (a v)) (h : IsMaximizingPair a N f g) (j : ℕ) :
    IsMaximizingPair (fun v => p ^ j * a v) N (expand _ (p ^ j) f) (expand _ (p ^ j) g) := by
  induction j with
  | zero => simpa [expand_one] using h
  | succ j ih => simpa [pow_succ', mul_assoc, expand_mul] using maximizingPair_expand_prime (fun v => (ha v).mul_left _) ih

theorem max_score_mul_prime_pow (ha : ∀ v, Even (a v)) (j : ℕ) : maxDiagonalScore (fun v => p ^ j * a v) N = p ^ j * maxDiagonalScore a N := by
  obtain ⟨f, g, h⟩ := exists_maximizing_pair a N
  rw [maxDiagonalScore_eq_of_maximizing (maximizingPair_expand_prime_pow ha h j), maxDiagonalScore_eq_of_maximizing h, diagonalPairScore_expand_prime_pow]
end BasicProperties

section RescaledSpace
theorem prime_pow_real_pos (e : ℕ) : (0 : ℝ) < (p : ℝ) ^ e := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) e

theorem normalized_diff_le_of_scaled_diff_le {x y : ℤ} {e j : ℕ}
    (h : |x - p ^ j * y| ≤ ∑ v ∈ N, |(a' v : ℤ) - ((p ^ j * a v : ℕ) : ℤ)|) :
    |(x : ℝ) / p ^ (e + j) - y / p ^ e| ≤ ∑ v ∈ N, |(a' v : ℝ) / p ^ (e + j) - a v / p ^ e| := by
  have hP := prime_pow_real_pos (p := p) (e + j)
  have key : ∀ u w : ℝ, u / p ^ (e + j) - w / p ^ e = (u - p ^ j * w) / p ^ (e + j) := fun u w => by
    rw [pow_add]; field_simp [(prime_pow_real_pos (p := p) e).ne', (prime_pow_real_pos (p := p) j).ne']
  simp_rw [key, abs_div, abs_of_pos hP, ← Finset.sum_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) hP.le

theorem normalized_max_score_diff_le (ha : ∀ v, Even (a v)) (ha' : ∀ v, Even (a' v)) (e j : ℕ) :
    |(maxDiagonalScore a' N : ℝ) / p ^ (e + j) - maxDiagonalScore a N / p ^ e| ≤
      ∑ v ∈ N, |(a' v : ℝ) / p ^ (e + j) - a v / p ^ e| := by
  apply normalized_diff_le_of_scaled_diff_le
  rw [← max_score_mul_prime_pow ha j]
  exact maxDiagonalScore_diff_le ha' fun v => (ha v).mul_left _

theorem normalized_expanded_score_diff_le (a a' : OnePoint (ZMod p) → ℕ) (f g : (ZMod p)[X]) (e j : ℕ) :
    |(diagonalPairScore a' N (expand _ (p ^ j) f) (expand _ (p ^ j) g) : ℝ) / p ^ (e + j) - diagonalPairScore a N f g / p ^ e| ≤
      ∑ v ∈ N, |(a' v : ℝ) / p ^ (e + j) - a v / p ^ e| := by
  apply normalized_diff_le_of_scaled_diff_le
  rw [← diagonalPairScore_expand_prime_pow]
  unfold diagonalPairScore pairScore
  rw [sub_sub_sub_cancel_right, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ => ?_)
  unfold localPairScore
  split_ifs
  · exact le_rfl
  refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
  rw [sub_sub_sub_cancel_left, abs_sub_comm (_ : ℤ), max_self]
end RescaledSpace

section Weights
variable (ω : OnePoint (ZMod p) → ℝ≥0)

omit [Fact p.Prime] in
theorem even_wt (e : ℕ) (v : OnePoint (ZMod p)) : Even (wt p ω e v) := even_two_mul _

omit [Fact p.Prime] in
private theorem rounded_weight_bounds (e : ℕ) (v : OnePoint (ZMod p)) :
    (wt p ω e v : ℝ) ≤ p ^ e * ω v ∧ (p : ℝ) ^ e * ω v < wt p ω e v + 2 := by
  have h1 := NNReal.coe_le_coe.mpr (Nat.floor_le (show (0 : ℝ≥0) ≤ (p : ℝ≥0) ^ e * ω v / 2 from zero_le))
  have h2 := NNReal.coe_lt_coe.mpr (Nat.lt_floor_add_one ((p : ℝ≥0) ^ e * ω v / 2))
  push_cast at h1 h2
  unfold wt; push_cast; constructor <;> linarith

theorem weaken_factorial_parameter (e : ℕ) (v : OnePoint (ZMod p)) : (wt p ω e v : ℝ) / p ^ e ≤ ω v := by
  rw [div_le_iff₀ (prime_pow_real_pos e)]; linarith [(rounded_weight_bounds ω e v).1]

theorem weight_sub_error_le_normalized_wt (e : ℕ) (v : OnePoint (ZMod p)) : (ω v : ℝ) - 2 / p ^ e ≤ (wt p ω e v : ℝ) / p ^ e := by
  rw [le_div_iff₀ (prime_pow_real_pos e), sub_mul, div_mul_cancel₀ _ (prime_pow_real_pos e).ne']
  linarith [(rounded_weight_bounds ω e v).2]

theorem tendsto_const_div_prime_pow (c : ℝ) : Tendsto (fun e : ℕ => c / (p : ℝ) ^ e) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast (Fact.out : p.Prime).one_lt))

theorem tendsto_normalized_wt (v : OnePoint (ZMod p)) : Tendsto (fun e => (wt p ω e v : ℝ) / p ^ e) atTop (𝓝 (ω v)) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using tendsto_const_nhds.sub (tendsto_const_div_prime_pow (p := p) 2))
    tendsto_const_nhds (weight_sub_error_le_normalized_wt ω · v) (weaken_factorial_parameter ω · v)

omit [Fact p.Prime] in
theorem wt_mul_prime (e : ℕ) : wt p (fun v => p * ω v) e = wt p ω (e + 1) := by
  funext v; simp only [wt, pow_succ, mul_assoc]

theorem tendsto_sequence (e : ℕ) : Tendsto (fun j => e + j) atTop atTop :=
  tendsto_atTop_mono (fun j => Nat.le_add_left j e) tendsto_id

theorem tendsto_sum_abs_normalized_wt_sub (c : OnePoint (ZMod p) → ℝ) (e : ℕ) :
    Tendsto (fun j => ∑ v ∈ N, |(wt p ω (e + j) v : ℝ) / p ^ (e + j) - c v|) atTop
      (𝓝 (∑ v ∈ N, |(ω v : ℝ) - c v|)) :=
  tendsto_finsetSum N fun v _ => (((tendsto_normalized_wt ω v).comp (tendsto_sequence e)).sub tendsto_const_nhds).abs

theorem tendsto_sum_abs_normalized_wt_diff (ω' : OnePoint (ZMod p) → ℝ≥0) :
    Tendsto (fun e => ∑ v ∈ N, |(wt p ω e v : ℝ) / p ^ e - (wt p ω' e v : ℝ) / p ^ e|) atTop
      (𝓝 (∑ v ∈ N, |(ω v : ℝ) - ω' v|)) :=
  tendsto_finsetSum N fun v _ => ((tendsto_normalized_wt ω v).sub (tendsto_normalized_wt ω' v)).abs
end Weights

section Limit
variable (ω : OnePoint (ZMod p) → ℝ≥0)

private theorem dist_normalized_max_score_le (N : Finset (OnePoint (ZMod p))) {e m : ℕ} (hm : e ≤ m) :
    dist ((maxDiagonalScore (wt p ω m) N : ℝ) / p ^ m) (maxDiagonalScore (wt p ω e) N / p ^ e) ≤ N.card * (2 / p ^ e) := by
  rw [Real.dist_eq]
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm
  refine (normalized_max_score_diff_le (even_wt ω e) (even_wt ω _) e j).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ _ fun v _ => abs_sub_le_iff.2 ?_).trans_eq (nsmul_eq_mul _ _)
  have hle : 2 / (p : ℝ) ^ (e + j) ≤ 2 / p ^ e := by
    gcongr
    exacts [prime_pow_real_pos e, by exact_mod_cast (Fact.out : p.Prime).one_lt.le]
  constructor <;> linarith [weaken_factorial_parameter ω (e + j) v, weight_sub_error_le_normalized_wt ω (e + j) v, weaken_factorial_parameter ω e v, weight_sub_error_le_normalized_wt ω e v]

theorem exists_normalized_max_score_limit (N : Finset (OnePoint (ZMod p))) :
    ∃ δ : ℝ≥0, Tendsto (fun e => (maxDiagonalScore (wt p ω e) N : ℝ) / p ^ e) atTop (𝓝 δ) := by
  have hc : CauchySeq fun e => (maxDiagonalScore (wt p ω e) N : ℝ) / p ^ e := by
    refine cauchySeq_of_le_tendsto_0 (fun e => 2 * (N.card * (2 / (p : ℝ) ^ e))) (fun n m e hn hm => ?_) ?_
    · rw [two_mul]
      exact (dist_triangle_right _ _ _).trans (add_le_add (dist_normalized_max_score_le ω N hn) (dist_normalized_max_score_le ω N hm))
    · simpa using ((tendsto_const_div_prime_pow (p := p) 2).const_mul (N.card : ℝ)).const_mul 2
  obtain ⟨δ, hδ⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨⟨δ, ge_of_tendsto' hδ fun e => div_nonneg ?_ (prime_pow_real_pos e).le⟩, hδ⟩
  obtain ⟨f, g, h⟩ := exists_maximizing_pair (wt p ω e) N
  exact_mod_cast maxDiagonalScore_eq_of_maximizing h ▸ maximizing_score_nonneg (even_wt ω e) h

theorem eventually_eval_eq_of_score_gap (h : IsCoprime f g) {e : ℕ}
    (hlt : ∑ v ∈ N, |(ω v : ℝ) - a v / p ^ e| < diagonalPairScore a N f g / p ^ e) {F G : ℕ → (ZMod p)[X]}
    (hFG : ∀ m, IsMaximizingPair (wt p ω m) N (F m) (G m)) : ∀ᶠ m in atTop, projectivePairEval (F m) (G m) = projectivePairEval f g := by
  obtain ⟨J, hEventuallyFromJ⟩ := eventually_atTop.1 ((tendsto_sum_abs_normalized_wt_sub ω (fun v => (a v : ℝ) / p ^ e) e).eventually
    (gt_mem_nhds hlt))
  refine eventually_atTop.2 ⟨e + J, fun m hm => ?_⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show e ≤ m by omega)
  have hd := (abs_le.1 (normalized_expanded_score_diff_le (N := N) a (wt p ω (e + j)) f g e j)).1
  have hpos := (div_pos_iff_of_pos_right (prime_pow_real_pos (e + j))).1 (by linarith [hEventuallyFromJ j (by omega)])
  rw [eval_eq_of_positive_score (even_wt ω _) (hFG _) (by simpa using h.map (expand (ZMod p) (p ^ j)).toRingHom)
    (by exact_mod_cast hpos), projectivePairEval_expand_prime_pow]

theorem exists_stable_eval_of_pos_limit {δ : ℝ} (hδ : Tendsto (fun e => (maxDiagonalScore (wt p ω e) N : ℝ) / p ^ e) atTop (𝓝 δ))
    (h0 : 0 < δ) : ∃ φ, ∀ F G : ℕ → (ZMod p)[X], (∀ m, IsMaximizingPair (wt p ω m) N (F m) (G m)) →
      ∀ᶠ m in atTop, projectivePairEval (F m) (G m) = φ := by
  obtain ⟨e, he1, heEstimate⟩ := ((hδ.eventually (lt_mem_nhds (half_lt_self h0))).and
    ((tendsto_const_div_prime_pow (p := p) (N.card * 2)).eventually (gt_mem_nhds (half_pos h0)))).exists
  obtain ⟨f, g, hb⟩ := exists_maximizing_pair (wt p ω e) N
  refine ⟨projectivePairEval f g, fun F G hFG => eventually_eval_eq_of_score_gap (a := wt p ω e) (e := e) ω hb.1 ?_ hFG⟩
  rw [maxDiagonalScore_eq_of_maximizing hb] at he1
  have : ∑ v ∈ N, |(ω v : ℝ) - wt p ω e v / p ^ e| ≤ N.card * (2 / p ^ e) := by
    refine (Finset.sum_le_card_nsmul _ _ _ fun v _ => abs_sub_le_iff.2 ⟨?_, ?_⟩).trans_eq (nsmul_eq_mul _ _) <;>
      linarith [weaken_factorial_parameter ω e v, weight_sub_error_le_normalized_wt ω e v, div_pos two_pos (prime_pow_real_pos (p := p) e)]
  rw [mul_div_assoc] at heEstimate; linarith

theorem exists_maximizing_pair_seq (N : Finset (OnePoint (ZMod p))) :
    ∃ F G : ℕ → (ZMod p)[X], ∀ m, IsMaximizingPair (wt p ω m) N (F m) (G m) := by
  choose F G h using fun m => exists_maximizing_pair (wt p ω m) N
  exact ⟨F, G, h⟩
end Limit

end AuxiliaryTheory.PrimeCoordinates.FiberCount
