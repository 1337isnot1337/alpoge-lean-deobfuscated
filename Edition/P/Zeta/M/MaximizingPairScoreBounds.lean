/- Reading edition
Bounds the diagonal pair score of coprime polynomial pairs over projective-line points,
shows that a maximizer exists, and deduces that a limiting density for three weighted
points is at most 1/p.
-/

module
public import P.PrimeCoordinates.D.DiagonalPairLimitDensity
public import P.PrimeCoordinates.R.RoundedWeightLimitingDensity

@[expose] public section

open Filter Topology Polynomial
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Filter

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.PrimeCoordinates.Congruence3

namespace PairScoreBounds

theorem min_le_reflect (a b : ℤ) : min a (2 * b - a) ≤ b := by
  rcases le_total a b with h | h
  · exact min_le_of_left_le h
  · exact min_le_of_right_le (by linarith)

section Field

variable {k : Type} [Field k]

theorem pairScore_le_sum_sub_two_deg (a : OnePoint k → ℕ) (N : Finset (OnePoint k)) (f g : k[X]) :
    diagonalPairScore a N f g ≤ ∑ v ∈ N, (a v : ℤ) - 2 * (pairDegree f g : ℤ) := by
  have h : ∑ v ∈ N, localPairScore (a v) v v f g ≤ ∑ v ∈ N, (a v : ℤ) :=
    Finset.sum_le_sum fun v _ => localPairScore_le_weight (a v) v v f g
  show ∑ v ∈ N, localPairScore (a v) (id v) (id v) f g - 2 * (pairDegree f g : ℤ) ≤ _
  exact sub_le_sub_right h _

theorem exists_maximizing_pair2 (a : OnePoint k → ℕ) (N : Finset (OnePoint k)) :
    ∃ f g : k[X], IsMaximizingPair a N f g := by
  classical
  obtain ⟨m, ⟨f, g, hfg, rfl⟩, hm⟩ :=
    Int.exists_greatest_of_bdd (P := fun z => ∃ f g : k[X], IsCoprime f g ∧ diagonalPairScore a N f g = z)
      ⟨∑ v ∈ N, (a v : ℤ), by
        rintro z ⟨f, g, -, rfl⟩
        have h1 := pairScore_le_sum_sub_two_deg a N f g
        have h2 : (0 : ℤ) ≤ (pairDegree f g : ℤ) := by positivity
        linarith⟩
      ⟨_, 1, 0, isCoprime_one_left, rfl⟩
  exact ⟨f, g, hfg, fun f' g' h' => hm _ ⟨f', g', h', rfl⟩⟩

theorem pairScore_le_of_deg_zero (a : OnePoint k → ℕ) {N : Finset (OnePoint k)} (hN : N.Nonempty)
    {f g : k[X]} (h : IsCoprime f g) (hD : pairDegree f g = 0) :
    ∃ v ∈ N, diagonalPairScore a N f g ≤ 2 * (a v : ℤ) - ∑ u ∈ N, (a u : ℤ) := by
  classical
  have hDiagLeNegA : ∀ u, targetPolynomial u f g ≠ 0 → localPairScore (a u) u u f g ≤ -(a u : ℤ) := by
    intro u hu
    rw [localPairScore_of_target_ne_zero _ _ _ hu]
    have h1 := projectiveVanishingOrder_le hu (nat_degree_target_polynomial_le2 u f g) u
    have h2 : (projectiveVanishingOrder u (pairDegree f g) (targetPolynomial u f g) : ℤ) ≤ 0 := by
      have : projectiveVanishingOrder u (pairDegree f g) (targetPolynomial u f g) = 0 := by omega
      rw [this]; rfl
    exact min_le_of_right_le (by linarith)
  have hEval13 : diagonalPairScore a N f g = ∑ u ∈ N, localPairScore (a u) u u f g := by
    show ∑ u ∈ N, localPairScore (a u) (id u) (id u) f g - 2 * (pairDegree f g : ℤ) = _
    rw [hD]; simp
  by_cases hz : ∃ v ∈ N, targetPolynomial v f g = 0
  · obtain ⟨v, hWitness, hVSpec⟩ := hz
    refine ⟨v, hWitness, ?_⟩
    rw [hEval13]
    have hs : ∑ u ∈ N, localPairScore (a u) u u f g ≤
        ∑ u ∈ N, ((if u = v then 2 * (a u : ℤ) else 0) - (a u : ℤ)) := by
      refine Finset.sum_le_sum fun u _ => ?_
      split_ifs with huv
      · have := localPairScore_le_weight (a u) u u f g
        linarith
      · have := hDiagLeNegA u fun h0 => huv (target_unique_of_eq_zero h h0 hVSpec)
        linarith
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', if_pos hWitness] at hs
    exact hs
  · push_neg at hz
    obtain ⟨v, hWitness⟩ := hN
    refine ⟨v, hWitness, ?_⟩
    rw [hEval13]
    have hs : ∑ u ∈ N, localPairScore (a u) u u f g ≤ ∑ u ∈ N, -(a u : ℤ) :=
      Finset.sum_le_sum fun u hu => hDiagLeNegA u (hz u hu)
    rw [Finset.sum_neg_distrib] at hs
    have : (0 : ℤ) ≤ a v := Int.natCast_nonneg _
    linarith

end Field

variable {p : ℕ} [Fact p.Prime]

theorem pairScore_le_pow_of_deg_ne_zero (a : OnePoint (ZMod p) → ℕ) {N : Finset (OnePoint (ZMod p))} (h3 : N.card = 3)
    {f g : (ZMod p)[X]} (h : IsCoprime f g) (hD : pairDegree f g ≠ 0) :
    ∃ i : ℕ, diagonalPairScore a N f g ≤ (p : ℤ) ^ i ∧ diagonalPairScore a N f g ≤ ∑ v ∈ N, (a v : ℤ) - 2 * (p : ℤ) ^ i := by
  classical
  have hl : ∀ v, targetPolynomial v f g ≠ 0 := fun v h0 => hD (pairDegree_zero_of_target_zero h h0)
  have hEval13 : diagonalPairScore a N f g = ∑ v ∈ N, min (a v : ℤ) (2 * (projectiveVanishingOrder v (pairDegree f g) (targetPolynomial v f g) : ℤ) - a v) -
      2 * (pairDegree f g : ℤ) := by
    show ∑ v ∈ N, localPairScore (a v) (id v) (id v) f g - 2 * (pairDegree f g : ℤ) = _
    congr 1
    exact Finset.sum_congr rfl fun v _ => localPairScore_of_target_ne_zero _ _ _ (hl v)
  rw [hEval13]
  obtain ⟨i, f₀, g₀, rfl, rfl, hc, hW⟩ := exists_frobenius_pair_wronskian_ne h hD
  have hResultantNe : pairDegree f₀ g₀ ≠ 0 := by
    intro h0; apply hD; rw [pairDegree_pow, h0, mul_zero]
  refine ⟨i, ?_⟩
  simp_rw [target_order_frobenius hc hResultantNe i, pairDegree_pow]
  have hBound := sum_target_order_add_two_le hW N
  rw [h3] at hBound
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp h3
  simp only [Finset.sum_insert (show x ∉ ({y, z} : Finset _) by simp [hxy, hxz]),
    Finset.sum_insert (show y ∉ ({z} : Finset _) by simp [hyz]), Finset.sum_singleton] at hBound ⊢
  push_cast
  have hPowNonneg : (0 : ℤ) ≤ (p : ℤ) ^ i := by positivity
  generalize projectiveVanishingOrder x (pairDegree f₀ g₀) (targetPolynomial x f₀ g₀) = o₁ at hBound ⊢
  generalize projectiveVanishingOrder y (pairDegree f₀ g₀) (targetPolynomial y f₀ g₀) = o₂ at hBound ⊢
  generalize projectiveVanishingOrder z (pairDegree f₀ g₀) (targetPolynomial z f₀ g₀) = thirdOrder at hBound ⊢
  generalize pairDegree f₀ g₀ = D at hBound hResultantNe ⊢
  generalize (p : ℤ) ^ i = q at hPowNonneg ⊢
  have hs : (o₁ : ℤ) + o₂ + thirdOrder ≤ 2 * D + 1 := by omega
  have hD1 : (1 : ℤ) ≤ D := by omega
  have hqs := mul_le_mul_of_nonneg_left hs hPowNonneg
  have hScaledDLe := mul_le_mul_of_nonneg_left hD1 hPowNonneg
  have m₁ := min_le_reflect (a x : ℤ) (q * o₁)
  have m₂ := min_le_reflect (a y : ℤ) (q * o₂)
  have m₃ := min_le_reflect (a z : ℤ) (q * thirdOrder)
  have n₁ := min_le_left (a x : ℤ) (2 * (q * o₁) - a x)
  have n₂ := min_le_left (a y : ℤ) (2 * (q * o₂) - a y)
  have n₃ := min_le_left (a z : ℤ) (2 * (q * thirdOrder) - a z)
  constructor <;> nlinarith

theorem weighted_pairScore_le {N : Finset (OnePoint (ZMod p))} (hN : N.card = 3) {ω : OnePoint (ZMod p) → ℝ≥0}
    (hsum : ∑ v ∈ N, ω v ≤ 1) (hWeightHalf : ∀ v ∈ N, 2 * ω v ≤ ∑ u ∈ N, ω u) (e : ℕ) {f g : (ZMod p)[X]}
    (h : IsCoprime f g) : (diagonalPairScore (wt p ω e) N f g : ℝ) ≤ 1 / p * (p : ℝ) ^ e + 6 := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hp0 : (0 : ℝ) < p := by linarith
  have hpe : (0 : ℝ) < (p : ℝ) ^ e := pow_pos hp0 e
  have hInvPMulPowNonneg : 0 ≤ 1 / (p : ℝ) * (p : ℝ) ^ e := by positivity
  have hOmegaSumLeOne : ∑ v ∈ N, (ω v : ℝ) ≤ 1 := by exact_mod_cast hsum
  have hWtSumLePowMulOmegaSum : ∑ v ∈ N, (wt p ω e v : ℝ) ≤ (p : ℝ) ^ e * ∑ v ∈ N, (ω v : ℝ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun v _ => roundedWeight_le_scaled p (ω v) e
  have hlo : (p : ℝ) ^ e * ∑ v ∈ N, (ω v : ℝ) ≤ ∑ v ∈ N, (wt p ω e v : ℝ) + 6 := by
    have hs : ∑ v ∈ N, (p : ℝ) ^ e * (ω v : ℝ) ≤ ∑ v ∈ N, ((wt p ω e v : ℝ) + 2) :=
      Finset.sum_le_sum fun v _ => (scaled_lt_roundedWeight_add_two p (ω v) e).le
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, hN] at hs
    norm_num at hs
    linarith
  by_cases hD : pairDegree f g = 0
  · obtain ⟨v, hWitness, hle⟩ :=
      pairScore_le_of_deg_zero (wt p ω e) (Finset.card_pos.mp (by rw [hN]; norm_num)) h hD
    have hScoreLeTwiceWtSubSum : (diagonalPairScore (wt p ω e) N f g : ℝ) ≤ 2 * (wt p ω e v : ℝ) - ∑ u ∈ N, (wt p ω e u : ℝ) := by
      exact_mod_cast hle
    have hv1 : (wt p ω e v : ℝ) ≤ (p : ℝ) ^ e * ω v := roundedWeight_le_scaled p (ω v) e
    have ht : 2 * (ω v : ℝ) ≤ ∑ u ∈ N, (ω u : ℝ) := by exact_mod_cast hWeightHalf v hWitness
    have ht' := mul_le_mul_of_nonneg_left ht hpe.le
    linarith
  · obtain ⟨i, h1, h2⟩ := pairScore_le_pow_of_deg_ne_zero (wt p ω e) hN h hD
    have hScoreLePPowI : (diagonalPairScore (wt p ω e) N f g : ℝ) ≤ (p : ℝ) ^ i := by exact_mod_cast h1
    have hScoreLeSumSubTwicePow : (diagonalPairScore (wt p ω e) N f g : ℝ) ≤ ∑ v ∈ N, (wt p ω e v : ℝ) - 2 * (p : ℝ) ^ i := by
      exact_mod_cast h2
    rcases lt_or_ge i e with hi | hi
    · have hpi : (p : ℝ) ^ i * p ≤ (p : ℝ) ^ e := by
        rw [← pow_succ]; exact pow_le_pow_right₀ hp1 hi
      have h3 : (p : ℝ) ^ i ≤ 1 / p * (p : ℝ) ^ e := by
        rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hp0]; linarith
      linarith
    · have hpi : (p : ℝ) ^ e ≤ (p : ℝ) ^ i := pow_le_pow_right₀ hp1 hi
      have h3 := mul_le_mul_of_nonneg_left hOmegaSumLeOne hpe.le
      linarith

end PairScoreBounds

open PairScoreBounds

variable {p : ℕ} [Fact p.Prime]

theorem limitDensity_le_inv_p (hp : 7 ≤ p) {N : Finset (OnePoint (ZMod p))} (hN : N.card = 3)
    {ω : OnePoint (ZMod p) → ℝ≥0} (hsum : ∑ v ∈ N, ω v ≤ 1) (hWeightHalf : ∀ v ∈ N, 2 * ω v ≤ ∑ u ∈ N, ω u) :
    (limitDensity N ω : ℝ) ≤ 1 / p := by
  have hExistsPairForAllE : ∀ e, ∃ f g : (ZMod p)[X], IsMaximizingPair (wt p ω e) N f g := fun e => exists_maximizing_pair2 _ N
  choose f g hfg using hExistsPairForAllE
  have hlim := (limitDensity_spec N ω f g hfg).1
  have hR : Tendsto (fun e : ℕ => 1 / (p : ℝ) + 6 / (p : ℝ) ^ e) atTop (𝓝 (1 / (p : ℝ))) := by
    have := (tendsto_const_nhds : Tendsto (fun _ : ℕ => 1 / (p : ℝ)) atTop (𝓝 (1 / (p : ℝ)))).add
      (tendsto_const_div_prime_pow (p := p) 6)
    rwa [add_zero] at this
  refine le_of_tendsto_of_tendsto' hlim hR fun e => ?_
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hpe : (0 : ℝ) < (p : ℝ) ^ e := pow_pos hp0 e
  have hb := weighted_pairScore_le hN hsum hWeightHalf e (hfg e).1
  rw [div_le_iff₀ hpe, add_mul, div_mul_cancel₀ (6 : ℝ) hpe.ne']
  linarith

end ZetaTheory.Filter
