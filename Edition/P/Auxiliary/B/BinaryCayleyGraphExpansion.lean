/- Reading edition
Uses character sums to establish cut expansion for binary Cayley graphs and derives
connectivity and existence of spanning generator families with explicit sizes.
-/

module

public import P.Auxiliary.D.DyadicApproximationsBySignNetworks
import Q.AdditionalResults.B.BinaryFourierExpansionAndCharacterBounds

@[expose] public section

open Finset

namespace AuxiliaryTheory.FourPointObstruction.OneHotPermutationExpansion

open TensorRestrictions SignedSumProduct

variable {k D : ℕ}

private theorem translation_cut_eq_character_sum (S : BinaryVector k → Prop) [DecidablePred S] {c : BinaryVector k → ℝ}
    (hc : ∀ u, (if S u then 1 else 0 : ℝ) = ∑ ξ, c ξ * walshMatrix ℝ k ξ u) (g : BinaryVector k) :
    ∑ u, (if S u ↔ S (u + g) then 0 else 1 : ℝ) = 2 * #{u | S u} - 2 * (2 ^ k * ∑ ξ, c ξ ^ 2 * walshMatrix ℝ k ξ g) := by
  have hshift : ∑ u, (if S (u + g) then 1 else 0 : ℝ) = ∑ u, if S u then 1 else 0 :=
    Equiv.sum_comp (Equiv.addRight g) fun u => if S u then 1 else 0
  rw [← conv c g, ← sum_boole, two_mul (∑ u, _), mul_sum]
  nth_rewrite 2 [← hshift]
  rw [← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun u _ => ?_
  rw [← hc, ← hc]
  by_cases h : S u <;> by_cases h' : S (u + g) <;> simp [h, h']
  norm_num

private theorem cut_product_le_of_character_bound (g : Fin D → BinaryVector k) (hg : ∀ ξ ≠ 0, 2 * ∑ p, walshMatrix ℝ k ξ (g p) ≤ D) (S : BinaryVector k → Prop)
    [DecidablePred S] : (D : ℝ) * (#{u | S u} * (2 ^ k - #{u | S u})) ≤
      2 ^ k * ∑ p, ∑ u, if S u ↔ S (u + g p) then (0 : ℝ) else 1 := by
  obtain ⟨c, c0, hc⟩ := exists_walsh_expansion fun u => if S u then 1 else 0
  rw [sum_boole] at c0
  have hCount3 : (#{u | S u} : ℝ) = 2 ^ k * ∑ ξ, c ξ ^ 2 := by
    have := translation_cut_eq_character_sum S hc 0
    simp only [add_zero, ite_true, sum_const_zero, walshMatrix_comm _ (0 : BinaryVector k), walshMatrix_zero_left, mul_one] at this
    linarith
  have hSumBound : ∑ ξ, c ξ ^ 2 * (2 * ∑ p, walshMatrix ℝ k ξ (g p)) ≤ (∑ ξ, c ξ ^ 2) * D + c 0 ^ 2 * D := by
    rw [sum_mul, ← sum_ite_eq_of_mem' univ 0 (fun ξ => c ξ ^ 2 * D) (mem_univ _), ← sum_add_distrib]
    refine sum_le_sum fun ξ _ => ?_
    by_cases q : ξ = 0
    · simp [q, walshMatrix_zero_left]
      linarith
    · simpa [q] using mul_le_mul_of_nonneg_left (hg ξ q) (sq_nonneg (c ξ))
  simp only [mul_left_comm _ (2 : ℝ), ← mul_sum _ _ (2 : ℝ)] at hSumBound
  simp only [translation_cut_eq_character_sum S hc, sum_sub_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [sum_comm]
  simp only [← mul_sum]
  have hN : (0 : ℝ) < 2 ^ k := by positivity
  have := mul_le_mul_of_nonneg_left hSumBound (mul_pos hN hN).le
  linear_combination this - D * 2 ^ k * hCount3 + D * (c 0 * 2 ^ k + #{u | S u}) * c0

private theorem cut_expansion_of_character_bound (g : Fin D → BinaryVector k) (hg : ∀ ξ ≠ 0, 2 * ∑ p, walshMatrix ℝ k ξ (g p) ≤ D) (S : BinaryVector k → Prop)
    [DecidablePred S] :
    D * min #{u | S u} #{u | ¬ S u} ≤ 2 * #{p : BinaryVector k × Fin D | ¬ (S p.1 ↔ S (p.1 + g p.2))} := by
  have h := cut_product_le_of_character_bound g hg S
  have hSumRewrite : ∑ p, ∑ u, (if S u ↔ S (u + g p) then (0 : ℝ) else 1) =
      #{p : BinaryVector k × Fin D | ¬ (S p.1 ↔ S (p.1 + g p.2))} := by
    rw [← sum_boole, Fintype.sum_prod_type_right]
    simp only [ite_not]
  have hCardSum : #{u | S u} + #{u | ¬ S u} = 2 ^ k := by
    rw [card_filter_add_card_filter_not]
    simp
  rw [hSumRewrite, show (2 : ℝ) ^ k - #{u | S u} = #{u | ¬ S u} from sub_eq_of_eq_add' (by exact_mod_cast hCardSum.symm)] at h
  replace h : D * (#{u | S u} * #{u | ¬ S u}) ≤ 2 ^ k * #{p : BinaryVector k × Fin D | ¬ (S p.1 ↔ S (p.1 + g p.2))} := by
    exact_mod_cast h
  refine Nat.le_of_mul_le_mul_left ?_ (Nat.two_pow_pos k)
  have hMinBound : 2 ^ k * min #{u | S u} #{u | ¬ S u} ≤ 2 * (#{u | S u} * #{u | ¬ S u}) := by
    rw [← hCardSum]
    rcases le_total #{u | S u} #{u | ¬ S u} with q | q
    · rw [min_eq_left q]
      nlinarith
    · rw [min_eq_right q]
      nlinarith
  nlinarith [Nat.mul_le_mul_left D hMinBound]

theorem connected_of_cut_expansion (hD : 0 < D) {g : Fin D → Fin k → BinaryField}
    (hg : ∀ (S : (Fin k → BinaryField) → Prop) [DecidablePred S], D * min #{u | S u} #{u | ¬ S u} ≤
      2 * #{p : (Fin k → BinaryField) × Fin D | ¬ (S p.1 ↔ S (p.1 + g p.2))})
    (S : (Fin k → BinaryField) → Prop) (hS : ∀ u p, S u ↔ S (u + g p)) (u v : Fin k → BinaryField) (hu : S u) : S v := by
  classical
  by_contra hWitness
  have h := hg S
  simp only [← hS, not_true, filter_false, card_empty] at h
  have h1 : 0 < #{u | S u} := card_pos.2 ⟨u, by simpa⟩
  have h2 : 0 < #{u | ¬ S u} := card_pos.2 ⟨v, by simpa⟩
  exact absurd h (not_le.2 (Nat.mul_pos hD (lt_min h1 h2)))

theorem exists_expander_generators (a : ℕ) : ∃ g : Fin (4 ^ a) → Fin (a * a) → BinaryField, Submodule.span BinaryField (Set.range g) = ⊤ ∧
    ∀ (S : (Fin (a * a) → BinaryField) → Prop) [DecidablePred S],
      4 ^ a * min #{u | S u} #{u | ¬ S u} ≤
        2 * #{p : (Fin (a * a) → BinaryField) × Fin (4 ^ a) | ¬ (S p.1 ↔ S (p.1 + g p.2))} := by
  obtain ⟨g, hg⟩ := exists_walsh_sum_le_half (k := a * a) a le_rfl
  have hCount := fun S [DecidablePred S] => cut_expansion_of_character_bound g (by exact_mod_cast hg) S
  refine ⟨g, eq_top_iff.2 fun v _ => ?_, hCount⟩
  refine connected_of_cut_expansion (by positivity) hCount (· ∈ Submodule.span BinaryField (Set.range g)) (fun u p => ?_) 0 v
    (zero_mem _)
  exact (Submodule.add_mem_iff_left _ (Submodule.subset_span (Set.mem_range_self p))).symm

end AuxiliaryTheory.FourPointObstruction.OneHotPermutationExpansion
