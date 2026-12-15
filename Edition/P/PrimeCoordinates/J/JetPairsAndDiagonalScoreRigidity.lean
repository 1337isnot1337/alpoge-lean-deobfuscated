/- Reading edition
Constructs polynomial pairs satisfying jet constraints with prescribed determinant and
proves existence, positive-score uniqueness up to proportionality, and weight stability
for diagonal scores.
-/

module

public import P.PrimeCoordinates.P.PolynomialPairVanishingScores
import P.PrimeCoordinates.P.PairDefectScoreBounds

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates

section Split
variable {k : Type} [Field k] {ι : Type}
open WeightedSupport in
theorem exists_jet_pair_det (n : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) (hb : Set.InjOn b N) :
    ∃ (G : ℕ) (x y x' y' : k[X]), G ≤ ∑ v ∈ N, n v ∧ SatisfiesJetConstraints n N b l (∑ v ∈ N, n v - G) x y ∧
      SatisfiesJetConstraints n N b l (∑ v ∈ N, n v + G) x' y' ∧ x * y' - y * x' = finiteVanishingProduct n N b := by
  obtain ⟨D, D', x, y, x', y', hD, hs, h, h', hd⟩ := exists_pair_det_eq_vanishingProduct (fun v => 2 * n v) N b l hb
  rw [← Finset.mul_sum] at hs
  exact ⟨∑ v ∈ N, n v - D, x, y, x', y', by omega, iff_coefficientSpace_double.2 (by convert h using 1; omega),
    iff_coefficientSpace_double.2 (by convert h' using 1; omega), vanishingProduct_double_eq n N b ▸ hd⟩
open WeightedSupport in
theorem pairScore_dichotomy {n : ι → ℕ} {N : Finset ι} {b l : ι → OnePoint k} (hb : Set.InjOn b N)
    {G : ℕ} {x y x' y' : k[X]} (hG : G ≤ ∑ v ∈ N, n v) (h : SatisfiesJetConstraints n N b l (∑ v ∈ N, n v - G) x y)
    (h' : SatisfiesJetConstraints n N b l (∑ v ∈ N, n v + G) x' y') (hd : x * y' - y * x' = finiteVanishingProduct n N b)
    {f g : k[X]} (hfg : IsCoprime f g) :
    (f * y = g * x → pairScore (fun v => 2 * n v) N b l f g = 2 * G) ∧
      (f * y ≠ g * x → pairScore (fun v => 2 * n v) N b l f g ≤ -(2 * G)) := by
  have hs : ∑ v ∈ N, 2 * n v = 2 * ∑ v ∈ N, n v := (Finset.mul_sum ..).symm
  have h0 : x * y' - y * x' ≠ 0 := hd ▸ vanishingProduct_double_eq n N b ▸ vanishingProduct_ne_zero _ N b
  rw [pair_score_eq_sum_sub_twice_defect]
  have s := iff_coefficientSpace_double.1 h; have s' := iff_coefficientSpace_double.1 h'
  exact ⟨fun e => by have := pairDefect_eq_of_complementary_degrees hb s s' (by omega) h0 hfg e; omega,
    fun e => by have := sum_le_defect_add_degree_of_det_ne hb s e; omega⟩
private theorem exists_even_degree_separating_pair {a : OnePoint k → ℕ} (ha : ∀ v, Even (a v)) (N) :
    ∃ (G : ℕ) (x y : k[X]), (x ≠ 0 ∨ y ≠ 0) ∧ ∀ f g, IsCoprime f g →
      (f * y = g * x → diagonalPairScore a N f g = 2 * G) ∧ (f * y ≠ g * x → diagonalPairScore a N f g ≤ -(2 * G)) := by
  obtain ⟨G, x, y, x', y', hG, h, h', hd⟩ :=
    exists_jet_pair_det (fun v => a v / 2) N id id (Set.injOn_id _)
  have hDoubleHalfEq : (fun v => 2 * (a v / 2)) = a := funext fun v => Nat.two_mul_div_two_of_even (ha v)
  refine ⟨G, x, y, ?_, fun f g hfg => hDoubleHalfEq ▸ pairScore_dichotomy (Set.injOn_id _) hG h h' hd hfg⟩
  by_contra! hxy
  exact WeightedSupport.vanishingProduct_ne_zero (fun v => 2 * (a v / 2)) N id
    (by rw [WeightedSupport.vanishingProduct_double_eq, ← hd, hxy.1, hxy.2]; ring)
theorem exists_maximizing_nonneg (a : OnePoint k → ℕ) (ha : ∀ v, Even (a v)) (N : Finset (OnePoint k)) :
    ∃ f g, IsMaximizingPair a N f g ∧ 0 ≤ diagonalPairScore a N f g := by
  obtain ⟨G, x, y, -, hax⟩ := exists_even_degree_separating_pair ha N
  obtain ⟨f, g, hfg, e⟩ := WeightedSupport.exists_model_for_weighted_support x y
  have hG := (hax f g hfg).1 e
  refine ⟨f, g, ⟨hfg, fun f' g' h' => ?_⟩, by omega⟩
  by_cases e' : f' * y = g' * x
  · rw [(hax f' g' h').1 e', hG]
  · have := (hax f' g' h').2 e'; omega
theorem proportional_of_positive_scores {a : OnePoint k → ℕ} (ha : ∀ v, Even (a v)) {N : Finset (OnePoint k)}
    {f g f' g' : k[X]} (h : IsCoprime f g) (h' : IsCoprime f' g') (hp : 0 < diagonalPairScore a N f g)
    (hp' : 0 < diagonalPairScore a N f' g') : f * g' = f' * g := by
  obtain ⟨G, x, y, hxy, hax⟩ := exists_even_degree_separating_pair ha N
  have e : f * y = g * x := by_contra fun e => by have := (hax _ _ h).2 e; omega
  have e' : f' * y = g' * x := by_contra fun e => by have := (hax _ _ h').2 e; omega
  rw [← sub_eq_zero]
  rcases hxy with hx | hy
  · exact (mul_eq_zero.1 (by linear_combination f' * e - f * e' :
      (f * g' - f' * g) * x = 0)).resolve_right hx
  · exact (mul_eq_zero.1 (by linear_combination g' * e - g * e' :
      (f * g' - f' * g) * y = 0)).resolve_right hy
theorem projectivePairEval_eq_of_proportional {f g f' g' : k[X]} (h : IsCoprime f g) (h' : IsCoprime f' g')
    (e : f * g' = f' * g) : projectivePairEval f g = projectivePairEval f' g' := by
  obtain ⟨c, rfl, rfl⟩ :=
    WeightedSupport.exists_multiple_of_coprime_cross_eq h (by rw [e, mul_comm] : f * g' = g * f')
  obtain ⟨u, hu, rfl⟩ := Polynomial.isUnit_iff.1 (h'.isUnit_of_dvd' (dvd_mul_right c f)
    (dvd_mul_right c g))
  exact (WeightedSupport.projectivePairEval_const_mul hu.ne_zero f g).symm
theorem abs_diagonal_score_sub_le (a a' : OnePoint k → ℕ) (N : Finset (OnePoint k)) (f g : k[X]) :
    |diagonalPairScore a N f g - diagonalPairScore a' N f g| ≤ ∑ v ∈ N, |(a v : ℤ) - a' v| := by
  simp only [diagonalPairScore, pairScore, sub_sub_sub_cancel_right, ← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun v _ => WeightedSupport.local_score_weight_lipschitz _ _ _ _ f g)
end Split

end AuxiliaryTheory.PrimeCoordinates
