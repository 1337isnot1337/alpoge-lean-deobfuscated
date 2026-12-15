/- Reading edition
Defines the maximal diagonal pair score over coprime polynomial pairs and proves a score
gap, uniqueness of projective evaluation among positive scorers, Lipschitz dependence on
weights, and multiplicativity under p-expansion.
-/

module
public import P.PrimeCoordinates.J.JetPairsAndDiagonalScoreRigidity

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.FiberCount

section Homogenize2
variable {k : Type} [Field k] {a : OnePoint k → ℕ} {N : Finset (OnePoint k)} {f g f' g' : k[X]}

theorem two_mul_half_eq_of_even {ι : Type} {a : ι → ℕ} (ha : ∀ v, Even (a v)) : (fun v => 2 * (a v / 2)) = a :=
  funext fun v => Nat.two_mul_div_two_of_even (ha v)

theorem exists_diagonal_score_gap (ha : ∀ v, Even (a v)) (N : Finset (OnePoint k)) :
    ∃ G : ℕ, ∀ f g : k[X], IsCoprime f g → diagonalPairScore a N f g = 2 * G ∨ diagonalPairScore a N f g ≤ -(2 * G) := by
  rw [← two_mul_half_eq_of_even ha]
  obtain ⟨G, x, y, x', y', hG, hs, hs', hd⟩ := exists_jet_pair_det (fun v => a v / 2) N id id (Set.injOn_id _)
  refine ⟨G, fun f g hfg => ?_⟩
  have cases := pairScore_dichotomy (Set.injOn_id _) hG hs hs' hd hfg
  exact (em (f * y = g * x)).imp cases.1 cases.2

theorem maximizing_score_nonneg (ha : ∀ v, Even (a v)) (h : IsMaximizingPair a N f g) : 0 ≤ diagonalPairScore a N f g := by
  obtain ⟨f₀, g₀, h₀, hp⟩ := exists_maximizing_nonneg a ha N
  exact hp.trans (h.2 f₀ g₀ h₀.1)

theorem maximizingPair_of_score_pos (ha : ∀ v, Even (a v)) (h : IsCoprime f g) (hp : 0 < diagonalPairScore a N f g) : IsMaximizingPair a N f g := by
  obtain ⟨G, hG⟩ := exists_diagonal_score_gap ha N
  have e := hG f g h
  exact ⟨h, fun f' g' h' => by have := hG f' g' h'; omega⟩

theorem eval_eq_or_score_le_neg_max (ha : ∀ v, Even (a v)) (h : IsMaximizingPair a N f g) (h' : IsCoprime f' g') :
    projectivePairEval f g = projectivePairEval f' g' ∨ diagonalPairScore a N f' g' ≤ -diagonalPairScore a N f g := by
  by_cases hp' : 0 < diagonalPairScore a N f' g'
  · exact Or.inl (projectivePairEval_eq_of_proportional h.1 h' (proportional_of_positive_scores ha h.1 h' (hp'.trans_le (h.2 f' g' h')) hp'))
  obtain ⟨G, hG⟩ := exists_diagonal_score_gap ha N
  have e := hG f g h.1
  have e' := hG f' g' h'
  have := maximizing_score_nonneg ha h
  right
  omega

theorem eval_eq_of_positive_score (ha : ∀ v, Even (a v)) (h : IsMaximizingPair a N f g) (h' : IsCoprime f' g')
    (hp : 0 < diagonalPairScore a N f' g') : projectivePairEval f g = projectivePairEval f' g' :=
  (eval_eq_or_score_le_neg_max ha h h').resolve_right fun e => by
    have := maximizing_score_nonneg ha h
    omega

def maxDiagonalScore (a : OnePoint k → ℕ) (N : Finset (OnePoint k)) : ℤ :=
  sSup {x | ∃ f g : k[X], IsCoprime f g ∧ diagonalPairScore a N f g = x}

theorem maxDiagonalScore_eq_of_maximizing (h : IsMaximizingPair a N f g) : maxDiagonalScore a N = diagonalPairScore a N f g := by
  rw [maxDiagonalScore]
  refine IsGreatest.csSup_eq ⟨⟨f, g, h.1, rfl⟩, ?_⟩
  rintro _ ⟨f', g', h', rfl⟩
  exact h.2 f' g' h'

theorem maxDiagonalScore_diff_le {a' : OnePoint k → ℕ} (ha : ∀ v, Even (a v)) (ha' : ∀ v, Even (a' v)) :
    |maxDiagonalScore a N - maxDiagonalScore a' N| ≤ ∑ v ∈ N, |(a v : ℤ) - a' v| := by
  obtain ⟨f, g, h, -⟩ := exists_maximizing_nonneg a ha N
  obtain ⟨f', g', h', -⟩ := exists_maximizing_nonneg a' ha' N
  rw [maxDiagonalScore_eq_of_maximizing h, maxDiagonalScore_eq_of_maximizing h', abs_le]
  have l1 := abs_le.1 (abs_diagonal_score_sub_le a a' N f g)
  have hAbsBounds := abs_le.1 (abs_diagonal_score_sub_le a a' N f' g')
  constructor <;> linarith [l1.1, l1.2, hAbsBounds.1, hAbsBounds.2, h.2 f' g' h'.1, h'.2 f g h.1]

theorem diagonalPairScore_le_sum_weights (a : OnePoint k → ℕ) (N : Finset (OnePoint k)) (f g : k[X]) :
    diagonalPairScore a N f g ≤ ∑ v ∈ N, (a v : ℤ) := by
  have hc : ∀ v ∈ N, localPairScore (a v) (id v) (id v) f g ≤ a v := fun v _ => by
    unfold localPairScore
    split_ifs <;> omega
  rw [diagonalPairScore, pairScore]
  linarith [Finset.sum_le_sum hc, Int.natCast_nonneg (pairDegree f g)]
end Homogenize2

section Expand
variable {k : Type} [Field k]

theorem pairDegree_expand (q : ℕ) (f g : k[X]) : pairDegree (expand k q f) (expand k q g) = q * pairDegree f g := by
  simp only [pairDegree, natDegree_expand, mul_comm _ q, Nat.mul_max_mul_left]

theorem targetPolynomial_expand (q : ℕ) (l : OnePoint k) (f g : k[X]) :
    targetPolynomial l (expand k q f) (expand k q g) = expand k q (targetPolynomial l f g) := by
  rcases l with _ | v
  · rfl
  · show expand k q g - C v * expand k q f = expand k q (g - C v * f)
    rw [map_sub, map_mul, expand_C]

theorem rootMultiplicity_pow_of_ne_zero (v : k) (q : k[X]) {n : ℕ} (hn : n ≠ 0) :
    rootMultiplicity v (q ^ n) = n * rootMultiplicity v q := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp [zero_pow hn]
  clear hn
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero n hq) hq), ih, add_one_mul]

variable {p : ℕ} [Fact p.Prime]

theorem projectiveVanishingOrder_expand_prime (b : OnePoint (ZMod p)) (D : ℕ) (q : (ZMod p)[X]) :
    projectiveVanishingOrder b (p * D) (expand _ p q) = p * projectiveVanishingOrder b D q := by
  rcases b with _ | c
  · show p * D - (expand _ p q).natDegree = p * (D - q.natDegree)
    rw [natDegree_expand, mul_comm q.natDegree, mul_tsub]
  · show rootMultiplicity c (expand _ p q) = p * rootMultiplicity c q
    rw [ZMod.expand_card, rootMultiplicity_pow_of_ne_zero c q (Fact.out : p.Prime).ne_zero]

theorem localPairScore_expand_prime (a : ℕ) (b l : OnePoint (ZMod p)) (f g : (ZMod p)[X]) :
    localPairScore (p * a) b l (expand _ p f) (expand _ p g) = p * localPairScore a b l f g := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  unfold localPairScore
  rw [targetPolynomial_expand, pairDegree_expand, projectiveVanishingOrder_expand_prime]
  simp only [expand_eq_zero hp]
  split_ifs
  · push_cast
    ring
  · push_cast
    rw [mul_min_of_nonneg _ _ (by positivity)]
    congr 1
    ring

theorem diagonalPairScore_expand_prime (a : OnePoint (ZMod p) → ℕ) (N : Finset (OnePoint (ZMod p))) (f g : (ZMod p)[X]) :
    diagonalPairScore (fun v => p * a v) N (expand _ p f) (expand _ p g) = p * diagonalPairScore a N f g := by
  simp only [diagonalPairScore, pairScore, localPairScore_expand_prime, pairDegree_expand]
  push_cast
  rw [mul_sub, Finset.mul_sum]
  ring

theorem projectivePairEval_expand_prime (f g : (ZMod p)[X]) : projectivePairEval (expand _ p f) (expand _ p g) = projectivePairEval f g := by
  funext s
  simp only [projectivePairEval, pairDegree_expand, coeff_expand_mul' (Fact.out : p.Prime).pos, expand_eval, ZMod.pow_card]

theorem jetConstraints_expand_prime {ι : Type} {n : ι → ℕ} {N : Finset ι} {b l : ι → OnePoint (ZMod p)} {D : ℕ}
    {x y : (ZMod p)[X]} (h : SatisfiesJetConstraints n N b l D x y) :
    SatisfiesJetConstraints (fun v => p * n v) N b l (p * D) (expand _ p x) (expand _ p y) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  obtain ⟨hx, hy, hPointwise⟩ := h
  refine ⟨?_, ?_, fun v hVCondition => ?_⟩
  · rw [natDegree_expand, mul_comm]
    gcongr
  · rw [natDegree_expand, mul_comm]
    gcongr
  rw [targetPolynomial_expand, expand_eq_zero hp, projectiveVanishingOrder_expand_prime]
  exact (hPointwise v hVCondition).imp id fun e => (mul_left_comm 2 p (n v)).trans_le (Nat.mul_le_mul_left p e)

theorem finiteVanishingProduct_mul_prime {ι : Type} (n : ι → ℕ) (N : Finset ι) (b : ι → OnePoint (ZMod p)) :
    finiteVanishingProduct (fun v => p * n v) N b = expand _ p (finiteVanishingProduct n N b) := by
  rw [ZMod.expand_card, finiteVanishingProduct, finiteVanishingProduct, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun v _ => ?_
  rcases b v with _ | c
  · exact (one_pow p).symm
  · show (X - C c) ^ (2 * (p * n v)) = ((X - C c) ^ (2 * n v)) ^ p
    ring

theorem maximizingPair_expand_prime {a : OnePoint (ZMod p) → ℕ} (ha : ∀ v, Even (a v)) {N : Finset (OnePoint (ZMod p))}
    {f g : (ZMod p)[X]} (h : IsMaximizingPair a N f g) : IsMaximizingPair (fun v => p * a v) N (expand _ p f) (expand _ p g) := by
  obtain ⟨n, rfl⟩ : ∃ n : OnePoint (ZMod p) → ℕ, a = fun v => 2 * n v := ⟨_, (two_mul_half_eq_of_even ha).symm⟩
  have h0 := maximizing_score_nonneg ha h
  obtain ⟨G, x, y, x', y', hG, hs, hs', hd⟩ := exists_jet_pair_det n N id id (Set.injOn_id _)
  have hfg := pairScore_dichotomy (Set.injOn_id _) hG hs hs' hd h.1
  rw [← diagonalPairScore] at hfg
  have hTwiceGLe : 2 * (G : ℤ) ≤ diagonalPairScore (fun v => 2 * n v) N f g := by
    by_cases e : f * y = g * x
    · exact (hfg.1 e).ge
    · linarith [hfg.2 e]
  have hw : (fun v => p * (2 * n v)) = fun v => 2 * (p * n v) := funext fun v => by ring
  have key := diagonalPairScore_expand_prime (fun v => 2 * n v) N f g
  have hs1 := jetConstraints_expand_prime hs
  have hSumAux := jetConstraints_expand_prime hs'
  rw [mul_tsub, Finset.mul_sum] at hs1
  rw [mul_add, Finset.mul_sum] at hSumAux
  have hd' : expand _ p x * expand _ p y' - expand _ p y * expand _ p x' = finiteVanishingProduct (fun v => p * n v) N id := by
    rw [finiteVanishingProduct_mul_prime, ← hd, map_sub, map_mul, map_mul]
  have hG' : p * G ≤ ∑ v ∈ N, p * n v := by
    rw [← Finset.mul_sum]
    exact Nat.mul_le_mul_left p hG
  refine ⟨by rw [ZMod.expand_card, ZMod.expand_card]; exact h.1.pow, fun f' g' h' => ?_⟩
  have gp := pairScore_dichotomy (Set.injOn_id _) hG' hs1 hSumAux hd' h'
  rw [← diagonalPairScore] at gp
  rw [hw] at key ⊢
  rw [key]
  have := mul_le_mul_of_nonneg_left hTwiceGLe (Int.natCast_nonneg p)
  by_cases e : f' * expand _ p y = g' * expand _ p x
  · push_cast [gp.1 e]
    linarith
  · linarith [gp.2 e, Int.natCast_nonneg (p * G), Int.natCast_mul p G]
end Expand

end AuxiliaryTheory.PrimeCoordinates.FiberCount
