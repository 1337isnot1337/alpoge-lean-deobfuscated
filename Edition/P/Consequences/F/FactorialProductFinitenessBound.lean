/- Reading edition
P.M66548 · From a radical bound to finitely many n! = a₁! a₂! ⋯ with 2 ≤ aᵢ ≤ n − 2

Examples are 9! = 7! · 3! · 3! · 2!, 10! = 7! · 6! and 16! = 14! · 5! · 2!. The last theorem
(source lines 67–69) says that there are only finitely many such n. Its hypothesis is a lower
bound for radicals: for every integer polynomial f that is separable over ℚ and every ε > 0
there is c > 0 with c |x|^(deg f − 1 − ε) ≤ rad(f(x)) for all integers x ≠ 0 with f(x) ≠ 0.

P.M25951 first replaces 1/c by constants K(e, H, j) that depend only on the degree e, a bound H
for the absolute values of the coefficients and j, where ε = 1/(j + 1). Two values are used,
K(2, 2, 1) and K(100, 100!, 1), so ε = 1/2 in both.

The bound for n (lines 26–44) comes from cancelling the largest factorial. P.M77260 turns the
equation into
  ∏ a! = n(n − 1)⋯(n − m + 1),   m ≥ 2 and 2m < n,
where b is the largest remaining argument. All primes dividing the right side are at most b, and
b! divides it (lines 33–39). Three cases cover every m.

  2 ≤ m < 100             P.M27215   uses K(2, 2, 1)
  100 ≤ m ≤ 10 log₂ n     P.M67060   uses K(100, 100!, 1)
  m ≥ 100, m > 10 log₂ n  P.M29662   uses no radical bound

Each case is impossible when n is at least its threshold. The bound in lines 15–16 is the
maximum of the three thresholds and 2, and every solution n is smaller than it.

This bound is an explicit function of the two values of K. It is monotone in both (lines 18–20)
and primitive recursive (lines 22–24). If K depends computably on a parameter, then so does the
bound (lines 53–65).
-/

module
public import P.Consequences.D.DescFactorialThresholdExclusion
public import P.Consequences.S.ShortDescendingFactorialObstruction
public import P.Consequences.F.FactorialProductLengthObstruction
public import P.Consequences.S.SuccessorCoprimalityAndFactorialProducts
public import P.Consequences.F.FactorialProductDescendingReduction
public import P.Consequences.U.UniformPolynomialRadicalBounds

@[expose] public section

namespace ArithmeticResults

open StatementData

def factorialProductBound (mBase2 nBase : ℕ) : ℕ :=
  max (descFactorialThreshold mBase2) (max (descendingFactorialThreshold nBase) (max factorialProductThreshold 2))

theorem factorial_product_bound_mono {mBase2 mBig nBase nBig : ℕ} (h2 : mBase2 ≤ mBig) (hnBaseLeBig : nBase ≤ nBig) :
    factorialProductBound mBase2 nBase ≤ factorialProductBound mBig nBig :=
  max_le_max (descFactorialThreshold_mono h2) (max_le_max (descending_factorial_threshold_mono hnBaseLeBig) le_rfl)

theorem factorial_product_bound_primrec : Primrec₂ factorialProductBound :=
  Primrec.nat_max.comp (primrec_descFactorialThreshold.comp Primrec.fst)
    (Primrec.nat_max.comp (descending_factorial_threshold_primrec.comp Primrec.snd) (Primrec.const _))

theorem lt_factorial_product_bound {K : ℕ → ℕ → ℕ → ℕ} (hK : IntegerEvaluationRadicalBound K) {n : ℕ} {l : List ℕ}
    (hl : ∀ a ∈ l, 2 ≤ a ∧ a + 2 ≤ n) (hFactorialProduct : (l.map Nat.factorial).prod = n.factorial) :
    n < factorialProductBound (K 2 2 1) (K 100 (Nat.factorial 100) 1) := by
  refine lt_of_not_ge fun hle => ?_
  simp only [factorialProductBound, max_le_iff] at hle
  obtain ⟨h1, h2, h3, h4⟩ := hle
  obtain ⟨m, b, l', hm, hmn, -, hmFactor, hbl, hl', hlSpec⟩ := desc_factorial_of_factorial_prod h4 hl hFactorialProduct
  have hp : ∀ p : ℕ, p.Prime → p ∣ n.descFactorial m → p ≤ b := by
    intro p pp hd
    rw [← hlSpec] at hd
    exact prime_le_of_dvd_factorial_prod (fun a ha => (hl' a ha).2) pp hd
  have hdvd : b.factorial ∣ n.descFactorial m := by
    rw [← hlSpec]
    exact List.dvd_prod (List.mem_map.2 ⟨b, hbl, rfl⟩)
  rcases lt_or_ge m 100 with hmCase | hmCase
  · exact not_factorial_dvd_descFactorial_large hK n m b h1 hm hmCase hmn hp hdvd
  rcases le_or_gt (m : ℝ) (10 * Real.logb 2 n) with hLogLt6 | hLogLt6
  · exact short_desc_factorial_contradiction hK n m b h2 hmCase hmn hLogLt6 hp hdvd
  · exact long_desc_factorial_prod_impossible n m b l' h3 hmn hmFactor hLogLt6 hl' hbl hlSpec

theorem finite_factorial_products_of_estimate {K : ℕ → ℕ → ℕ → ℕ} (hK : IntegerEvaluationRadicalBound K) :
    FiniteFactorialDecompositions := by
  refine Set.Finite.subset
    (Finset.range (factorialProductBound (K 2 2 1) (K 100 (Nat.factorial 100) 1))).finite_toSet ?_
  rintro n ⟨l, hl, hFactorialProduct⟩
  simpa using lt_factorial_product_bound hK hl hFactorialProduct

theorem factorial_product_bound_computable {α : Type} [Primcodable α] {mBase2 nBase : α → ℕ} (h2 : Computable mBase2)
    (hnBaseLeBig : Computable nBase) : Computable fun x => factorialProductBound (mBase2 x) (nBase x) :=
  factorial_product_bound_primrec.to_comp.comp h2 hnBaseLeBig

theorem factorial_bound_of_computable_family {α : Type} [Primcodable α] {K : α → ℕ → ℕ → ℕ → ℕ}
    (hK : Computable fun p : α × ℕ × ℕ × ℕ => K p.1 p.2.1 p.2.2.1 p.2.2.2) :
    Computable fun x => factorialProductBound (K x 2 2 1) (K x 100 (Nat.factorial 100) 1) := by
  have h2 : Computable fun x => K x 2 2 1 :=
    hK.comp (Computable.pair Computable.id (Computable.const ((2, 2, 1) : ℕ × ℕ × ℕ)))
  have hnBaseLeBig : Computable fun x => K x 100 (Nat.factorial 100) 1 :=
    hK.comp (Computable.pair Computable.id
      (Computable.const ((100, Nat.factorial 100, 1) : ℕ × ℕ × ℕ)))
  exact factorial_product_bound_computable h2 hnBaseLeBig

theorem factorial_product_finiteness : RadicalBoundImpliesFactorialFiniteness := fun h =>
  (exists_uniform_eval_radical_bound h).elim fun _ hK =>
    finite_factorial_products_of_estimate hK

end ArithmeticResults
