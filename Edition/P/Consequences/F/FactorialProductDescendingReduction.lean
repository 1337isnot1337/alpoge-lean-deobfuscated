/- Reading edition
P.M77260 · Cancel the largest factorial from n! = a₁! a₂! ⋯

Let n ≥ 2 and let l be a list of numbers a with 2 ≤ a ≤ n − 2 whose factorials have product n!.
An example is 10! = 7! · 6!.

Let M be the largest entry. The main point is n < 2M (source lines 31–37). By Bertrand's
postulate there is a prime p with M < p ≤ 2M. If 2M ≤ n, then p divides n!, so p divides one of
the factorials a! and p ≤ a ≤ M, a contradiction.

Now cancel M! once and put m = n − M (lines 38–44). The remaining list l' satisfies
  ∏ a! = n(n − 1)⋯(n − m + 1) = n!/M!,   the product over l'.
Here m ≥ 2 because M ≤ n − 2, and 2m < n because n < 2M. The list l' is not empty, since
M! < n! (lines 45–50). If b is its largest entry, then b ≤ M, so b + m ≤ n (lines 51–55).
In the example M = 7, m = 3, b = 6 and 10 · 9 · 8 = 720 = 6!.

The condition a ≤ n − 2 excludes the family n! = (n − 1)! · k! with n = k!, for example
24! = 23! · 4!.

The first theorem (lines 10–14) says that a prime dividing a product of factorials is at most
any common upper bound b of their arguments. So all primes dividing n!/M! are at most b,
while b! divides n!/M!. P.M27215 and P.M67060 use exactly these two facts, and P.M29662 uses the
product itself.
-/

module
public import P.Consequences.S.SuccessorCoprimalityAndFactorialProducts

@[expose] public section

namespace ArithmeticResults

open StatementData

theorem prime_le_of_dvd_factorial_prod {l : List ℕ} {b p : ℕ} (hl : ∀ a ∈ l, a ≤ b) (hp : p.Prime)
    (h : p ∣ (l.map Nat.factorial).prod) : p ≤ b := by
  obtain ⟨x, hx, hdx⟩ := (Nat.Prime.prime hp).dvd_prod_iff.1 h
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
  exact ((Nat.Prime.dvd_factorial hp).1 hdx).trans (hl a ha)

private theorem exists_list_max_of_ne_nil {l : List ℕ} (h : l ≠ []) : ∃ M ∈ l, ∀ a ∈ l, a ≤ M := by
  have hNonempty : l.toFinset.Nonempty := by simpa [List.toFinset_nonempty_iff] using h
  exact ⟨l.toFinset.max' hNonempty, List.mem_toFinset.1 (Finset.max'_mem _ hNonempty),
    fun a ha => Finset.le_max' _ a (List.mem_toFinset.2 ha)⟩
theorem desc_factorial_of_factorial_prod {n : ℕ} {l : List ℕ} (hn : 2 ≤ n) (hl : ∀ a ∈ l, 2 ≤ a ∧ a + 2 ≤ n)
    (hFactorialProduct : (l.map Nat.factorial).prod = n.factorial) :
    ∃ m b : ℕ, ∃ l' : List ℕ, 2 ≤ m ∧ 2 * m < n ∧ 2 ≤ b ∧ b + m ≤ n ∧ b ∈ l' ∧
      (∀ a ∈ l', 2 ≤ a ∧ a ≤ b) ∧ (l'.map Nat.factorial).prod = n.descFactorial m := by
  have hNeNil : l ≠ [] := by
    rintro rfl
    have h1 : 1 < n.factorial := Nat.one_lt_factorial.2 (by omega)
    simp at hFactorialProduct
    omega
  obtain ⟨M, hM, hMMax⟩ := exists_list_max_of_ne_nil hNeNil
  obtain ⟨hM2, hMSpec⟩ := hl M hM
  obtain ⟨p, hp, hMp, hpLeTwoMul⟩ := Nat.exists_prime_lt_and_le_two_mul M (by omega)
  have hlt : n < 2 * M := by
    by_contra hle
    have hpn : p ∣ n.factorial := (Nat.Prime.dvd_factorial hp).2 (by omega)
    rw [← hFactorialProduct] at hpn
    have := prime_le_of_dvd_factorial_prod hMMax hp hpn
    omega
  have hsplit : M.factorial * ((l.erase M).map Nat.factorial).prod = n.factorial :=
    (List.prod_map_erase Nat.factorial hM).trans hFactorialProduct
  have hdesc : M.factorial * n.descFactorial (n - M) = n.factorial := by
    have := Nat.factorial_mul_descFactorial (n := n) (k := n - M) (by omega)
    rwa [show n - (n - M) = M by omega] at this
  have hProdEq : ((l.erase M).map Nat.factorial).prod = n.descFactorial (n - M) :=
    Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos M) (hsplit.trans hdesc.symm)
  have hEraseNeNil : l.erase M ≠ [] := by
    intro h0
    rw [h0] at hsplit
    simp only [List.map_nil, List.prod_nil, mul_one] at hsplit
    have := (Nat.factorial_lt (by omega : 0 < M)).2 (by omega : M < n)
    omega
  obtain ⟨b, hb, hbmax⟩ := exists_list_max_of_ne_nil hEraseNeNil
  have hsub : ∀ a ∈ l.erase M, a ∈ l := fun a ha => List.mem_of_mem_erase ha
  have hBLeM : b ≤ M := hMMax b (hsub b hb)
  refine ⟨n - M, b, l.erase M, by omega, by omega, (hl b (hsub b hb)).1, by omega, hb,
    fun a ha => ⟨(hl a (hsub a ha)).1, hbmax a ha⟩, hProdEq⟩

end ArithmeticResults
