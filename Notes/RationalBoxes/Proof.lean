import Statements.FueterPolyaExplicit

noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace RationalBoxes

/-! # Polynomial injections `ℚ^k → ℚ` by recursive pair coding

The input is `FueterPolyaExplicit.Statement`. It says that for every odd `n` at least
`T := (fun x => 2 ^ x)^[6] 421`, the pair code `(a, b) ↦ a ^ n + 3 * b ^ n` is injective
on `ℚ × ℚ`. We fix one admissible odd exponent `N := 2 * T + 1`. A vector is coded by
pairing its head with the code of its tail. We can use the inequality `T ≤ N`
without expanding the tower. -/

/-- The sixfold tower `2^2^2^2^2^2^421`. It is kept abstract throughout. -/
def tower : ℕ := (fun x : ℕ => 2 ^ x)^[6] 421

/-- Pick an odd number above any requested threshold. -/
def exponentFor (T : ℕ) : ℕ := 2 * T + 1

-- Prove the two arithmetic facts with a variable. Evaluating the actual
-- tower while checking a numerical equality would exceed Lean's limits.
private theorem properties (T : ℕ) : Odd (exponentFor T) ∧ T ≤ exponentFor T :=
  ⟨⟨T, rfl⟩, Nat.le_succ_of_le (Nat.le_mul_of_pos_left T (show 0 < 2 by decide))⟩

/-- The single admissible odd exponent we use. -/
def admissibleExponent : ℕ := exponentFor tower

theorem admissibleExponent_odd : Odd admissibleExponent := (properties tower).1

theorem tower_le_admissibleExponent : tower ≤ admissibleExponent := (properties tower).2

/-- Recursive pair coding over any semiring satisfies
`code n 0 _ = 0` and `code n (k+1) x = (x 0) ^ n + 3 * (code n k (tail x)) ^ n`. -/
def code {R : Type*} [Semiring R] (n : ℕ) : (k : ℕ) → (Fin k → R) → R
  | 0, _ => 0
  | k + 1, x => x 0 ^ n + 3 * code n k (Fin.tail x) ^ n

/-- The code uses only `+`, `*`, `^` and numerals, so every ring hom commutes with it. -/
theorem map_code {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (n k : ℕ)
    (x : Fin k → R) : f (code n k x) = code n k (fun i => f (x i)) := by
  induction k with
  | zero => simp only [code, map_zero]
  | succ k ih =>
    -- push `f` through one layer, then use the hypothesis on the tail
    simp only [code, map_add, map_mul, map_pow, map_ofNat, ih]
    rfl

/-- The code as an explicit rational polynomial in the `k` coordinates. -/
def codePoly (n k : ℕ) : MvPolynomial (Fin k) ℚ :=
  code (R := MvPolynomial (Fin k) ℚ) n k MvPolynomial.X

/-- Evaluating the polynomial at `v` gives the recursive code of `v`. -/
theorem eval_codePoly (n k : ℕ) (v : Fin k → ℚ) :
    MvPolynomial.eval v (codePoly n k) = code n k v := by
  rw [codePoly, map_code]
  simp only [MvPolynomial.eval_X]

/-- An admissible pair code separates its two arguments. -/
theorem pair_injective (fu : FueterPolyaExplicit.Statement) {n : ℕ} (hn : Odd n)
    (hbig : tower ≤ n) {a b c d : ℚ} (h : a ^ n + 3 * b ^ n = c ^ n + 3 * d ^ n) :
    a = c ∧ b = d := by
  -- `hbig` matches the hypothesis of `fu` by unfolding the name `tower` only
  have hinj : Function.Injective fun p : ℚ × ℚ => p.1 ^ n + 3 * p.2 ^ n := fu n hn hbig
  have hp : ((a, b) : ℚ × ℚ) = (c, d) := @hinj (a, b) (c, d) h
  exact ⟨congrArg Prod.fst hp, congrArg Prod.snd hp⟩

/-- The recursion is injective in every dimension, by induction on `k`. -/
theorem code_injective (fu : FueterPolyaExplicit.Statement) {n : ℕ} (hn : Odd n)
    (hbig : tower ≤ n) (k : ℕ) : Function.Injective (code (R := ℚ) n k) := by
  induction k with
  | zero =>
    -- `Fin 0 → ℚ` has a single element
    intro v w _
    funext i
    exact i.elim0
  | succ k ih =>
    intro v w h
    simp only [code] at h
    -- The heads agree and the tail codes agree.
    obtain ⟨h0, htail⟩ := pair_injective fu hn hbig h
    -- the induction hypothesis recovers the tails
    have htail' : Fin.tail v = Fin.tail w := ih htail
    funext i
    exact Fin.cases h0 (fun j => congrFun htail' j) i

/-- **Main result.** For every finite dimension `k`, evaluating one explicit rational
polynomial at a single admissible odd exponent is injective on `ℚ^k`. -/
theorem rational_boxes (fu : FueterPolyaExplicit.Statement) (k : ℕ) :
    Function.Injective
      (fun v : Fin k → ℚ => MvPolynomial.eval v (codePoly admissibleExponent k)) := by
  intro v w h
  apply code_injective fu admissibleExponent_odd tower_le_admissibleExponent k
  simpa only [eval_codePoly] using h

end RationalBoxes

end
