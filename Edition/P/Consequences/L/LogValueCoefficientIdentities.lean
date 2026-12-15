/- Reading edition
Proves that logarithmic evaluation respects addition, subtraction, and finite sums,
computes single coefficient contributions, and permits degree shifts by powers of the
chart variable.
-/

module
public import P.Consequences.L.LogCotangentSystemsAndHeightConjectures

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
open MvPolynomial

variable {k : Type} [Field k] {r : ℕ} {L : Type} [Field L] [Algebra k L] {M : ℕ}
  {Λ : Finset (Fin (r + 1))} {b : Fin (r + 1)} {x y : Fin (r + 1) → L}

theorem logValue_add (c c' : Fin (r + 1) → MvPolynomial (Fin (r + 1)) k) :
    logValue2 M (c + c') Λ b x y = logValue2 M c Λ b x y + logValue2 M c' Λ b x y := by
  simp only [logValue2, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib, add_div]

theorem logValue_sub (c c' : Fin (r + 1) → MvPolynomial (Fin (r + 1)) k) :
    logValue2 M (c - c') Λ b x y = logValue2 M c Λ b x y - logValue2 M c' Λ b x y := by
  simp only [logValue2, Pi.sub_apply, map_sub, sub_mul, Finset.sum_sub_distrib, sub_div]

theorem logValue_sum {α : Type} (s : Finset α) (c : α → Fin (r + 1) → MvPolynomial (Fin (r + 1)) k) :
    logValue2 M (∑ i ∈ s, c i) Λ b x y = ∑ i ∈ s, logValue2 M (c i) Λ b x y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [logValue2]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, logValue_add, ih]

theorem logValue_single (a : Fin (r + 1)) (p : MvPolynomial (Fin (r + 1)) k) :
    logValue2 M (Pi.single a p) Λ b x y = aeval x p * (if a ∈ Λ then x b / x a else 1) * y a / x b ^ (M + 1) := by
  classical
  simp only [logValue2]
  congr 1
  rw [Finset.sum_eq_single a (fun l _ hl => by simp [Pi.single_apply, hl]) (by simp)]
  simp

theorem logValue_mul_chart_pow (c : Fin (r + 1) → MvPolynomial (Fin (r + 1)) k) (j : ℕ) (hb : x b ≠ 0) :
    logValue2 (M + j) (fun l => c l * X b ^ j) Λ b x y = logValue2 M c Λ b x y := by
  simp only [logValue2, map_mul, map_pow, aeval_X]
  have h : ∀ l, aeval x (c l) * x b ^ j * (if l ∈ Λ then x b / x l else 1) * y l =
      x b ^ j * (aeval x (c l) * (if l ∈ Λ then x b / x l else 1) * y l) := fun l => by ring
  simp only [h, ← Finset.mul_sum]
  rw [show M + j + 1 = (M + 1) + j by omega, pow_add]
  field_simp

end ArithmeticResults.LogCotangent2
